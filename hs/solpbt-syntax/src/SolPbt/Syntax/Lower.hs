{-# LANGUAGE OverloadedStrings #-}

-- | Da CST para a forma concreta de @coq/Surface.v@ (F7, ADR 0022).
--
-- * Resolve os nomes que a gramática não distingue: @E.V@ com @E@ enum do
--   contrato é 'SxEnumVal'; @D(a)@ com @D@ contrato, interface ou enum é
--   'SxConv'; @address(this)@ é @'SxEnv' 'EvThis'@; @msg.sender@ e os demais
--   são 'SxEnv'. @e.length@ e @e.balance@ são sempre 'SxLength' e
--   'SxBalance', e @e.push(...)@ e @e.pop()@ como comandos são sempre
--   'SsPush' e 'SsPop': a elaboração os lê como campo de struct e chamada
--   externa quando o tipo de @e@ pede (@EL_LengthField@, @ES_PushExt@ etc.).
-- * Reescreve @for@ e @do@-@while@ em @while@, com a mesma execução: um
--   @continue@ vira o @break@ de um laço interno de uma volta, e, se o corpo
--   também tem @break@, uma variável nova (@$brkN@) o leva para fora.
-- * Resolve os açúcares: @x++@ e @++x@ como @x += 1@, argumentos nomeados de
--   construtores de struct na ordem dos campos, @(bool ok, ) = a.call{...}("")@
--   como 'SsLow'.
-- * Rejeita, com o identificador da especificação, os recursos fora do MiniSol
--   e as restrições que dependem só da sintaxe e dos nomes declarados; e, como
--   "não suportado ainda", o que é MiniSol mas não tem forma em @Surface.v@
--   (desde a F13d, nada).
-- * Nomes qualificados (F13c, ADR 0033): @D.T@, com @D@ um contrato ou uma
--   interface do programa, vira o identificador com ponto @"D.T"@ (tipo,
--   construtor de struct, evento, erro, @D.E.V@); a elaboração confere que
--   @T@ é declarado em @D@.
module SolPbt.Syntax.Lower
  ( lowerProgram
  , predefinedNames
  ) where

import Control.Monad (forM, forM_, unless, when)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Reader (ReaderT, asks, local, runReaderT)
import Control.Monad.Trans.State.Strict (StateT, evalStateT, get, put)
import Data.List (nub, sort)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe, isJust)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as T

import SolPbt.Core.Interp
  ( Env_var (..)
  , Ltarget (..)
  , Mutability (..)
  , Scontract (..)
  , Sctor_decl (..)
  , Senum_decl (..)
  , Serror_decl (..)
  , Sevent_decl (..)
  , Sexpr (..)
  , Sfun_decl (..)
  , Smod_decl (..)
  , Sprogram (..)
  , Sstmt (..)
  , Stup (..)
  , Sstruct_decl (..)
  , Sty (..)
  , Slen (..)
  , Svar_decl (..)
  , Unop (..)
  , Visibility (..)
  , Vkind (..)
  )
import SolPbt.Syntax.Cst

data Env = Env
  { envSource :: Text                   -- ^ para escolher nomes novos
  , envContracts :: Set.Set Ident       -- ^ contratos e interfaces do programa
  , envStructs :: Map.Map Ident [Ident] -- ^ structs visíveis (do contrato e de arquivo) e seus campos
  , envEnums :: Set.Set Ident           -- ^ enums visíveis
  , envFuns :: Set.Set Ident            -- ^ funções do contrato
  , envScopes :: Map.Map Ident Scope    -- ^ as structs e enums de cada contrato e interface
  , envConsts :: Map.Map Ident Pos      -- ^ as constantes do contrato e onde são declaradas
  , envPos :: Pos                       -- ^ posição do comando ou declaração atual
  }

-- | As structs (com os campos) e os enums declarados num contrato ou numa
-- interface, para os nomes qualificados.
data Scope = Scope (Map.Map Ident [Ident]) (Set.Set Ident)

scopeOf :: [Member] -> Scope
scopeOf ms = Scope (Map.fromList [(n, map snd fs) | Member _ (MStruct n fs) <- ms])
                   (Set.fromList [n | Member _ (MEnum n _) <- ms])

qual :: Ident -> Ident -> Ident
qual d x = d <> "." <> x

type L = ReaderT Env (StateT Int (Either Diagnostic))

failL :: Kind -> Maybe Text -> Text -> L a
failL k c m = do
  p <- asks envPos
  lift (lift (Left (Diagnostic (Just p) k c m)))

syntaxL :: Text -> L a
syntaxL = failL KSyntax Nothing

outL :: Text -> Text -> L a
outL c m = failL KOutOfScope (Just c) ("not in MiniSol: " <> m)

restrictL :: Text -> Text -> L a
restrictL c = failL KRestriction (Just c)

at :: Pos -> L a -> L a
at p = local (\e -> e {envPos = p})

-- | Nomes predefinidos que não podem ser redeclarados (R-SHADOW).
predefinedNames :: Set.Set Ident
predefinedNames = Set.fromList
  [ "msg", "block", "tx", "this", "super", "abi", "require", "assert", "revert", "keccak256"
  , "sha256", "ripemd160", "ecrecover", "addmod", "mulmod", "gasleft", "blockhash", "blobhash"
  , "selfdestruct", "Error", "Panic"
  ]

builtinFunctions :: Set.Set Ident
builtinFunctions = Set.fromList
  [ "keccak256", "sha256", "ripemd160", "ecrecover", "addmod", "mulmod", "gasleft", "blockhash"
  , "blobhash", "selfdestruct" ]

declName :: Ident -> L ()
declName x =
  when (x `Set.member` predefinedNames) $
    restrictL "R-SHADOW" ("`" <> T.pack x <> "` is a predefined name and cannot be redeclared")

-- * Programa

lowerProgram :: Text -> [TopDecl] -> Either Diagnostic Sprogram
lowerProgram src ds = evalStateT (runReaderT prog env0) 0
  where
    cts = [c | TContract c <- ds]
    Scope fileStructs fileEnums = scopeOf fms
    fms = [m | TDecl m <- ds]
    env0 = Env src (Set.fromList (map ctName cts)) fileStructs fileEnums Set.empty
               (Map.fromList [(ctName c, scopeOf (ctMembers c)) | c <- cts]) Map.empty (Pos 1 1)
    prog = do
      (sts, ens, evs, ers) <- typeDecls fms
      MkSProgram sts ens evs ers <$> mapM lowerContract cts

-- | As structs, os enums, os eventos e os erros declarados (num contrato,
-- numa interface ou no nível do arquivo).
typeDecls :: [Member] -> L ([Sstruct_decl], [Senum_decl], [Sevent_decl], [Serror_decl])
typeDecls ms = do
  sts <- sequence [at q (declName n >> MkSStruct n <$> mapM field fs) | Member q (MStruct n fs) <- ms]
  ens <- sequence [at q (declName n >> pure (MkSEnum n xs)) | Member q (MEnum n xs) <- ms]
  evs <- sequence [ at q (declName n >> MkSEvent n <$> mapM (\(t, ix) -> (,ix) <$> lowerTy t) ps)
                  | Member q (MEvent n ps) <- ms ]
  ers <- sequence [at q (declName n >> MkSError n <$> mapM lowerTy ts) | Member q (MError n ts) <- ms]
  pure (sts, ens, evs, ers)
  where
    field (t, x) = (x,) <$> lowerTy t

lowerContract :: Contract -> L Scontract
lowerContract (Contract p iface name ms) = at p $ do
  declName name
  let Scope structs enums = scopeOf ms
      funNames = Set.fromList [n | Member _ (MFunction n _ _ _ _) <- ms]
      consts = Map.fromList [(n, q) | Member q (MVar _ as n _) <- ms, VaConstant `elem` as]
  local (\e -> e { envStructs = Map.union structs (envStructs e), envEnums = Set.union enums (envEnums e)
                 , envFuns = funNames, envConsts = consts }) $ do
    (sts, ens, evs, ers) <- typeDecls ms
    vars <- sequence [at q (lowerVar t as n i) | Member q (MVar t as n i) <- ms]
    mods <- sequence [at q (lowerModifier n ps b) | Member q (MModifier n ps b) <- ms]
    ctors <- sequence [at q (lowerCtor ps pay mi b) | Member q (MCtor ps pay mi b) <- ms]
    funs <- sequence [at q (lowerFunction iface n ps fa rs b) | Member q (MFunction n ps fa rs b) <- ms]
    recvs <- sequence [at q (lowerSpecial iface "receive" ps fa rs b) | Member q (MReceive ps fa rs b) <- ms]
    fbs <- sequence [at q (lowerSpecial iface "fallback" ps fa rs b) | Member q (MFallback ps fa rs b) <- ms]
    ctor <- atMostOne "constructor" ctors
    recv <- atMostOne "receive function" recvs
    fb <- atMostOne "fallback function" fbs
    when (iface && isJust ctor) $ syntaxL "interfaces cannot declare a constructor"
    when (iface && not (null vars)) $ syntaxL "interfaces cannot declare state variables"
    when (iface && not (null mods)) $ syntaxL "interfaces cannot declare modifiers"
    pure (MkSContract name sts ens vars funs ctor evs ers mods iface recv fb)
  where
    atMostOne what xs = case xs of
      [] -> pure Nothing
      [x] -> pure (Just x)
      _ -> syntaxL ("more than one " <> what)

lowerVar :: Ty -> [VarAttr] -> Ident -> Maybe Expr -> L Svar_decl
lowerVar t as n i = do
  declName n
  t' <- lowerTy t
  let vis = [v | VaVis v <- as]
      kinds = [k | k <- as, k == VaConstant || k == VaImmutable]
  when (length vis > 1) $ syntaxL "visibility specified twice"
  when (length kinds > 1) $ syntaxL "`constant` and `immutable` are exclusive (and appear at most once)"
  i' <- traverse lowerE i
  let kind = case kinds of
        [VaConstant] -> VkConst
        [VaImmutable] -> VkImmut
        _ -> VkVar
  pure (MkSVar n t' (case vis of [v] -> v; _ -> Internal) i' kind)

lowerModifier :: Ident -> [Param] -> [Stmt] -> L Smod_decl
lowerModifier n ps b = do
  declName n
  MkSMod n <$> mapM lowerParam ps <*> mapM lowerS b

lowerCtor :: [Param] -> Bool -> [ModInv] -> [Stmt] -> L Sctor_decl
lowerCtor ps pay mi b = do
  ps' <- mapM lowerParam ps
  mi' <- mapM lowerModInv mi
  b' <- mapM lowerS b
  pure (MkSCtor ps' b' mi' pay)

lowerModInv :: ModInv -> L (Ident, [Sexpr])
lowerModInv (m, as) = (m,) <$> mapM lowerE as

lowerFunction :: Bool -> Ident -> [Param] -> FunAttrs -> [Param] -> Maybe [Stmt] -> L Sfun_decl
lowerFunction iface n ps (FunAttrs vis mu mods) rs body = do
  declName n
  v <- maybe (syntaxL ("function `" <> T.pack n <> "` has no visibility")) pure vis
  ps' <- mapM lowerParam ps
  rs' <- mapM lowerReturn rs
  mods' <- mapM lowerModInv mods
  body' <- case (iface, body) of
    (True, Nothing) -> pure []
    (True, Just _) -> syntaxL "functions in interfaces cannot have a body"
    (False, Just b) -> mapM lowerS b
    (False, Nothing) -> syntaxL ("function `" <> T.pack n <> "` has no body (abstract contracts are not in MiniSol)")
  pure (MkSFun n ps' rs' v (fromMaybe Nonpayable mu) body' mods')

lowerSpecial :: Bool -> Text -> [Param] -> FunAttrs -> [Param] -> Maybe [Stmt] -> L Sfun_decl
lowerSpecial iface kind ps (FunAttrs vis mu mods) rs body = do
  when iface $ restrictL "R-INTERFACE-RECEIVE" "interfaces cannot declare `receive` or `fallback`"
  unless (null ps && null rs) $
    if kind == "fallback"
      then restrictL "R-FALLBACK-ARGS" "`fallback` cannot have parameters or return values"
      else syntaxL "`receive` cannot have parameters or return values"
  v <- maybe (syntaxL ("`" <> kind <> "` has no visibility")) pure vis
  mods' <- mapM lowerModInv mods
  body' <- maybe (syntaxL ("`" <> kind <> "` has no body")) (mapM lowerS) body
  pure (MkSFun "" [] [] v (fromMaybe Nonpayable mu) body' mods')

-- * Tipos

lowerTy :: Ty -> L Sty
lowerTy = \case
  TyElem t -> pure t
  TyString -> pure SyString
  TyBytes -> outL "OUT-BYTES" "dynamic `bytes`"
  TyName xs -> pure (SyNamed (T.unpack (T.intercalate "." (map T.pack xs))))
  TyMapping k v -> SyMapping <$> lowerTy k <*> lowerTy v
  TyArray t Nothing -> SyDArray <$> lowerTy t
  TyArray t (Just e) -> do
    t' <- lowerTy t
    case e of
      ENum n -> fixed t' n
      EHex n _ -> fixed t' n
      _ -> SyArrayC t' <$> lowerLen e
  where
    fixed t' n
      | n < 1 = syntaxL "arrays must have at least one element"
      | n >= 2 ^ (256 :: Int) = failL KType Nothing "array length too large, maximum is 2**256 - 1"
      | otherwise = pure (SyArray t' n)

-- | O tamanho de um array dado por uma expressão constante (F13d, ADR 0034):
-- literais inteiros, nomes e operadores, como no solc; a elaboração a avalia.
-- Uma constante usada no tamanho é declarada antes, no texto, da declaração
-- que tem o tipo (o solc rejeita o contrário, @type/array-length-constant-later@).
lowerLen :: Expr -> L Slen
lowerLen = \case
  ENum z -> pure (LNum z)
  EHex z d -> pure (LHex z d)
  EId x -> do
    consts <- asks envConsts
    Pos l c <- asks envPos
    case Map.lookup x consts of
      Just (Pos l' c') | (l', c') > (l, c) ->
        failL KType Nothing ("the constant `" <> T.pack x <> "` is used in an array length before its declaration")
      _ -> pure (LName x)
  EUn o a -> LUn o <$> lowerLen a
  EBin o a b -> LBin o <$> lowerLen a <*> lowerLen b
  _ -> failL KType Nothing "invalid array length, expected an integer literal or a constant expression"

-- | Tipo de uma local, de um parâmetro ou de um retorno: @memory@ é 'SyMem'.
-- Uma @string@ ali é sempre @string memory@ (R-STRING-STORAGE, ADR 0031).
located :: Ty -> Maybe Loc -> L Sty
located t l = do
  when (l == Just LCalldata) $
    restrictL "R-CALLDATA" "the `calldata` location is not supported; use `memory`"
  when (t == TyString && l == Just LStorage) $
    restrictL "R-STRING-STORAGE" "there are no `string storage` pointers in MiniSol; use `string memory`"
  t' <- lowerTy t
  pure (if l == Just LMemory then SyMem t' else t')

lowerParam :: Param -> L (Ident, Sty)
lowerParam (Param t l x) = do
  unless (null x) (declName x)
  (x,) <$> located t l

-- | Retornos: um tipo referência sem @memory@ é um ponteiro de storage, que a
-- elaboração rejeita (R-STORAGE-RETURN).
lowerReturn :: Param -> L (Ident, Sty)
lowerReturn = lowerParam

-- * Expressões

lowerE :: Expr -> L Sexpr
lowerE = \case
  EBool b -> pure (SxBool b)
  ENum z -> pure (SxNum z)
  EHex z d -> pure (SxHex z d)
  EStr s -> pure (SxStr s)
  EId x -> lowerName x
  EUn o e -> SxUn o <$> lowerE e
  EBin o a b -> SxBin o <$> lowerE a <*> lowerE b
  EAnd a b -> SxAnd <$> lowerE a <*> lowerE b
  EOr a b -> SxOr <$> lowerE a <*> lowerE b
  ECond a b c -> SxCond <$> lowerE a <*> lowerE b <*> lowerE c
  EIndex a b -> SxIndex <$> lowerE a <*> lowerE b
  EMember e m -> lowerMember e m
  ECall f opts args -> lowerCall f opts args
  ETuple _ -> restrictL "R-TUPLE" "tuples only appear in `return` and in destructuring declarations and assignments"
  EElemType _ -> syntaxL "a type is not an expression (conversions take one argument: `T(e)`)"
  EPayable -> syntaxL "`payable` is not an expression (use `payable(e)`)"
  ETypeOf _ -> syntaxL "`type(T)` is only used as `type(T).min` and `type(T).max`"
  ENew _ -> syntaxL "`new T[]` takes the length: `new T[](n)`"

lowerName :: Ident -> L Sexpr
lowerName x
  | x == "this" = pure SxThis
  | x == "tx" = outL "OUT-ENV" "`tx`"
  | x == "abi" = outL "OUT-ABI" "ABI encoding (`abi`)"
  | x == "super" = outL "OUT-INHERITANCE" "inheritance (`super`)"
  | x `Set.member` builtinFunctions = outL "OUT-BUILTIN" ("the builtin `" <> T.pack x <> "`")
  | x `elem` ["msg", "block"] = syntaxL ("`" <> T.pack x <> "` is only used through its members")
  | x `elem` ["require", "assert", "revert"] = syntaxL ("`" <> T.pack x <> "` is a statement")
  | otherwise = pure (SxName x)

lowerMember :: Expr -> Ident -> L Sexpr
lowerMember e m = do
  enums <- asks envEnums
  contracts <- asks envContracts
  case e of
    EId "msg" -> case m of
      "sender" -> pure (SxEnv EvSender)
      "value" -> pure (SxEnv EvValue)
      _ | m `elem` ["data", "sig"] -> outL "OUT-ENV" ("`msg." <> T.pack m <> "`")
        | otherwise -> syntaxL ("`msg` has no member `" <> T.pack m <> "`")
    EId "block" -> case m of
      "timestamp" -> pure (SxEnv EvTimestamp)
      "number" -> pure (SxEnv EvNumber)
      "prevrandao" -> pure (SxEnv EvPrevrandao)
      _ | m `elem` ["coinbase", "gaslimit", "basefee", "blobbasefee", "chainid", "difficulty"] ->
            outL "OUT-ENV" ("`block." <> T.pack m <> "`")
        | otherwise -> syntaxL ("`block` has no member `" <> T.pack m <> "`")
    EId x
      | x `Set.member` enums -> pure (SxEnumVal x m)
      -- @D.m@ fora de uma chamada: só tipos, eventos e erros são membros
      -- visíveis de um contrato, e a elaboração rejeita o nome.
      | x `Set.member` contracts -> pure (SxName (qual x m))
    EMember (EId d) en
      | d `Set.member` contracts -> pure (SxEnumVal (qual d en) m)
    ETypeOf t -> case m of
      "min" -> SxMin <$> lowerTy t
      "max" -> SxMax <$> lowerTy t
      _ -> outL "OUT-ABI" ("`type(T)." <> T.pack m <> "`")
    _ -> do
      e' <- lowerE e
      pure $ case m of
        "length" -> SxLength e'
        "balance" -> SxBalance e'
        _ -> SxField e' m

-- | Opções de chamada: só @value@ (R-CALL).
callValue :: [(Ident, Expr)] -> L (Maybe Sexpr)
callValue opts = case opts of
  [] -> pure Nothing
  [("value", v)] -> Just <$> lowerE v
  _ | any ((/= "value") . fst) opts -> restrictL "R-CALL" "the only call option is `value`"
    | otherwise -> syntaxL "the option `value` is given twice"

positional :: Args -> L [Expr]
positional = \case
  Positional es -> pure es
  Named _ -> restrictL "R-NAMED-ARGS" "named arguments are only allowed in struct constructors"

one :: Text -> [Expr] -> L Expr
one what = \case
  [a] -> pure a
  _ -> syntaxL (what <> " takes exactly one argument")

-- | Um construtor de struct com argumentos nomeados, na ordem dos campos.
structNamed :: Ident -> [Ident] -> [(Ident, Expr)] -> L Sexpr
structNamed x fields nas = do
  let names = map fst nas
  when (sort names /= sort fields || length (nub names) /= length names) $
    syntaxL ("named arguments of `" <> T.pack x <> "` must give each field exactly once")
  SxCall x <$> mapM (\fl -> lowerE (fromMaybe (EBool False) (lookup fl nas))) fields

lowerCall :: Expr -> [(Ident, Expr)] -> Args -> L Sexpr
lowerCall f opts args = do
  contracts <- asks envContracts
  enums <- asks envEnums
  structs <- asks envStructs
  scopes <- asks envScopes
  let noOpts = unless (null opts) $ syntaxL "call options (`{value: ...}`) are only allowed in external calls"
  case f of
    EMember (EId "abi") _ -> outL "OUT-ABI" "ABI encoding (`abi`) outside `keccak256(abi.encode*(...))`"
    EMember _ "call" -> restrictL "R-CALL"
      "low-level calls are only allowed as statements or in `(bool ok, ) = a.call{value: v}(\"\")`"
    EMember _ m | m `elem` ["delegatecall", "staticcall"] ->
      outL "OUT-ADDRESS-MEMBER" ("`" <> T.pack m <> "`")
    -- @D.S(...)@ e @D.E(...)@ com @D@ um contrato ou uma interface: o
    -- construtor ou a conversão qualificados (F13c).
    EMember (EId d) x | Just (Scope dstructs denums) <- Map.lookup d scopes -> do
      noOpts
      case (Map.lookup x dstructs, args) of
        (Just fields, Named nas) -> structNamed (qual d x) fields nas
        _ | x `Set.member` denums -> do
              as <- positional args
              SxConv (SyNamed (qual d x)) <$> (one ("the conversion `" <> T.pack (qual d x) <> "(...)`") as >>= lowerE)
          | otherwise -> do
              as <- positional args
              SxCall (qual d x) <$> mapM lowerE as
    EMember e m -> do
      v <- callValue opts
      as <- positional args
      SxExt <$> lowerE e <*> pure m <*> pure v <*> mapM lowerE as
    EId x | Just fields <- Map.lookup x structs, Named nas <- args -> do
      noOpts
      structNamed x fields nas
    EId x | x `Set.member` contracts || x `Set.member` enums -> do
      noOpts
      as <- positional args
      SxConv (SyNamed x) <$> (one ("the conversion `" <> T.pack x <> "(...)`") as >>= lowerE)
    -- keccak256 só sobre abi.encode e abi.encodePacked (ADR 0026).
    EId "keccak256" -> do
      noOpts
      a <- positional args >>= one "`keccak256(...)`"
      case a of
        ECall (EMember (EId "abi") enc) [] (Positional es)
          | enc `elem` ["encode", "encodePacked"] ->
              SxKeccak (enc == "encodePacked") <$> mapM lowerE es
        _ -> outL "OUT-BUILTIN"
          "`keccak256` of anything but `abi.encode(...)` or `abi.encodePacked(...)`"
    EId x | x `Set.member` builtinFunctions -> outL "OUT-BUILTIN" ("the builtin `" <> T.pack x <> "`")
          | x `elem` ["require", "assert", "revert"] -> syntaxL ("`" <> T.pack x <> "` is a statement")
          | x `Set.member` predefinedNames -> lowerName x
    EId x -> do
      noOpts
      as <- positional args
      SxCall x <$> mapM lowerE as
    EElemType t -> do
      noOpts
      a <- positional args >>= one "a conversion"
      case (t, a) of
        (SyAddress, EId "this") -> pure (SxEnv EvThis)
        _ -> SxConv t <$> lowerE a
    EPayable -> do
      noOpts
      SxPayable <$> (positional args >>= one "`payable(...)`" >>= lowerE)
    ENew (TyArray t Nothing) -> do
      noOpts
      a <- positional args >>= one "`new T[](...)`"
      SxNew <$> lowerTy t <*> lowerE a
    ENew (TyName _) -> outL "OUT-CREATE" "contract creation (`new C(...)`)"
    ENew _ -> syntaxL "`new` creates dynamic memory arrays: `new T[](n)`"
    _ -> syntaxL "this expression cannot be called"

-- * Comandos

lowerS :: Stmt -> L Sstmt
lowerS (Stmt p s) = at p $ case s of
  SBlock ss -> SsBlock <$> mapM lowerS ss
  SUnchecked ss -> SsUnchecked <$> mapM lowerS ss
  SVarDecl t l x i -> do
    declName x
    SsDecl <$> located t l <*> pure x <*> traverse lowerE i
  STupleDecl cs e -> case (cs, lowCall e) of
    ([Just (Param (TyElem SyBool) Nothing x), Nothing], Just (a, opts, as)) -> do
      declName x
      lowLevel (LtDecl x) a opts as
    (_, Just _) -> restrictL "R-CALL"
      "the result of a low-level call is only bound as `(bool ok, ) = ...`: the `bytes` result is discarded"
    _ -> do
      ds <- forM cs $ traverse $ \(Param t l x) -> declName x >> (x,) <$> located t l
      SsDeclTup ds <$> lowerTup e
  STupleAssign ts e -> do
    forM_ ts $ \case
      Just (EId _) -> pure ()
      Nothing -> pure ()
      Just _ -> restrictL "R-TUPLE" "the targets of a tuple assignment are variable names"
    let names = [x | Just (EId x) <- ts]
    when (null names) $ syntaxL "a tuple assignment has at least one target"
    when (length (nub names) /= length names) $
      restrictL "R-TUPLE" "the targets of a tuple assignment are distinct"
    case (ts, lowCall e) of
      ([Just (EId x), Nothing], Just (a, opts, as)) -> lowLevel (LtSet x) a opts as
      (_, Just _) -> restrictL "R-CALL"
        "the result of a low-level call is only bound as `(ok, ) = ...`: the `bytes` result is discarded"
      _ -> SsAssignTup [case t of Just (EId x) -> Just x; _ -> Nothing | t <- ts] <$> lowerTup e
  SExpr e -> lowerExprStmt e
  SAssign lv o e -> do
    lvalue lv
    lv' <- lowerE lv
    e' <- lowerE e
    pure (maybe (SsAssign lv' e') (\b -> SsOpAssign b lv' e') o)
  SIncr b lv -> do
    lvalue lv
    lv' <- lowerE lv
    pure (SsOpAssign b lv' (SxNum 1))
  SDelete lv -> do
    lvalue lv
    SsDelete <$> lowerE lv
  SIf c a b -> SsIf <$> lowerE c <*> lowerS a <*> maybe (pure (SsBlock [])) lowerS b
  SWhile c b -> SsWhile <$> lowerE c <*> lowerS b
  SDo b c -> do
    b' <- lowerS b
    c' <- lowerE c
    (decls, body) <- loopBody b' [SsIf (SxUn UNot c') SsBreak (SsBlock [])]
    pure (wrap decls (SsWhile (SxBool True) (SsBlock body)))
  SFor i c post b -> do
    i' <- traverse lowerS i
    c' <- maybe (pure (SxBool True)) lowerE c
    post' <- traverse lowerS post
    b' <- lowerS b
    (decls, body) <- loopBody b' (maybe [] pure post')
    let loop = SsWhile c' (case body of [x] -> x; _ -> SsBlock body)
    pure (wrap (maybe [] pure i' <> decls) loop)
  SBreak -> pure SsBreak
  SContinue -> pure SsContinue
  SReturn (Just (ETuple es)) -> SsReturnTup <$> tupleComponents es
  SReturn e -> SsReturn <$> traverse lowerE e
  SPlaceholder -> pure SsPlaceholder
  SEmit ev args -> do
    n <- simpleName "event" ev
    SsEmit n <$> (positional args >>= mapM lowerE)
  SRevertErr er args -> do
    n <- simpleName "error" er
    SsRevertErr n <$> (positional args >>= mapM lowerE)
  STry call rets body cs -> lowerTry call rets body cs
  where
    wrap [] loop = loop
    wrap ds loop = SsBlock (ds <> [loop])

-- | O nome de um evento ou erro: @E@, ou @D.E@ com @D@ um contrato ou uma
-- interface (F13c).
simpleName :: Text -> Expr -> L Ident
simpleName what = \case
  EId x -> pure x
  EMember (EId d) x -> do
    cts <- asks envContracts
    if d `Set.member` cts then pure (qual d x) else syntaxL ("expected the name of an " <> what)
  _ -> syntaxL ("expected the name of an " <> what)

-- | O lado direito de uma desestruturação (F13b, ADR 0032): uma tupla ou uma
-- chamada com vários retornos (a elaboração confere que é uma chamada).
lowerTup :: Expr -> L Stup
lowerTup = \case
  ETuple es -> TuList <$> tupleComponents es
  e -> TuCall <$> lowerE e

-- | Os componentes de uma tupla à direita: sem componentes vazios e sem
-- tuplas aninhadas (R-TUPLE).
tupleComponents :: [Maybe Expr] -> L [Sexpr]
tupleComponents = mapM $ \case
  Nothing -> syntaxL "a tuple on the right side has no empty components"
  Just (ETuple _) -> restrictL "R-TUPLE" "tuples are not nested"
  Just e -> lowerE e

-- | R-LVALUE: alvos são caminhos a partir de uma variável.
lvalue :: Expr -> L ()
lvalue = \case
  ECall (EMember _ m) _ _ | m `elem` ["push", "pop"] ->
    restrictL "R-PUSH" "`push` and `pop` are statements, and the value of `push()` is not used"
  EId _ -> pure ()
  EMember e _ -> lvalue e
  EIndex e _ -> lvalue e
  ETuple _ -> restrictL "R-TUPLE" "compound assignments, `++`, `--` and `delete` do not apply to tuples"
  _ -> restrictL "R-LVALUE" "assignment targets are paths that start at a variable"

-- | @a.call{value: v}("")@: alvo, opções e argumentos.
lowCall :: Expr -> Maybe (Expr, [(Ident, Expr)], Args)
lowCall = \case
  ECall (EMember a "call") opts args -> Just (a, opts, args)
  _ -> Nothing

lowLevel :: Ltarget -> Expr -> [(Ident, Expr)] -> Args -> L Sstmt
lowLevel k a opts args = do
  v <- callValue opts
  case args of
    Positional [EStr ""] -> SsLow k <$> lowerE a <*> pure v
    _ -> restrictL "R-CALL" "the data of a low-level call is always `\"\"`"

lowerExprStmt :: Expr -> L Sstmt
lowerExprStmt e = case e of
  ECall (EId "require") [] args -> do
    as <- positional args
    funs <- asks envFuns
    cts <- asks envContracts
    -- @require(c, X(...))@: um erro customizado, a menos que @X@ seja uma
    -- função do contrato (nomes de membros são distintos); @D.X(...)@ com @D@
    -- um contrato é um erro qualificado.
    let isError = \case
          EId x -> not (x `Set.member` funs)
          EMember (EId d) _ -> d `Set.member` cts
          _ -> False
    case as of
      [c] -> SsRequire <$> lowerE c <*> pure Nothing
      -- @require(c, E(...))@ com um erro do contrato; senão, a mensagem é uma
      -- expressão @string@ (uma chamada que devolve @string@, por exemplo).
      [c, ECall er [] eargs] | isError er -> do
        n <- simpleName "error" er
        SsRequireErr <$> lowerE c <*> pure n <*> (positional eargs >>= mapM lowerE)
      [c, m] -> SsRequire <$> lowerE c <*> (Just <$> lowerE m)
      _ -> syntaxL "`require` takes a condition and an optional message"
  ECall (EId "assert") [] args -> SsAssert <$> (positional args >>= one "`assert`" >>= lowerE)
  ECall (EId "revert") [] args -> do
    as <- positional args
    case as of
      [] -> pure (SsRevert Nothing)
      [m] -> SsRevert . Just <$> lowerE m
      _ -> syntaxL "`revert` takes an optional message"
  ECall (EMember a "call") opts args -> lowLevel LtNone a opts args
  ECall (EMember a "push") [] (Positional []) -> SsPush <$> lowerE a <*> pure Nothing
  ECall (EMember a "push") [] (Positional [x]) -> SsPush <$> lowerE a <*> (Just <$> lowerE x)
  ECall (EMember a "pop") [] (Positional []) -> SsPop <$> lowerE a
  ECall {} -> do
    e' <- lowerE e
    case e' of
      SxCall f as -> pure (SsCall f as)
      SxExt a f v as -> pure (SsExt a f v as)
      _ -> restrictL "R-EXPR-STMT" "an expression statement must be a function call"
  _ -> restrictL "R-EXPR-STMT" "an expression statement must be a function call"

lowerTry :: Expr -> [Param] -> [Stmt] -> [Catch] -> L Sstmt
lowerTry call rets body cs = do
  (e0, f, v, args) <- case call of
    ECall (EMember e0 f) opts args | f /= "call" -> do
      v <- callValue opts
      as <- positional args
      (,,,) <$> lowerE e0 <*> pure f <*> pure v <*> mapM lowerE as
    _ -> syntaxL "`try` takes an external call `e.f(...)`"
  rets' <- forM rets $ \(Param t l x) -> do
    unless (null x) (declName x)
    t' <- located t l
    pure (if null x then Nothing else Just x, t')
  body' <- mapM lowerS body
  let errs = [c | c@CatchError {} <- cs]
      panics = [c | c@CatchPanic {} <- cs]
      alls = [c | c@CatchAll {} <- cs]
  when (length errs > 1 || length panics > 1 || length alls > 1) $
    syntaxL "each kind of `catch` clause appears at most once"
  cerr <- case errs of
    [CatchError q x b] -> at q $ do
      mapM_ declName x
      Just . (x,) <$> mapM lowerS b
    _ -> pure Nothing
  cpanic <- case panics of
    [CatchPanic q x b] -> at q $ do
      mapM_ declName x
      Just . (x,) <$> mapM lowerS b
    _ -> pure Nothing
  call' <- case alls of
    [CatchAll q b] -> at q (Just <$> mapM lowerS b)
    _ -> pure Nothing
  pure (SsTry e0 f v args rets' body' cerr cpanic call')

-- * Laços

-- | O corpo de um @while@ que executa @b@ seguido de @after@ a cada volta,
-- com as declarações que vão antes do laço. Um @continue@ de @b@ precisa
-- executar @after@: ele vira o @break@ de um laço interno de uma volta; se
-- @b@ também tem @break@, uma variável nova sinaliza a saída.
loopBody :: Sstmt -> [Sstmt] -> L ([Sstmt], [Sstmt])
loopBody b after = case jumps b of
  (_, False) -> pure ([], b : after)
  (False, True) ->
    pure ([], SsWhile (SxBool True) (SsBlock [replaceJumps SsBreak SsBreak b, SsBreak]) : after)
  (True, True) -> do
    flag <- fresh "$brk"
    let brk = SsBlock [SsAssign (SxName flag) (SxBool True), SsBreak]
    pure ( [SsDecl SyBool flag (Just (SxBool False))]
         , SsWhile (SxBool True) (SsBlock [replaceJumps brk SsBreak b, SsBreak])
             : SsIf (SxName flag) SsBreak (SsBlock [])
             : after )

-- | O laço tem @break@ e @continue@ próprios (fora de laços internos)?
jumps :: Sstmt -> (Bool, Bool)
jumps = go
  where
    go = \case
      SsBreak -> (True, False)
      SsContinue -> (False, True)
      SsBlock ss -> many' ss
      SsUnchecked ss -> many' ss
      SsIf _ a b -> go a `orP` go b
      SsTry _ _ _ _ _ body cerr cpanic call ->
        many' (body <> maybe [] snd cerr <> maybe [] snd cpanic <> concat call)
      _ -> (False, False)
    many' = foldr (orP . go) (False, False)
    orP (a, b) (c, d) = (a || c, b || d)

-- | Troca o @break@ e o @continue@ do laço (fora de laços internos).
replaceJumps :: Sstmt -> Sstmt -> Sstmt -> Sstmt
replaceJumps brk cont = go
  where
    go = \case
      SsBreak -> brk
      SsContinue -> cont
      SsBlock ss -> SsBlock (map go ss)
      SsUnchecked ss -> SsUnchecked (map go ss)
      SsIf c a b -> SsIf c (go a) (go b)
      SsTry e0 f v as rs body cerr cpanic call ->
        SsTry e0 f v as rs (map go body) (fmap (map go) <$> cerr) (fmap (map go) <$> cpanic)
          (map go <$> call)
      s -> s

-- | Um nome que não aparece no texto-fonte.
fresh :: Ident -> L Ident
fresh base = do
  src <- asks envSource
  let try' n = do
        let x = base <> show n
        if T.pack x `T.isInfixOf` src then try' (n + 1) else do
          lift (put (n + 1))
          pure x
  n0 <- lift get
  try' n0
