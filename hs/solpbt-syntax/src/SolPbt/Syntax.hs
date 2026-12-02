{-# LANGUAGE OverloadedStrings #-}

-- | Leitura e escrita de Solidity (MiniSol): o parser da F7 (ADR 0022) e o
-- pretty-printer da F6 (ADR 0021).
--
-- @'parseProgram'@ lê um arquivo como a forma concreta de @coq/Surface.v@;
-- @'loadProgram'@ também o elabora e confere com o código extraído, e
-- devolve o programa anotado que o interpretador executa. A propriedade da
-- F7 é @parseProgram (renderProgram p) == Right (canonical p)@ para todo
-- programa @p@ que o pretty-printer escreve (os testes de
-- @hs/solpbt-syntax/test@).
module SolPbt.Syntax
  ( -- * Leitura
    parseProgram
  , loadProgram
  , Diagnostic (..)
  , Kind (..)
  , Pos (..)
  , renderDiagnostic
    -- * Escrita
  , renderProgram
    -- * Forma canônica
  , canonical
  , subExprs
  ) where

import Data.List (nub)
import Data.Text (Text)
import qualified Data.Text as T

import SolPbt.Core.Interp
import SolPbt.Core.Utf8 (decodeUtf8)
import SolPbt.Syntax.Cst (Diagnostic (..), Kind (..), Pos (..), renderDiagnostic)
import SolPbt.Syntax.Lower (lowerProgram)
import SolPbt.Syntax.Parser (parseCst)
import SolPbt.Syntax.Pretty (renderProgram)

-- | O arquivo como forma concreta, ou o primeiro erro.
parseProgram :: FilePath -> Text -> Either Diagnostic Sprogram
parseProgram file src = parseCst file src >>= lowerProgram src

-- | O arquivo lido, elaborado e conferido pelo type checker extraídos.
loadProgram :: FilePath -> Text -> Either Diagnostic (Sprogram, Program)
loadProgram file src = do
  p <- parseProgram file src
  case elaborate p of
    Just q -> Right (p, q)
    Nothing -> Left (typeError p)

-- | A elaboração extraída não diz o motivo; algumas formas comuns que ela
-- rejeita ganham uma dica, com o identificador da restrição quando há um.
typeError :: Sprogram -> Diagnostic
typeError p = Diagnostic Nothing KType code (T.intercalate " " ("the program is rejected by the type checker" : notes))
  where
    -- Os contratos com as declarações que veem e os nomes canônicos (F13c).
    cs = map (scopeContract p) (contractsOf p)
    hints = nub (concatMap hint (concatMap progExprs cs) <> concatMap stmtHint (concatMap progStmts cs))
    code = case [c | (Just c, _) <- hints] of
      c : _ -> Just c
      [] -> Nothing
    notes = map (\(c, m) -> "(" <> m <> maybe "" (": " <>) c <> ")") hints
    addrMember = "if the target is an address, `send`, `transfer`, `code` and `codehash` are not in MiniSol; use `a.call{value: v}(\"\")`"
    hint = \case
      SxField _ m | m `elem` ["code", "codehash"] -> [(Just "OUT-ADDRESS-MEMBER", T.pack addrMember)]
      SxExt _ m _ _ | m `elem` ["send", "transfer"] -> [(Just "OUT-ADDRESS-MEMBER", T.pack addrMember)]
                    | m `elem` ["push", "pop"] ->
                        [(Just "R-PUSH", "`push` and `pop` are statements, and the value of `push()` is not used")]
      SxKeccak packed as ->
        [ (Just "R-KECCAK-VALUE", "the arguments of `abi.encode` and `abi.encodePacked` in `keccak256` have value types; structs, arrays and strings are not accepted")
        | any (\a -> refArg cs a || stringArg cs a) as ]
          <> [ (Nothing, "a literal in `abi.encodePacked` has no type; convert it, as in `uint256(1)`")
             | packed, any literalExpr as ]
          <> [ (Nothing, "a literal in `abi.encode` must fit in 256 bits")
             | not packed, any (\case SxNum z -> z >= 2 ^ (256 :: Int); _ -> False) as ]
      SxCond _ a b | stringArg cs a || stringArg cs b ->
        [(Just "R-TERNARY-REF", "the branches of `?:` have value types; strings are not accepted")]
      SxBin op a b | op `elem` [BEq, BNe], stringArg cs a || stringArg cs b ->
        [(Nothing, "strings are not compared with `==` or `!=` (R-STRING)")]
      SxStr x | invalidUtf8 x ->
        [(Nothing, "a string literal converts to `string` only if its bytes are valid UTF-8")]
      _ -> []
    stmtHint = \case
      SsExt _ m _ _ | m `elem` ["send", "transfer"] -> [(Just "OUT-ADDRESS-MEMBER", T.pack addrMember)]
      SsAssignTup _ (TuList es) | any (\a -> refArg cs a || stringArg cs a) es ->
        [(Just "R-TUPLE-REF", "in an assignment from a tuple, the components have value types; structs, arrays and strings are not accepted")]
      _ -> []

-- | Uma expressão @string@, pelo que se vê na forma concreta: um literal ou
-- um nome declarado em algum lugar do programa como @string@.
stringArg :: [Scontract] -> Sexpr -> Bool
stringArg cs = \case
  SxStr _ -> True
  SxName x -> x `elem` [y | c <- cs, (y, t) <- declsOf c, t `elem` [SyString, SyMem SyString]]
  _ -> False

-- | Bytes que não formam UTF-8 válido.
invalidUtf8 :: String -> Bool
invalidUtf8 = maybe True (const False) . decodeUtf8

-- | Uma expressão só de literais e operadores (sem tipo em @abi.encodePacked@).
literalExpr :: Sexpr -> Bool
literalExpr = \case
  SxNum _ -> True
  SxHex _ _ -> True
  SxUn _ a -> literalExpr a
  SxBin _ a b -> literalExpr a && literalExpr b
  _ -> False

-- | Um argumento de @keccak256@ de tipo referência, pelo que se vê na forma
-- concreta: uma construção de struct ou um nome declarado em algum lugar do
-- programa com um tipo referência (R-KECCAK-VALUE).
refArg :: [Scontract] -> Sexpr -> Bool
refArg cs = \case
  SxCall f _ -> f `elem` structs
  SxName x -> x `elem` refNames
  _ -> False
  where
    structs = [n | c <- cs, MkSContract _ sts _ _ _ _ _ _ _ _ _ _ <- [c], MkSStruct n _ <- sts]
    refTy = \case
      SyMapping _ _ -> True
      SyArray _ _ -> True
      SyDArray _ -> True
      SyMem _ -> True
      SyNamed n -> n `elem` structs
      _ -> False
    refNames = [x | (x, t) <- concatMap declsOf cs, refTy t]

-- | Os nomes declarados num contrato, com os tipos.
declsOf :: Scontract -> [(String, Sty)]
declsOf c@(MkSContract _ _ _ vars funs ctor _ _ mods _ recv fb) =
  [(x, t) | MkSVar x t _ _ _ <- vars]
    <> concat [ps <> rs | MkSFun _ ps rs _ _ _ _ <- funs <> maybe [] pure recv <> maybe [] pure fb]
    <> maybe [] (\(MkSCtor ps _ _ _) -> ps) ctor
    <> concat [ps | MkSMod _ ps _ <- mods]
    <> [(x, t) | SsDecl t x _ <- progStmts c]
    <> [(x, t) | SsDeclTup ds _ <- progStmts c, Just (x, t) <- ds]

-- * Travessias

progStmts :: Scontract -> [Sstmt]
progStmts (MkSContract _ _ _ _ funs ctor _ _ mods _ recv fb) =
  concatMap subStmts $
    concatMap funBody funs <> maybe [] (\(MkSCtor _ b _ _) -> b) ctor
      <> concatMap (\(MkSMod _ _ b) -> b) mods <> maybe [] funBody recv <> maybe [] funBody fb
  where funBody (MkSFun _ _ _ _ _ b _) = b

progExprs :: Scontract -> [Sexpr]
progExprs c@(MkSContract _ _ _ vars funs ctor _ _ _ _ recv fb) =
  concatMap subExprs $
    [e | MkSVar _ _ _ (Just e) _ <- vars]
      <> concatMap stmtExprs (progStmts c)
      <> concatMap snd (concatMap (\(MkSFun _ _ _ _ _ _ ms) -> ms) (funs <> maybe [] pure recv <> maybe [] pure fb))
      <> maybe [] (\(MkSCtor _ _ ms _) -> concatMap snd ms) ctor

-- | O comando e todos os comandos dentro dele.
subStmts :: Sstmt -> [Sstmt]
subStmts s = s : concatMap subStmts (children s)
  where
    children = \case
      SsBlock ss -> ss
      SsUnchecked ss -> ss
      SsIf _ a b -> [a, b]
      SsWhile _ b -> [b]
      SsMod _ _ ss -> ss
      SsPlace ss -> ss
      SsTry _ _ _ _ _ body cerr cpanic call -> body <> maybe [] snd cerr <> maybe [] snd cpanic <> concat call
      _ -> []

-- | As expressões que aparecem diretamente num comando.
stmtExprs :: Sstmt -> [Sexpr]
stmtExprs = \case
  SsDecl _ _ i -> maybe [] pure i
  SsAssign a b -> [a, b]
  SsOpAssign _ a b -> [a, b]
  SsCall _ as -> as
  SsIf c _ _ -> [c]
  SsWhile c _ -> [c]
  SsReturn e -> maybe [] pure e
  SsRequire e m -> e : maybe [] pure m
  SsRevert m -> maybe [] pure m
  SsAssert e -> [e]
  SsDelete e -> [e]
  SsPush a e -> a : maybe [] pure e
  SsPop a -> [a]
  SsEmit _ as -> as
  SsRevertErr _ as -> as
  SsRequireErr e _ as -> e : as
  SsMod _ as _ -> as
  SsExt a _ v as -> a : maybe [] pure v <> as
  SsLow _ a v -> a : maybe [] pure v
  SsTry a _ v as _ _ _ _ _ -> a : maybe [] pure v <> as
  SsDeclTup _ src -> tupExprs src
  SsAssignTup _ src -> tupExprs src
  SsReturnTup es -> es
  _ -> []
  where
    tupExprs = \case TuCall e -> [e]; TuList es -> es

-- | A expressão e todas as subexpressões.
subExprs :: Sexpr -> [Sexpr]
subExprs e = e : concatMap subExprs (children e)
  where
    children = \case
      SxUn _ a -> [a]
      SxBin _ a b -> [a, b]
      SxAnd a b -> [a, b]
      SxOr a b -> [a, b]
      SxCond a b c -> [a, b, c]
      SxIndex a b -> [a, b]
      SxConv _ a -> [a]
      SxField a _ -> [a]
      SxLength a -> [a]
      SxCall _ as -> as
      SxNew _ a -> [a]
      SxConst _ _ a -> [a]
      SxPayable a -> [a]
      SxBalance a -> [a]
      SxExt a _ v as -> a : maybe [] pure v <> as
      SxKeccak _ as -> as
      _ -> []

-- * Forma canônica

-- | A árvore que o parser lê do texto impresso de @p@. O pretty-printer
-- escreve do mesmo jeito algumas árvores diferentes, e o parser escolhe uma:
-- @-5@ é @-(5)@ ('SxUn' de um literal não negativo); @payable(e)@ é
-- 'SxPayable'; @address(this)@ é @'SxEnv' 'EvThis'@; @e.length@ e
-- @e.balance@ são 'SxLength' e 'SxBalance' (um campo com esses nomes é lido
-- pela elaboração); @e.push(...)@ e @e.pop()@ como comandos são 'SsPush' e
-- 'SsPop'; @receive@ e @fallback@ não têm nome nem retornos.
canonical :: Sprogram -> Sprogram
canonical (MkSProgram fsts fens fevs fers cs) = MkSProgram fsts fens fevs fers (map contract cs)
  where
    -- O pretty-printer escreve as constantes primeiro (F13d).
    contract (MkSContract n sts ens vars funs ctor evs ers mods iface recv fb) =
      MkSContract n sts ens (map var (constsFirst vars)) (map fun funs) (fmap ctorC ctor) evs ers (map modC mods) iface
        (fmap (special . fun) recv) (fmap (special . fun) fb)
    special (MkSFun _ ps _ v m b ms) = MkSFun "" ps [] v m b ms
    var (MkSVar n t v i k) = MkSVar n t v (fmap ex i) k
    fun (MkSFun n ps rs v m b ms) = MkSFun n ps rs v m (map st b) (map inv ms)
    ctorC (MkSCtor ps b ms pay) = MkSCtor ps (map st b) (map inv ms) pay
    modC (MkSMod n ps b) = MkSMod n ps (map st b)
    inv (m, as) = (m, map ex as)
    st = \case
      SsDecl t x i -> SsDecl t x (fmap ex i)
      SsAssign a b -> SsAssign (ex a) (ex b)
      SsOpAssign o a b -> SsOpAssign o (ex a) (ex b)
      SsCall f as -> SsCall f (map ex as)
      SsBlock ss -> SsBlock (map st ss)
      SsUnchecked ss -> SsUnchecked (map st ss)
      SsIf c a b -> SsIf (ex c) (st a) (st b)
      SsWhile c b -> SsWhile (ex c) (st b)
      SsReturn e -> SsReturn (fmap ex e)
      SsRequire e m -> SsRequire (ex e) (fmap ex m)
      SsRevert m -> SsRevert (fmap ex m)
      SsAssert e -> SsAssert (ex e)
      SsDelete e -> SsDelete (ex e)
      SsPush a e -> SsPush (ex a) (fmap ex e)
      SsPop a -> SsPop (ex a)
      SsEmit ev as -> SsEmit ev (map ex as)
      SsRevertErr er as -> SsRevertErr er (map ex as)
      SsRequireErr e er as -> SsRequireErr (ex e) er (map ex as)
      SsMod ps as ss -> SsMod ps (map ex as) (map st ss)
      SsPlace ss -> SsPlace (map st ss)
      SsExt a "push" Nothing [] -> SsPush (ex a) Nothing
      SsExt a "push" Nothing [x] -> SsPush (ex a) (Just (ex x))
      SsExt a "pop" Nothing [] -> SsPop (ex a)
      SsExt a f v as -> SsExt (ex a) f (fmap ex v) (map ex as)
      SsLow k a v -> SsLow k (ex a) (fmap ex v)
      SsTry a f v as rs body cerr cpanic call ->
        SsTry (ex a) f (fmap ex v) (map ex as) rs (map st body) (fmap (map st) <$> cerr)
          (fmap (map st) <$> cpanic) (map st <$> call)
      SsDeclTup ds src -> SsDeclTup ds (tup src)
      SsAssignTup xs src -> SsAssignTup xs (tup src)
      SsReturnTup [e] -> SsReturn (Just (ex e))
      SsReturnTup es -> SsReturnTup (map ex es)
      s -> s
    -- Uma tupla de um componente é impressa como @(e)@, que é só @e@.
    tup = \case
      TuCall e -> TuCall (ex e)
      TuList [e] -> TuCall (ex e)
      TuList es -> TuList (map ex es)
    ex = \case
      SxNum z | z < 0 -> SxUn UNeg (SxNum (negate z))
      SxUn o a -> SxUn o (ex a)
      SxBin o a b -> SxBin o (ex a) (ex b)
      SxAnd a b -> SxAnd (ex a) (ex b)
      SxOr a b -> SxOr (ex a) (ex b)
      SxCond a b c -> SxCond (ex a) (ex b) (ex c)
      SxIndex a b -> SxIndex (ex a) (ex b)
      SxConv SyAddrPay a -> SxPayable (ex a)
      SxConv SyAddress SxThis -> SxEnv EvThis
      SxConv t a -> SxConv t (ex a)
      SxField a "length" -> SxLength (ex a)
      SxField a "balance" -> SxBalance (ex a)
      SxField a f -> SxField (ex a) f
      SxLength a -> SxLength (ex a)
      SxCall f as -> SxCall f (map ex as)
      SxNew t a -> SxNew t (ex a)
      SxConst x t a -> SxConst x t (ex a)
      SxPayable a -> SxPayable (ex a)
      SxBalance a -> SxBalance (ex a)
      SxExt a f v as -> SxExt (ex a) f (fmap ex v) (map ex as)
      SxKeccak p as -> SxKeccak p (map ex as)
      e -> e

-- | As constantes antes das demais variáveis de estado, na ordem de cada grupo.
constsFirst :: [Svar_decl] -> [Svar_decl]
constsFirst vs = [v | v@(MkSVar _ _ _ _ VkConst) <- vs] <> [v | v@(MkSVar _ _ _ _ k) <- vs, k /= VkConst]
