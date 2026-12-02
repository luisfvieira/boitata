{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Declarações da EDSL (F5, ADR 0020): o construtor de contratos
-- ('ContractM'), que devolve handles tipados para variáveis de estado,
-- funções, eventos, erros e modificadores, as interfaces e a montagem do
-- programa na forma concreta.
--
-- O construtor é preguiçoso e tem 'MonadFix': com @mdo@ (@RecursiveDo@), uma
-- função pode chamar outra declarada depois. Os corpos só são gerados na
-- montagem, quando todos os nomes do programa são conhecidos.
module SolPbt.EDSL.Decl
  ( -- * Contratos
    ContractM
  , ContractDef
  , contractName
  , handles
  , contract
  , AnyContract (..)
  , anyContract
    -- * Parâmetros
  , Arg (..)
  , arg
  , ParamSpec (..)
    -- * Visibilidade e mutabilidade
  , public
  , external
  , internal
  , private
  , pureFn
  , view
  , nonpayable
  , payable
    -- * Variáveis de estado
  , stateVar
  , stateVarInit
  , publicVar
  , constant
  , immutable
  , immutableInit
    -- * Funções
  , fn
  , ctor
  , ctorPayable
  , receive
  , fallback
    -- * Eventos, erros e modificadores
  , event
  , customError
  , fileEvent
  , fileError
  , modifier
  , modifierV
    -- * Interfaces
  , IfaceM
  , interface
  , ifaceFn
    -- * Programa
  , program
  , validIdentifier
  , reservedWords
  ) where

import Control.Monad (unless)
import Control.Monad.Fix (MonadFix)
import Control.Monad.Trans.State.Lazy (State, modify, runState)
import Data.Kind (Constraint, Type)
import Data.List (nub)
import qualified Data.Map.Strict as Map
import Data.Proxy (Proxy (..))
import qualified Data.Set as Set
import Data.Set (Set)
import Data.Typeable (Typeable)
import GHC.TypeLits (ErrorMessage (..), TypeError)
import SolPbt.Core.Interp (Mutability (..), Scontract (..), Sctor_decl (..), Serror_decl (..),
                           Sevent_decl (..), Sexpr, Sfun_decl (..), Smod_decl (..), Sprogram (..),
                           Sstmt, Sstruct_decl (..), Senum_decl (..), Sty (..), Svar_decl (..),
                           Visibility (..), Vkind (..))
import SolPbt.EDSL.Code
import SolPbt.EDSL.Exp hiding ((+), (-), (*), (/), (%), (**), (==), (/=), (<), (<=), (>), (>=), (&&), (||), not)
import SolPbt.EDSL.Types

-- * Contratos

-- | Uma declaração: o nome e a geração, a partir dos nomes reservados.
data Gen a = Gen {genName :: String, genRun :: Set String -> Er a}

data CB = CB
  { cbVars :: [Gen Svar_decl]
  , cbFuns :: [Gen Sfun_decl]
  , cbCtors :: [Gen Sctor_decl]
  , cbEvents :: [Gen Sevent_decl]
  , cbErrors :: [Gen Serror_decl]
  , cbMods :: [Gen Smod_decl]
  , cbReceive :: [Gen Sfun_decl]
  , cbFallback :: [Gen Sfun_decl]
  }

emptyCB :: CB
emptyCB = CB [] [] [] [] [] [] [] []

-- | O construtor das declarações do contrato @ctr@.
newtype ContractM (ctr :: Type) a = ContractM (State CB a)
  deriving (Functor, Applicative, Monad, MonadFix)

addWith :: (CB -> [Gen x] -> CB) -> Gen x -> ContractM ctr ()
addWith f g = ContractM (modify (\cb -> f cb [g]))

-- | Um contrato ou uma interface da EDSL: o nome Solidity (o nome do tipo
-- @ctr@), as declarações e os handles devolvidos pelo construtor.
data ContractDef (ctr :: Type) a = ContractDef
  { contractName :: String
  , cdIface :: Bool
  , cdBuild :: CB
  , handles :: a
  }

contract :: forall ctr a. Typeable ctr => ContractM ctr a -> ContractDef ctr a
contract (ContractM m) = ContractDef (typeName (Proxy @ctr)) False cb a
  where
    (a, cb) = runState m emptyCB

data AnyContract where
  AnyContract :: ContractDef ctr a -> AnyContract

anyContract :: ContractDef ctr a -> AnyContract
anyContract = AnyContract

-- * Parâmetros

-- | Um parâmetro (ou retorno) com o tipo @t@ e uma sugestão de nome.
newtype Arg (t :: Type) = Arg String

-- | @arg \@UInt256 "value"@; o tipo pode ficar para a inferência.
arg :: forall t. String -> Arg t
arg = Arg

-- | Especificações de parâmetros: @()@, um 'Arg' ou uma tupla de 'Arg'.
class SolTypes ps => ParamSpec spec (ps :: [Type]) | spec -> ps where
  specHints :: spec -> [String]
  specVars :: spec -> [String] -> Tup (Exp ctr PureE 'LLocal) ps

instance ParamSpec () '[] where
  specHints () = []
  specVars () _ = ()

instance SolType a => ParamSpec (Arg a) '[a] where
  specHints (Arg x) = [x]
  specVars _ xs = EVar (xs !! 0)

instance (SolType a, SolType b) => ParamSpec (Arg a, Arg b) '[a, b] where
  specHints (Arg x, Arg y) = [x, y]
  specVars _ xs = (EVar (xs !! 0), EVar (xs !! 1))

instance (SolType a, SolType b, SolType c) => ParamSpec (Arg a, Arg b, Arg c) '[a, b, c] where
  specHints (Arg x, Arg y, Arg z) = [x, y, z]
  specVars _ xs = (EVar (xs !! 0), EVar (xs !! 1), EVar (xs !! 2))

instance (SolType a, SolType b, SolType c, SolType d)
    => ParamSpec (Arg a, Arg b, Arg c, Arg d) '[a, b, c, d] where
  specHints (Arg x, Arg y, Arg z, Arg w) = [x, y, z, w]
  specVars _ xs = (EVar (xs !! 0), EVar (xs !! 1), EVar (xs !! 2), EVar (xs !! 3))

instance (SolType a, SolType b, SolType c, SolType d, SolType e)
    => ParamSpec (Arg a, Arg b, Arg c, Arg d, Arg e) '[a, b, c, d, e] where
  specHints (Arg x, Arg y, Arg z, Arg w, Arg u) = [x, y, z, w, u]
  specVars _ xs = (EVar (xs !! 0), EVar (xs !! 1), EVar (xs !! 2), EVar (xs !! 3), EVar (xs !! 4))

instance (SolType a, SolType b, SolType c, SolType d, SolType e, SolType f)
    => ParamSpec (Arg a, Arg b, Arg c, Arg d, Arg e, Arg f) '[a, b, c, d, e, f] where
  specHints (Arg x, Arg y, Arg z, Arg w, Arg u, Arg v) = [x, y, z, w, u, v]
  specVars _ xs =
    (EVar (xs !! 0), EVar (xs !! 1), EVar (xs !! 2), EVar (xs !! 3), EVar (xs !! 4), EVar (xs !! 5))

-- * Visibilidade e mutabilidade

public :: VisS 'VPublic
public = SPublic

external :: VisS 'VExternal
external = SExternal

internal :: VisS 'VInternal
internal = SInternal

private :: VisS 'VPrivate
private = SPrivate

pureFn :: MutS 'MPure
pureFn = SPure

view :: MutS 'MView
view = SView

nonpayable :: MutS 'MNonpayable
nonpayable = SNonpayable

payable :: MutS 'MPayable
payable = SPayable

-- * Variáveis de estado

-- | Uma variável de estado não é @external@; a pública tem getter ([wt_var]).
type family VarVisOk (v :: VisK) (t :: Type) :: Constraint where
  VarVisOk 'VExternal _ = TypeError ('Text "variáveis de estado não são external")
  VarVisOk 'VPublic t = GetterOk t
  VarVisOk _ _ = ()

varDecl :: forall t. SolType t => String -> Visibility -> Maybe (Er Sexpr) -> Vkind -> Gen Svar_decl
varDecl n vis ini kind = Gen n (\_ -> do
  st <- erTy (Proxy @t)
  i <- sequence ini
  pure (MkSVar n st vis i kind))

-- | Uma variável de estado sem inicializador (o valor padrão do tipo).
stateVar :: forall t v ctr. (SolType t, NotMem t, VarVisOk v t)
         => VisS v -> String -> ContractM ctr (Exp ctr ViewE 'LStore t)
stateVar v n = do
  addWith (\cb g -> cb {cbVars = cbVars cb <> g}) (varDecl @t n (visVal v) Nothing VkVar)
  pure (EState n)

-- | Uma variável de estado de tipo valor com inicializador, avaliado antes do
-- construtor ([wt_var]).
stateVarInit :: forall t v ctr e l. (ValueType t, VarVisOk v t)
             => VisS v -> String -> Exp ctr e l t -> ContractM ctr (Exp ctr ViewE 'LStore t)
stateVarInit v n e = do
  addWith (\cb g -> cb {cbVars = cbVars cb <> g}) (varDecl @t n (visVal v) (Just (eraseP e)) VkVar)
  pure (EState n)

-- | Uma variável pública, com o handle do getter para chamadas externas.
publicVar :: forall t ctr. (SolType t, NotMem t, GetterOk t)
          => String -> ContractM ctr (Exp ctr ViewE 'LStore t,
                                      Fn ctr (GetterKeys t) (MemOfs (GetterRets t)) 'VExternal 'MView)
publicVar n = do
  x <- stateVar @t public n
  pure (x, Fn n)

-- | Uma constante: o inicializador é uma expressão constante (literais,
-- outras constantes, operadores, conversões), avaliada em cada uso.
constant :: forall t v ctr e l. (ValueType t, VarVisOk v t, Require (PermLe (PermOfE e) 'PConst)
                                   ('Text "o inicializador de uma constante é uma expressão constante"))
         => VisS v -> String -> Exp ctr e l t -> ContractM ctr (Exp ctr ConstE 'R t)
constant v n e = do
  addWith (\cb g -> cb {cbVars = cbVars cb <> g}) (varDecl @t n (visVal v) (Just (eraseP e)) VkConst)
  pure (EConst n (staticLit e))

-- | Uma variável @immutable@ de tipo valor (sem 'Str'), atribuída no construtor.
immutable :: forall t v ctr. (ValueType t, WordType t, VarVisOk v t)
          => VisS v -> String -> ContractM ctr (Exp ctr ViewE 'LImm t)
immutable v n = do
  addWith (\cb g -> cb {cbVars = cbVars cb <> g}) (varDecl @t n (visVal v) Nothing VkImmut)
  pure (EImm n)

immutableInit :: forall t v ctr e l. (ValueType t, WordType t, VarVisOk v t)
              => VisS v -> String -> Exp ctr e l t -> ContractM ctr (Exp ctr ViewE 'LImm t)
immutableInit v n e = do
  addWith (\cb g -> cb {cbVars = cbVars cb <> g}) (varDecl @t n (visVal v) (Just (eraseP e)) VkImmut)
  pure (EImm n)

-- * Funções

-- | Gera parâmetros (nomes novos), roda o corpo e devolve os comandos.
genBody :: forall s pspec ps rspec rs b ctr. (ParamSpec pspec ps, ParamSpec rspec rs, ToBody b s,
                                              CtrS s ~ ctr)
        => Set String -> pspec -> rspec
        -> (Tup (Exp ctr PureE 'LLocal) ps -> Tup (Exp ctr PureE 'LLocal) rs -> b)
        -> Er ([(String, Sty)], [(String, Sty)], [(String, [Sexpr])], [Sstmt])
genBody reserved pspec rspec lam = do
  ((ps, rs, ms), stmts) <- runCodeTop reserved (do
    pns <- mapM freshName (specHints pspec)
    rns <- mapM freshName (specHints rspec)
    pts <- liftEr (erLocTys (Proxy @ps))
    rts <- liftEr (erLocTys (Proxy @rs))
    let Body mods code = toBody @b @s (lam (specVars @pspec @ps @ctr pspec pns) (specVars @rspec @rs @ctr rspec rns))
    ms <- liftEr (mapM (\(ModUse n args) -> (n,) <$> args) mods)
    ss <- nested code
    mapM_ emitStmt ss
    pure (zip pns pts, zip rns rts, ms))
  pure (ps, rs, ms, stmts)

-- | Uma função: visibilidade, mutabilidade, nome, parâmetros, retornos (com
-- nome: o corpo recebe as locais deles) e o corpo.
--
-- > transfer <- fn public nonpayable "transfer" (arg "to", arg "value") (arg @Bool "ok") $
-- >   \(to, value) _ -> do ...
fn :: forall v m ps rs ctr pspec rspec b.
      ( ParamSpec pspec ps, ParamSpec rspec rs, FnOk v m, ParamsOk v ps, RetsOk rs
      , ToBody b (FnS ctr v m rs) )
   => VisS v -> MutS m -> String -> pspec -> rspec
   -> (Tup (Exp ctr PureE 'LLocal) ps -> Tup (Exp ctr PureE 'LLocal) rs -> b)
   -> ContractM ctr (Fn ctr ps rs v m)
fn v m n pspec rspec lam = do
  addWith (\cb g -> cb {cbFuns = cbFuns cb <> g}) (Gen n (\reserved -> do
    (ps, rs, ms, stmts) <- genBody @(FnS ctr v m rs) reserved pspec rspec lam
    pure (MkSFun n ps rs (visVal v) (mutVal m) stmts ms)))
  pure (Fn n)

ctorWith :: forall pay pspec ps ctr b. (ParamSpec pspec ps, ParamsOk 'VPublic ps, ToBody b (CtorCtx ctr pay))
         => Bool -> pspec -> (Tup (Exp ctr PureE 'LLocal) ps -> b) -> ContractM ctr ()
ctorWith pay pspec lam =
  addWith (\cb g -> cb {cbCtors = cbCtors cb <> g}) (Gen "constructor" (\reserved -> do
    (ps, _, ms, stmts) <- genBody @(CtorCtx ctr pay) reserved pspec () (\xs () -> lam xs)
    pure (MkSCtor ps stmts ms pay)))

-- | O construtor (no máximo um por contrato).
ctor :: forall pspec ps ctr b. (ParamSpec pspec ps, ParamsOk 'VPublic ps, ToBody b (CtorCtx ctr 'False))
     => pspec -> (Tup (Exp ctr PureE 'LLocal) ps -> b) -> ContractM ctr ()
ctor = ctorWith @'False False

ctorPayable :: forall pspec ps ctr b. (ParamSpec pspec ps, ParamsOk 'VPublic ps, ToBody b (CtorCtx ctr 'True))
            => pspec -> (Tup (Exp ctr PureE 'LLocal) ps -> b) -> ContractM ctr ()
ctorPayable = ctorWith @'True True

-- | @receive() external payable@ (no máximo um).
receive :: forall ctr b. ToBody b (FnS ctr 'VExternal 'MPayable '[]) => b -> ContractM ctr ()
receive body =
  addWith (\cb g -> cb {cbReceive = cbReceive cb <> g}) (Gen "receive" (\reserved -> do
    (_, _, ms, stmts) <- genBody @(FnS ctr 'VExternal 'MPayable '[]) reserved () () (\() () -> body)
    pure (MkSFun "receive" [] [] External Payable stmts ms)))

type family FallbackMut (m :: MutK) :: Constraint where
  FallbackMut 'MNonpayable = ()
  FallbackMut 'MPayable = ()
  FallbackMut _ = TypeError ('Text "fallback é nonpayable ou payable")

-- | @fallback() external [payable]@ (no máximo um).
fallback :: forall m ctr b. (FallbackMut m, ToBody b (FnS ctr 'VExternal m '[]))
         => MutS m -> b -> ContractM ctr ()
fallback m body =
  addWith (\cb g -> cb {cbFallback = cbFallback cb <> g}) (Gen "fallback" (\reserved -> do
    (_, _, ms, stmts) <- genBody @(FnS ctr 'VExternal m '[]) reserved () () (\() () -> body)
    pure (MkSFun "fallback" [] [] External (mutVal m) stmts ms)))

-- * Eventos, erros e modificadores

class EventTys (ps :: [Type]) where
  eventTys :: Proxy ps -> Er [(Sty, Bool)]

instance EventTys '[] where
  eventTys _ = pure []

instance {-# OVERLAPPING #-} (SolType t, EventTys ps) => EventTys (Indexed t ': ps) where
  eventTys _ = (:) <$> ((,True) <$> erTy (Proxy @t)) <*> eventTys (Proxy @ps)

instance {-# OVERLAPPABLE #-} (SolType t, EventTys ps) => EventTys (t ': ps) where
  eventTys _ = (:) <$> ((,False) <$> erTy (Proxy @t)) <*> eventTys (Proxy @ps)

-- | Um evento: @event \@'[Indexed Address, UInt256] "Deposit"@.
event :: forall ps ctr. (EventTys ps, EventParamsOk ps) => String -> ContractM ctr (Event ctr ps)
event n = do
  addWith (\cb g -> cb {cbEvents = cbEvents cb <> g}) (Gen n (\_ -> MkSEvent n <$> eventTys (Proxy @ps)))
  pure (Event n (pure ()))

-- | Um erro customizado.
customError :: forall ps ctr. (SolTypes ps, ErrorParamsOk ps) => String -> ContractM ctr (ErrorH ctr ps)
customError n = do
  addWith (\cb g -> cb {cbErrors = cbErrors cb <> g}) (Gen n (\_ -> MkSError n <$> erTys (Proxy @ps)))
  pure (ErrorH n (pure ()))

-- | Um evento de nível de arquivo (F13c, ADR 0033), que qualquer contrato
-- emite: @transferred :: Event ctr '[Indexed Address, UInt256]@,
-- @transferred = fileEvent "Transferred"@. A declaração entra no programa
-- quando um contrato o usa. As structs e os enums dos parâmetros são de
-- nível de arquivo.
fileEvent :: forall ps ctr. (EventTys ps, EventParamsOk ps, FileDeclOk (UnIdxs ps)) => String -> Event ctr ps
fileEvent n = Event n (eventTys (Proxy @ps) >>= \ts -> erInfo mempty {tiFileEvents = [MkSEvent n ts]})

-- | Um erro customizado de nível de arquivo (F13c).
fileError :: forall ps ctr. (SolTypes ps, ErrorParamsOk ps, FileDeclOk ps) => String -> ErrorH ctr ps
fileError n = ErrorH n (erTys (Proxy @ps) >>= \ts -> erInfo mempty {tiFileErrors = [MkSError n ts]})

-- | Os parâmetros de uma declaração de nível de arquivo só nomeiam structs e
-- enums de nível de arquivo.
type FileDeclOk (ps :: [Type]) =
  Require (AllShared ps) ('Text "uma declaração de nível de arquivo só usa structs e enums de nível de arquivo (FileScope)")

modWith :: forall p v pspec ps ctr. (ParamSpec pspec ps)
        => String -> pspec -> (Tup (Exp ctr PureE 'LLocal) ps -> ModBody (ModCtx ctr p v))
        -> ContractM ctr (Modifier ctr ps p v)
modWith n pspec body = do
  addWith (\cb g -> cb {cbMods = cbMods cb <> g}) (Gen n (\reserved -> do
    (ps, (), stmts) <- (\((a, b), c) -> (a, b, c)) <$> runCodeTop reserved (do
      pns <- mapM freshName (specHints pspec)
      pts <- liftEr (erLocTys (Proxy @ps))
      let ModBody code = body (specVars @pspec @ps @ctr pspec pns)
      ss <- nested code
      mapM_ emitStmt ss
      pure (zip pns pts, ()))
    pure (MkSMod n ps stmts)))
  pure (Modifier n)

-- | Um modificador que não usa @msg.value@; a mutabilidade dada limita o
-- corpo e as funções às quais ele se aplica.
--
-- > onlyOwner <- modifier view "onlyOwner" () $ \() -> before $ ...
modifier :: forall m pspec ps ctr. ParamSpec pspec ps
         => MutS m -> String -> pspec -> (Tup (Exp ctr PureE 'LLocal) ps -> ModBody (ModCtx ctr (PermOf m) 'False))
         -> ContractM ctr (Modifier ctr ps (PermOf m) 'False)
modifier _ = modWith @(PermOf m) @'False

-- | Um modificador que usa @msg.value@: só se aplica a funções que o permitem.
modifierV :: forall m pspec ps ctr. ParamSpec pspec ps
          => MutS m -> String -> pspec -> (Tup (Exp ctr PureE 'LLocal) ps -> ModBody (ModCtx ctr (PermOf m) 'True))
          -> ContractM ctr (Modifier ctr ps (PermOf m) 'True)
modifierV _ = modWith @(PermOf m) @'True

-- * Interfaces

-- | O construtor de uma interface: só assinaturas de funções @external@.
newtype IfaceM (ctr :: Type) a = IfaceM (State [Gen Sfun_decl] a)
  deriving (Functor, Applicative, Monad, MonadFix)

interface :: forall ctr a. Typeable ctr => IfaceM ctr a -> ContractDef ctr a
interface (IfaceM m) = ContractDef (typeName (Proxy @ctr)) True emptyCB {cbFuns = fs} a
  where
    (a, fs) = runState m []

-- | Uma função de interface: @external@, sem corpo, sem structs nem enums.
ifaceFn :: forall m ps rs ctr pspec rspec.
           ( ParamSpec pspec ps, ParamSpec rspec rs, ParamsOk 'VExternal ps, RetsOk rs
           , Require (AllShared ps) ('Text "interfaces só usam structs e enums de nível de arquivo (FileScope)")
           , Require (AllShared rs) ('Text "interfaces só usam structs e enums de nível de arquivo (FileScope)") )
        => MutS m -> String -> pspec -> rspec -> IfaceM ctr (Fn ctr ps rs 'VExternal m)
ifaceFn m n pspec rspec = do
  IfaceM (modify (<> [Gen n (\reserved -> do
    ((ps, rs), _) <- runCodeTop reserved (do
      pns <- mapM freshName (specHints pspec)
      rns <- mapM freshName (specHints rspec)
      pts <- liftEr (erLocTys (Proxy @ps))
      rts <- liftEr (erLocTys (Proxy @rs))
      pure (zip pns pts, zip rns rts))
    pure (MkSFun n ps rs External (mutVal m) [] []))]))
  pure (Fn n)

-- * Programa

-- | Palavras que não podem ser nomes: as reservadas e as palavras-chave do
-- Solidity, os nomes de tipos elementares e os nomes globais que a forma
-- concreta usa (@msg@, @block@, @require@, ...).
reservedWords :: Set String
reservedWords = Set.fromList $
  [ "abstract", "after", "alias", "anonymous", "apply", "as", "assembly", "auto", "break", "byte"
  , "calldata", "case", "catch", "constant", "constructor", "continue", "contract", "copyof"
  , "days", "default", "define", "delete", "do", "else", "emit", "enum", "error", "ether", "event"
  , "external", "fallback", "false", "final", "finney", "fixed", "for", "function", "global"
  , "gwei", "hex", "hours", "if", "immutable", "implements", "import", "in", "indexed", "inline"
  , "interface", "internal", "is", "layout", "let", "library", "macro", "mapping", "match"
  , "memory", "minutes", "modifier", "mutable", "new", "null", "of", "override", "partial"
  , "payable", "pragma", "private", "promise", "public", "pure", "receive", "reference"
  , "relocatable", "return", "returns", "sealed", "seconds", "sizeof", "static", "storage"
  , "string", "struct", "super", "supports", "switch", "szabo", "this", "throw", "transient"
  , "true", "try", "type", "typedef", "typeof", "ufixed", "unchecked", "unicode", "using", "var"
  , "view", "virtual", "weeks", "wei", "while", "years", "address", "bool", "bytes", "int", "uint"
  , "msg", "block", "tx", "abi", "require", "assert", "revert", "keccak256", "sha256"
  , "ripemd160", "ecrecover", "addmod", "mulmod", "gasleft", "blockhash", "blobhash"
  , "selfdestruct", "now", "suicide", "_" ]
  <> ["int" <> show n | n <- widths] <> ["uint" <> show n | n <- widths]
  <> ["bytes" <> show n | n <- [1 :: Int .. 32]]
  where
    widths = [8, 16 .. 256 :: Int]

validIdentifier :: String -> Bool
validIdentifier x = validChars x && Set.notMember x reservedWords
  where
    validChars [] = False
    validChars (c : cs) = startC c && all restC cs
    startC ch = ch `elem` ['a' .. 'z'] || ch `elem` ['A' .. 'Z'] || ch == '_' || ch == '$'
    restC ch = startC ch || ch `elem` ['0' .. '9']

dups :: [String] -> [String]
dups xs = nub [x | (x, n) <- Map.toList (Map.fromListWith (+) [(y, 1 :: Int) | y <- xs]), n > 1]

-- | Monta o programa na forma concreta. Os erros são os residuais (ADR 0020):
-- nomes de membros repetidos ou inválidos, structs diferentes com o mesmo
-- nome, struct recursiva, enum inválido, contrato referenciado fora do
-- programa, literal inválido ou índice literal fora do array. As structs,
-- enums, eventos e erros de nível de arquivo (F13c, ADR 0033) usados pelos
-- contratos vão para o nível do arquivo; os nomes deles não se repetem nem
-- coincidem com nomes de contratos ou de membros, e os nomes de locais os
-- evitam (a primeira montagem os descobre).
program :: [AnyContract] -> Either String Sprogram
program cs = do
  let names = [contractName c | AnyContract c <- cs]
  mapM_ (\x -> Left ("dois contratos com o nome " <> x)) (dups names)
  mapM_ (\x -> if validIdentifier x then Right () else Left ("nome de contrato inválido: " <> x)) names
  first <- mapM (assemble names) cs
  let fileNames i = map (\(MkSStruct n _) -> n) (tiFileStructs i) <> map (\(MkSEnum n _) -> n) (tiFileEnums i)
                    <> map (\(MkSEvent n _) -> n) (tiFileEvents i) <> map (\(MkSError n _) -> n) (tiFileErrors i)
      fnames = nub (concatMap (fileNames . snd) first)
  mapM_ (\x -> if validIdentifier x then Right () else Left ("nome inválido no nível do arquivo: " <> x)) fnames
  second <- mapM (assemble (names <> fnames)) cs
  let infos = map snd second
  fsts <- mergeStructs (concatMap tiFileStructs infos)
  fens <- mergeEnums (concatMap tiFileEnums infos)
  fevs <- mergeSame "eventos" (\(MkSEvent n _) -> n) (concatMap tiFileEvents infos)
  fers <- mergeSame "erros" (\(MkSError n _) -> n) (concatMap tiFileErrors infos)
  -- Uma struct de nível de arquivo só nomeia tipos de nível de arquivo e
  -- contratos: uma struct ou um enum de contrato não é visível ali.
  let visible = names <> [n | MkSStruct n _ <- fsts] <> [n | MkSEnum n _ <- fens]
      named = \case
        SyNamed x -> [x]
        SyMapping k v -> named k <> named v
        SyArray t _ -> named t
        SyDArray t -> named t
        SyMem t -> named t
        _ -> []
  mapM_ (\(MkSStruct n fs) -> mapM_ (\x -> unless (x `elem` visible) $
           Left ("a struct de nível de arquivo " <> n <> " usa o tipo " <> x <> ", que não é de nível de arquivo"))
           (concatMap (named . snd) fs)) fsts
  pure (MkSProgram fsts fens fevs fers (map fst second))

-- | Declarações de nível de arquivo com o mesmo nome têm a mesma definição.
mergeSame :: Eq d => String -> (d -> String) -> [d] -> Either String [d]
mergeSame what name ds = mapM check (Map.toList byName)
  where
    byName = Map.fromListWith (flip (<>)) [(name d, [d]) | d <- ds]
    check (n, d : rest)
      | any (/= d) rest = Left ("dois " <> what <> " diferentes de nível de arquivo com o nome " <> n)
      | otherwise = Right d
    check (n, []) = Left ("declaração vazia: " <> n)

assemble :: [String] -> AnyContract -> Either String (Scontract, TyInfo)
assemble names (AnyContract c)
  | cdIface c = inContract (assembleIface names c)
  | otherwise = inContract (assembleContract names c)
  where
    inContract = either (\e -> Left (contractName c <> ": " <> e)) Right

assembleIface :: [String] -> ContractDef ctr a -> Either String (Scontract, TyInfo)
assembleIface names c = do
  let fs = cbFuns (cdBuild c)
      fnames = map genName fs
      reserved = reservedWords <> Set.fromList (names <> fnames)
  checkNames (names <> fnames) fnames
  (funs, info) <- runEr (mapM (`genRun` reserved) fs)
  checkInfo names info
  pure (MkSContract (contractName c) [] [] [] funs Nothing [] [] [] True Nothing Nothing, info)

checkNames :: [String] -> [String] -> Either String ()
checkNames scope own = do
  mapM_ (\x -> if validIdentifier x then Right () else Left ("nome inválido: " <> x)) own
  mapM_ (\x -> Left ("nome repetido: " <> x)) (dups scope)

-- | Os erros acumulados pelos tipos e os contratos referenciados.
checkInfo :: [String] -> TyInfo -> Either String ()
checkInfo names info = do
  mapM_ Left (take 1 (tiErrors info))
  mapM_ (\x -> if x `elem` names then Right ()
               else Left ("o tipo do contrato " <> x <> " é usado, mas o contrato não está no programa"))
        (tiContracts info)

data Parts = Parts
  { pVars :: [Svar_decl]
  , pFuns :: [Sfun_decl]
  , pCtor :: Maybe Sctor_decl
  , pEvents :: [Sevent_decl]
  , pErrors :: [Serror_decl]
  , pMods :: [Smod_decl]
  , pReceive :: Maybe Sfun_decl
  , pFallback :: Maybe Sfun_decl
  }

assembleContract :: [String] -> ContractDef ctr a -> Either String (Scontract, TyInfo)
assembleContract names c = do
  let cb = cdBuild c
      members = map genName (cbVars cb) <> map genName (cbFuns cb) <> map genName (cbEvents cb)
                <> map genName (cbErrors cb)
      mods = map genName (cbMods cb)
      reserved0 = reservedWords <> Set.fromList (names <> members <> mods)
  checkNames (names <> members <> mods) (members <> mods)
  atMostOne "constructor" (cbCtors cb)
  atMostOne "receive" (cbReceive cb)
  atMostOne "fallback" (cbFallback cb)
  -- Primeira passagem: os tipos usados; a segunda reserva também os nomes deles.
  (_, info0) <- runEr (gen reserved0 cb)
  let tnames = nub (map (\(MkSStruct n _) -> n) (tiStructs info0) <> map (\(MkSEnum n _) -> n) (tiEnums info0))
  (parts, info) <- runEr (gen (reserved0 <> Set.fromList tnames) cb)
  checkInfo names info
  structs <- mergeStructs (tiStructs info)
  enums <- mergeEnums (tiEnums info)
  checkNames (names <> tnames <> members <> mods) tnames
  pure ( MkSContract (contractName c) structs enums (pVars parts) (pFuns parts) (pCtor parts)
           (pEvents parts) (pErrors parts) (pMods parts) False (pReceive parts) (pFallback parts)
       , info )
  where
    atMostOne what xs = if length xs > 1 then Left ("mais de um " <> what) else Right ()
    gen reserved cb = do
      vs <- mapM (`genRun` reserved) (cbVars cb)
      fs <- mapM (`genRun` reserved) (cbFuns cb)
      k <- mapM (`genRun` reserved) (cbCtors cb)
      evs <- mapM (`genRun` reserved) (cbEvents cb)
      ers <- mapM (`genRun` reserved) (cbErrors cb)
      ms <- mapM (`genRun` reserved) (cbMods cb)
      rv <- mapM (`genRun` reserved) (cbReceive cb)
      fb <- mapM (`genRun` reserved) (cbFallback cb)
      pure (Parts vs fs (first k) evs ers ms (first rv) (first fb))
    first = foldr (const . Just) Nothing

-- | Structs com o mesmo nome precisam ter a mesma definição; os campos têm
-- nomes válidos e distintos.
mergeStructs :: [Sstruct_decl] -> Either String [Sstruct_decl]
mergeStructs ds = mapM check (Map.toList byName)
  where
    byName = Map.fromListWith (flip (<>)) [(n, [d]) | d@(MkSStruct n _) <- ds]
    check (n, d@(MkSStruct _ fs) : rest)
      | any (\(MkSStruct _ fs') -> fs' /= fs) rest = Left ("duas structs diferentes com o nome " <> n)
      | null fs = Left ("a struct " <> n <> " não tem campos")
      | (x : _) <- filter (not . validIdentifier) (map fst fs) =
          Left ("campo inválido " <> x <> " na struct " <> n)
      | (x : _) <- dups (map fst fs) = Left ("campo repetido " <> x <> " na struct " <> n)
      | otherwise = Right d
    check (n, []) = Left ("struct sem declaração: " <> n)

mergeEnums :: [Senum_decl] -> Either String [Senum_decl]
mergeEnums ds = mapM check (Map.toList byName)
  where
    byName = Map.fromListWith (flip (<>)) [(n, [d]) | d@(MkSEnum n _) <- ds]
    check (n, d@(MkSEnum _ ms) : rest)
      | any (\(MkSEnum _ ms') -> ms' /= ms) rest = Left ("dois enums diferentes com o nome " <> n)
      | (x : _) <- filter (not . validIdentifier) ms = Left ("membro inválido " <> x <> " no enum " <> n)
      | (x : _) <- dups ms = Left ("membro repetido " <> x <> " no enum " <> n)
      | otherwise = Right d
    check (n, []) = Left ("enum sem declaração: " <> n)
