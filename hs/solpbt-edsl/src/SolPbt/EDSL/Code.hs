{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Comandos da EDSL (F5, ADR 0020): a mônada 'Code', indexada pelo contexto
-- do comando ('SCtx'), e os comandos, com as regras de tipagem como
-- restrições.
--
-- Locais são ligadas por binders Haskell: o nome Solidity de cada local é
-- novo na função e diferente dos nomes de membros, tipos, modificadores e
-- contratos (R-SHADOW por construção). Corpos de @if@, @while@ e @unchecked@
-- devolvem @()@, então uma local não escapa do bloco.
module SolPbt.EDSL.Code
  ( -- * Mônada
    Code
  , runCodeTop
  , liftEr
  , freshName
  , emitStmt
  , nested
    -- * Locais
  , local
  , local0
    -- * Atribuição
  , Src
  , AssignOk
  , (.=)
  , (+=)
  , (-=)
  , (*=)
  , opAssign
  , delete
  , push
  , push0
  , pop
    -- * Controle
  , ifThen
  , ifElse
  , while
  , break_
  , continue_
  , unchecked
  , block
  , ret
  , ret_
  , rets
  , require
  , requireS
  , require_
  , revert
  , revertS
  , revert_
  , assert
    -- * Eventos e erros
  , Event (..)
  , ErrorH (..)
  , emit
  , revertWith
  , requireWith
    -- * Chamadas
  , call_
  , callAs
  , ext_
  , extV_
  , extAs
  , extVAs
  , CallValue (..)
    -- * Tuplas
  , VarsTup
  , callTup
  , extTup
  , Skip (..)
  , Target
  , TargetsOf
  , TupSrc
  , fromCall
  , fromExt
  , tupleOf
  , assignTup
  , lowCall_
  , lowCallAs
  , lowCallInto
  , lowCallIntoState
  , Catches
  , catchError
  , catchErrorAs
  , catchPanic
  , catchPanic_
  , catchAll
  , TryBind (..)
  , try_
  , tryV_
    -- * Modificadores e corpos
  , Modifier (..)
  , ModBody (..)
  , around
  , before
  , after
  , ModUse (..)
  , use
  , Body (..)
  , ToBody (..)
  , withMods
  ) where

import Data.Kind (Constraint, Type)
import Data.Proxy (Proxy (..))
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Type.Bool (If, Not, type (||))
import GHC.TypeLits (ErrorMessage (..), TypeError)
import SolPbt.Core.Interp (Binop (..), Ltarget (..), Sexpr (..), Sstmt (..), Stup (..), Sty)
import SolPbt.Core.Utf8 (encodeUtf8)
import SolPbt.EDSL.Exp hiding ((+), (-), (*), (/), (%), (**), (==), (/=), (<), (<=), (>), (>=), (&&), (||), not)
import SolPbt.EDSL.Types

-- * Mônada

data CSt = CSt
  { csOut :: [Sstmt]        -- ^ comandos emitidos, do último para o primeiro
  , csUsed :: Set String    -- ^ nomes ocupados: reservados e locais da função
  , csInfo :: TyInfo
  }

-- | Comandos no contexto @s@ que produzem um @a@ (em geral, locais ligadas).
newtype Code (s :: SCtx) a = Code {unCode :: CSt -> Either String (a, CSt)}

instance Functor (Code s) where
  fmap f (Code g) = Code (fmap (\(a, st) -> (f a, st)) . g)

instance Applicative (Code s) where
  pure a = Code (\st -> Right (a, st))
  Code f <*> Code g = Code (\st -> case f st of
                                     Left err -> Left err
                                     Right (h, st') -> fmap (\(a, st'') -> (h a, st'')) (g st'))

instance Monad (Code s) where
  Code g >>= k = Code (\st -> case g st of
                                Left err -> Left err
                                Right (a, st') -> unCode (k a) st')

-- | Roda os comandos com os nomes reservados dados, no contexto de uma
-- tradução ('Er'), e devolve os comandos emitidos.
runCodeTop :: Set String -> Code s a -> Er (a, [Sstmt])
runCodeTop reserved (Code g) = do
  info0 <- erWith (\i -> (i, i))
  case g (CSt [] reserved info0) of
    Left err -> erErr err
    Right (a, st) -> erWith (const ((), csInfo st)) >> pure (a, reverse (csOut st))

liftEr :: Er a -> Code s a
liftEr m = Code (\st -> case runErFrom (csInfo st) m of
                          Left err -> Left err
                          Right (a, i) -> Right (a, st {csInfo = i}))

-- | Um nome novo a partir de uma sugestão: a própria sugestão, se for um
-- identificador livre, ou ela com um sufixo.
freshName :: String -> Code s String
freshName hint = Code (\st ->
  let base = if validIdent hint then hint else "v"
      x = case filter (`Set.notMember` csUsed st) [base <> "_" <> show k | k <- [1 :: Int ..]] of
        _ | base `Set.notMember` csUsed st -> base
        y : _ -> y
        [] -> base
  in Right (x, st {csUsed = Set.insert x (csUsed st)}))

validIdent :: String -> Bool
validIdent [] = False
validIdent (c : cs) = startC c && all restC cs
  where
    startC ch = ch `elem` ['a' .. 'z'] || ch `elem` ['A' .. 'Z'] || ch == '_' || ch == '$'
    restC ch = startC ch || ch `elem` ['0' .. '9']

emitStmt :: Sstmt -> Code s ()
emitStmt s = Code (\st -> Right ((), st {csOut = s : csOut st}))

-- | Roda um bloco aninhado (outro contexto) e devolve os comandos dele.
nested :: Code s' () -> Code s [Sstmt]
nested (Code g) = Code (\st -> case g st {csOut = []} of
                                 Left err -> Left err
                                 Right ((), st') -> Right (reverse (csOut st'), st' {csOut = csOut st}))

erase :: Exp ctr e l t -> Code s Sexpr
erase = liftEr . eraseP

ty :: forall t s. SolType t => Code s Sty
ty = liftEr (erLocTy (Proxy @t))

-- * Locais

-- | Declara uma local inicializada: @T x = e;@. O tipo da local é o da
-- expressão; um tipo referência sem 'Mem' é um ponteiro de storage.
local :: forall t s e l. (SolType t, EffOk e s) => String -> Exp (CtrS s) e l t
      -> Code s (Exp (CtrS s) PureE 'LLocal t)
local hint e = do
  x <- freshName hint
  st <- ty @t
  se <- erase e
  emitStmt (SsDecl st x (Just se))
  pure (EVar x)

-- | Declara uma local sem inicializador (o valor padrão, ou um objeto novo em
-- memória): @local0 \@UInt256 "i"@.
local0 :: forall t s. (SolType t, Decl0Ok t) => String -> Code s (Exp (CtrS s) PureE 'LLocal t)
local0 hint = do
  x <- freshName hint
  st <- ty @t
  emitStmt (SsDecl st x Nothing)
  pure (EVar x)

-- * Atribuição

-- | O tipo da origem de uma atribuição a um lugar do tipo @t@: o próprio
-- tipo, ou, num lugar de storage de tipo referência, o objeto em memória
-- ([assign_ok]). Para copiar de storage para storage, use @copy@.
type family Src (k :: Lv) (t :: Type) :: Type where
  Src 'LStore t = If (IsValue t) t (Mem t)
  Src _ t = t

-- | O alvo é um lugar e pode ser escrito no contexto.
type family AssignOk (k :: Lv) (t :: Type) (s :: SCtx) :: Constraint where
  AssignOk 'R t _ = TypeError ('Text "o alvo da atribuição não é uma variável nem um caminho a partir de uma"
                               ':<>: 'Text " variável (tipo " ':<>: 'ShowType t ':<>: 'Text ")")
  AssignOk 'LLocal _ _ = ()
  AssignOk 'LMem _ _ = ()
  AssignOk 'LStore t s =
    ( WriteOk s
    , If (IsValue t) (() :: Constraint)
        ( MemOk t
        , Require (Not (HasStructArray t))
            ('Text "copiar para storage um objeto com array de structs (R-STRUCT-ARRAY-COPY): "
             ':<>: 'ShowType t) ) )
  AssignOk 'LImm _ s =
    ( WriteOk s
    , Require (CtorS s) ('Text "uma variável immutable só é atribuída no construtor") )

infix 1 .=, +=, -=, *=

-- | @lv = e;@
(.=) :: (AssignOk k t s, EffOk e1 s, EffOk e2 s)
     => Exp (CtrS s) e1 k t -> Exp (CtrS s) e2 l (Src k t) -> Code s ()
lv .= e = do
  slv <- liftEr (eraseE lv)
  se <- erase e
  emitStmt (SsAssign slv se)

-- | @lv op= e;@ para inteiros (e @bytesN@ nos operadores bit a bit).
opAssign :: (AssignOk k t s, EffOk e1 s, EffOk e2 s)
         => Binop -> Exp (CtrS s) e1 k t -> Exp (CtrS s) e2 l u -> Code s ()
opAssign op lv e = do
  slv <- liftEr (eraseE lv)
  se <- erase e
  emitStmt (SsOpAssign op slv se)

(+=), (-=), (*=) :: (AssignOk k t s, EffOk e1 s, EffOk e2 s, IntType t, ValueType t)
                 => Exp (CtrS s) e1 k t -> Exp (CtrS s) e2 l t -> Code s ()
(+=) = opAssign BAdd
(-=) = opAssign BSub
(*=) = opAssign BMul

-- | O alvo de @delete@: um lugar que não é mapeamento; uma local só se for de
-- tipo valor ou em memória ([delete_ok]).
type family DeleteOk (k :: Lv) (t :: Type) (s :: SCtx) :: Constraint where
  DeleteOk 'R _ _ = TypeError ('Text "delete exige uma variável ou um caminho a partir de uma variável")
  DeleteOk _ (Mapping _ _) _ = TypeError ('Text "delete de um mapeamento inteiro")
  DeleteOk 'LLocal t _ =
    Require (IsValue t || IsMem t) ('Text "delete de uma local que é ponteiro de storage")
  DeleteOk 'LMem _ _ = ()
  DeleteOk 'LStore _ s = WriteOk s
  DeleteOk 'LImm _ s = (WriteOk s, Require (CtorS s) ('Text "uma variável immutable só é atribuída no construtor"))

delete :: (DeleteOk k t s, EffOk e s) => Exp (CtrS s) e k t -> Code s ()
delete lv = liftEr (eraseE lv) >>= emitStmt . SsDelete

-- | @push@ e @pop@ só em arrays dinâmicos em storage.
type family PushTarget (k :: Lv) (s :: SCtx) :: Constraint where
  PushTarget 'LLocal s = WriteOk s
  PushTarget 'LStore s = WriteOk s
  PushTarget _ _ = TypeError ('Text "push e pop só em arrays dinâmicos em storage")

-- | O elemento empilhado: um valor, ou um objeto em memória sem array de
-- structs ([assign_ok]).
type family PushOk (t :: Type) :: Constraint where
  PushOk t = If (IsValue t) (() :: Constraint)
               ( MemOk t
               , Require (Not (HasStructArray t))
                   ('Text "copiar para storage um objeto com array de structs (R-STRUCT-ARRAY-COPY)") )

push :: (PushTarget k s, PushOk t, EffOk e1 s, EffOk e2 s)
     => Exp (CtrS s) e1 k (DArray t) -> Exp (CtrS s) e2 l (MemOf t) -> Code s ()
push lv e = do
  slv <- liftEr (eraseE lv)
  se <- erase e
  emitStmt (SsPush slv (Just se))

-- | @lv.push();@: um elemento novo com o valor padrão.
push0 :: (PushTarget k s, EffOk e s) => Exp (CtrS s) e k (DArray t) -> Code s ()
push0 lv = liftEr (eraseE lv) >>= \slv -> emitStmt (SsPush slv Nothing)

pop :: (PushTarget k s, EffOk e s) => Exp (CtrS s) e k (DArray t) -> Code s ()
pop lv = liftEr (eraseE lv) >>= emitStmt . SsPop

-- * Controle

ifThen :: EffOk e s => Exp (CtrS s) e l Bool -> Code s () -> Code s ()
ifThen c body = ifElse c body (pure ())

ifElse :: EffOk e s => Exp (CtrS s) e l Bool -> Code s () -> Code s () -> Code s ()
ifElse c a b = do
  sc <- erase c
  sa <- nested a
  sb <- nested b
  emitStmt (SsIf sc (SsBlock sa) (SsBlock sb))

while :: EffOk e s => Exp (CtrS s) e l Bool -> Code (InLoop s) () -> Code s ()
while c body = do
  sc <- erase c
  sb <- nested body
  emitStmt (SsWhile sc (SsBlock sb))

break_, continue_ :: LoopOk s => Code s ()
break_ = emitStmt SsBreak
continue_ = emitStmt SsContinue

unchecked :: NotUnck s => Code (InUnck s) () -> Code s ()
unchecked body = nested body >>= emitStmt . SsUnchecked

-- | Um bloco @{ ... }@: as locais dele não valem depois dele.
block :: Code s () -> Code s ()
block body = nested body >>= emitStmt . SsBlock

-- | O valor devolvido tem o tipo do retorno da função.
type family ReturnOk (rs :: [Type]) (t :: Type) :: Constraint where
  ReturnOk '[r] t = r ~ t
  ReturnOk '[] _ = TypeError ('Text "a função não tem retorno: use ret_")
  ReturnOk _ _ = TypeError ('Text "a função tem vários retornos: use rets")

type family Return0Ok (rs :: [Type]) :: Constraint where
  Return0Ok '[] = ()
  Return0Ok _ = TypeError ('Text "a função tem retorno: use ret ou rets com os valores")

type family RetsTupOk (rs :: [Type]) :: Constraint where
  RetsTupOk (_ ': _ ': _) = ()
  RetsTupOk _ = TypeError ('Text "rets devolve dois ou mais valores: use ret ou ret_")

-- | @return e;@
ret :: (ReturnOk (RetS s) t, EffOk e s) => Exp (CtrS s) e l t -> Code s ()
ret e = erase e >>= emitStmt . SsReturn . Just

-- | @return;@ numa função sem retorno ou num modificador.
ret_ :: Return0Ok (RetS s) => Code s ()
ret_ = emitStmt (SsReturn Nothing)

-- | @return (e1, ..., en);@ numa função com vários retornos (F13b, ADR 0032).
-- Os componentes formam um grupo, sem efeitos por construção.
rets :: forall s tup. (RetsTupOk (RetS s), ArgsOf (CtrS s) (RetS s) tup, EffOk (ArgsEff tup) s)
     => tup -> Code s ()
rets xs = liftEr (eraseArgs @(CtrS s) @(RetS s) xs) >>= emitStmt . SsReturnTup

-- | @require(c, "m")@, com a mensagem literal.
require :: EffOk e s => Exp (CtrS s) e l Bool -> String -> Code s ()
require c m = erase c >>= \sc -> emitStmt (SsRequire sc (Just (SxStr (encodeUtf8 m))))

-- | @require(c, m)@, com uma mensagem @string@ qualquer (ADR 0031): a
-- condição e a mensagem formam um grupo, sem efeitos por construção.
requireS :: (EffOk e s, EffOk e' s) => Exp (CtrS s) e l Bool -> Exp (CtrS s) e' l' Str -> Code s ()
requireS c m = do
  sc <- erase c
  sm <- erase m
  emitStmt (SsRequire sc (Just sm))

require_ :: EffOk e s => Exp (CtrS s) e l Bool -> Code s ()
require_ c = erase c >>= \sc -> emitStmt (SsRequire sc Nothing)

revert :: String -> Code s ()
revert m = emitStmt (SsRevert (Just (SxStr (encodeUtf8 m))))

-- | @revert(m)@, com uma mensagem @string@ qualquer.
revertS :: EffOk e s => Exp (CtrS s) e l Str -> Code s ()
revertS m = erase m >>= emitStmt . SsRevert . Just

revert_ :: Code s ()
revert_ = emitStmt (SsRevert Nothing)

assert :: EffOk e s => Exp (CtrS s) e l Bool -> Code s ()
assert c = erase c >>= emitStmt . SsAssert

-- * Eventos e erros

-- | Um evento do contrato @ctr@; os parâmetros podem ser 'Indexed'. A ação
-- registra a declaração de um evento de nível de arquivo quando ele é usado
-- (F13c); a de um evento do contrato não faz nada.
data Event (ctr :: Type) (ps :: [Type]) = Event String (Er ())

-- | Um erro customizado do contrato @ctr@ (ou de nível de arquivo).
data ErrorH (ctr :: Type) (ps :: [Type]) = ErrorH String (Er ())

-- | @emit E(args);@: os argumentos de tipo referência são objetos em memória
-- (use @copy@ para um objeto em storage).
emit :: forall s ps tup. (WriteOk s, ArgsOf (CtrS s) (MemOfs (UnIdxs ps)) tup, EffOk (ArgsEff tup) s)
     => Event (CtrS s) ps -> tup -> Code s ()
emit (Event n reg) args = do
  liftEr reg
  as <- liftEr (eraseArgs @(CtrS s) @(MemOfs (UnIdxs ps)) args)
  emitStmt (SsEmit n as)

-- | @revert E(args);@
revertWith :: forall s ps tup. (ArgsOf (CtrS s) (MemOfs ps) tup, EffOk (ArgsEff tup) s)
           => ErrorH (CtrS s) ps -> tup -> Code s ()
revertWith (ErrorH n reg) args = do
  liftEr reg
  as <- liftEr (eraseArgs @(CtrS s) @(MemOfs ps) args)
  emitStmt (SsRevertErr n as)

-- | @require(c, E(args));@
requireWith :: forall s ps tup e l. (ArgsOf (CtrS s) (MemOfs ps) tup, EffOk (ArgsEff tup) s, EffOk e s)
            => Exp (CtrS s) e l Bool -> ErrorH (CtrS s) ps -> tup -> Code s ()
requireWith c (ErrorH n reg) args = do
  liftEr reg
  sc <- erase c
  as <- liftEr (eraseArgs @(CtrS s) @(MemOfs ps) args)
  emitStmt (SsRequireErr sc n as)

-- * Chamadas

-- | Chamada interna como comando (os retornos são descartados).
call_ :: forall s ps rs v m tup. (ArgsOf (CtrS s) ps tup, EffOk (ArgsEff tup) s, NotExternal v, CallPermOk m s)
      => Fn (CtrS s) ps rs v m -> tup -> Code s ()
call_ f args = do
  as <- liftEr (eraseArgs @(CtrS s) @ps args)
  emitStmt (SsCall (fnName f) as)

-- | Chamada interna com o resultado numa local nova.
callAs :: forall s ps r v m tup. (ArgsOf (CtrS s) ps tup, EffOk (ArgsEff tup) s, NotExternal v,
                                  CallPermOk m s, SolType r)
       => String -> Fn (CtrS s) ps '[r] v m -> tup -> Code s (Exp (CtrS s) PureE 'LLocal r)
callAs hint f args = do
  as <- liftEr (eraseArgs @(CtrS s) @ps args)
  x <- freshName hint
  st <- ty @r
  emitStmt (SsDecl st x (Just (SxCall (fnName f) as)))
  pure (EVar x)

type ExtCallOk s ps rs v m d tup e0 =
  ( ArgsOf (CtrS s) ps tup, EffOk (ArgsEff tup) s, EffOk e0 s, PublicVis v, CallPermOk m s
  , ExtTypesOk (CtrS s) d ps rs )

extParts :: forall s ps tup d e0 l0. ArgsOf (CtrS s) ps tup
         => Exp (CtrS s) e0 l0 (Contract d) -> tup -> Code s (Sexpr, [Sexpr])
extParts target args = do
  st <- liftEr (eraseE target)
  as <- liftEr (eraseArgs @(CtrS s) @ps args)
  pure (st, as)

-- | Chamada externa como comando (o retorno, se houver, é descartado).
ext_ :: forall s ps rs v m d tup e0 l0. ExtCallOk s ps rs v m d tup e0
     => Exp (CtrS s) e0 l0 (Contract d) -> Fn d ps rs v m -> tup -> Code s ()
ext_ target f args = do
  (st, as) <- extParts @s @ps target args
  emitStmt (SsExt st (fnName f) Nothing as)

-- | Chamada externa com valor: @t.f{value: v}(args);@
extV_ :: forall s ps rs v m d tup e0 l0 ev lv. (ExtCallOk s ps rs v m d tup e0, PayableMut m, EffOk ev s)
      => Exp (CtrS s) e0 l0 (Contract d) -> Fn d ps rs v m -> Exp (CtrS s) ev lv (UInt 256) -> tup
      -> Code s ()
extV_ target f value args = do
  (st, as) <- extParts @s @ps target args
  sv <- erase value
  emitStmt (SsExt st (fnName f) (Just sv) as)

-- | Chamada externa com o resultado numa local nova.
extAs :: forall s ps r v m d tup e0 l0. (ExtCallOk s ps '[r] v m d tup e0, SolType r)
      => String -> Exp (CtrS s) e0 l0 (Contract d) -> Fn d ps '[r] v m -> tup
      -> Code s (Exp (CtrS s) PureE 'LLocal r)
extAs hint target f args = do
  (st, as) <- extParts @s @ps target args
  x <- freshName hint
  t <- ty @r
  emitStmt (SsDecl t x (Just (SxExt st (fnName f) Nothing as)))
  pure (EVar x)

extVAs :: forall s ps r v m d tup e0 l0 ev lv.
          (ExtCallOk s ps '[r] v m d tup e0, PayableMut m, EffOk ev s, SolType r)
       => String -> Exp (CtrS s) e0 l0 (Contract d) -> Fn d ps '[r] v m -> Exp (CtrS s) ev lv (UInt 256)
       -> tup -> Code s (Exp (CtrS s) PureE 'LLocal r)
extVAs hint target f value args = do
  (st, as) <- extParts @s @ps target args
  sv <- erase value
  x <- freshName hint
  t <- ty @r
  emitStmt (SsDecl t x (Just (SxExt st (fnName f) (Just sv) as)))
  pure (EVar x)

-- * Tuplas (F13b, ADR 0032)

-- | As locais novas de uma desestruturação, uma por tipo de @rs@.
class SolTypes rs => VarsTup (rs :: [Type]) where
  varsTup :: [String] -> Tup (Exp ctr PureE 'LLocal) rs

instance VarsTup '[] where
  varsTup _ = ()

instance SolType a => VarsTup '[a] where
  varsTup xs = EVar (xs !! 0)

instance (SolType a, SolType b) => VarsTup '[a, b] where
  varsTup xs = (EVar (xs !! 0), EVar (xs !! 1))

instance (SolType a, SolType b, SolType c) => VarsTup '[a, b, c] where
  varsTup xs = (EVar (xs !! 0), EVar (xs !! 1), EVar (xs !! 2))

instance (SolType a, SolType b, SolType c, SolType d) => VarsTup '[a, b, c, d] where
  varsTup xs = (EVar (xs !! 0), EVar (xs !! 1), EVar (xs !! 2), EVar (xs !! 3))

declTup :: forall rs s. VarsTup rs => [String] -> Sexpr -> Code s (Tup (Exp (CtrS s) PureE 'LLocal) rs)
declTup hints call = do
  ts <- liftEr (erLocTys (Proxy @rs))
  xs <- mapM freshName (take (length ts) (hints <> repeat "r"))
  emitStmt (SsDeclTup [Just (x, t) | (x, t) <- zip xs ts] (TuCall call))
  pure (varsTup @rs @(CtrS s) xs)

-- | @(T1 x1, ..., Tn xn) = f(args);@: uma local nova para cada retorno de uma
-- função interna, com os nomes sugeridos.
callTup :: forall s ps rs v m tup. (ArgsOf (CtrS s) ps tup, EffOk (ArgsEff tup) s, NotExternal v,
                                    CallPermOk m s, VarsTup rs)
        => [String] -> Fn (CtrS s) ps rs v m -> tup -> Code s (Tup (Exp (CtrS s) PureE 'LLocal) rs)
callTup hints f args = do
  as <- liftEr (eraseArgs @(CtrS s) @ps args)
  declTup @rs hints (SxCall (fnName f) as)

-- | @(T1 x1, ..., Tn xn) = t.f(args);@
extTup :: forall s ps rs v m d tup e0 l0. (ExtCallOk s ps rs v m d tup e0, VarsTup rs)
       => [String] -> Exp (CtrS s) e0 l0 (Contract d) -> Fn d ps rs v m -> tup
       -> Code s (Tup (Exp (CtrS s) PureE 'LLocal) rs)
extTup hints target f args = do
  (st, as) <- extParts @s @ps target args
  declTup @rs hints (SxExt st (fnName f) Nothing as)

-- | Um componente omitido numa atribuição com desestruturação: @(x, , y)@.
data Skip = Skip

-- | O alvo de um componente de tipo @t@: uma variável que aceita @t@ ou 'Skip'.
-- Que o alvo é o nome de uma variável, e não um caminho, só a montagem confere
-- (R-TUPLE).
class Target (s :: SCtx) (t :: Type) a where
  eraseTarget :: a -> Er (Maybe String)

instance {-# OVERLAPPING #-} Target s t Skip where
  eraseTarget Skip = pure Nothing

instance {-# OVERLAPPABLE #-} (a ~ Exp (CtrS s) e k u, AssignOk k u s, Src k u ~ t) => Target s t a where
  eraseTarget x = eraseE x >>= \case
    SxName n -> pure (Just n)
    _ -> erErr "os alvos de uma atribuição com desestruturação são nomes de variáveis (R-TUPLE)"

class TargetsOf (s :: SCtx) (ts :: [Type]) tgts where
  eraseTargets :: tgts -> Er [Maybe String]

instance (Target s t1 a, Target s t2 b) => TargetsOf s '[t1, t2] (a, b) where
  eraseTargets (a, b) = sequence [eraseTarget @s @t1 a, eraseTarget @s @t2 b]

instance (Target s t1 a, Target s t2 b, Target s t3 c) => TargetsOf s '[t1, t2, t3] (a, b, c) where
  eraseTargets (a, b, c) = sequence [eraseTarget @s @t1 a, eraseTarget @s @t2 b, eraseTarget @s @t3 c]

instance (Target s t1 a, Target s t2 b, Target s t3 c, Target s t4 d)
    => TargetsOf s '[t1, t2, t3, t4] (a, b, c, d) where
  eraseTargets (a, b, c, d) =
    sequence [eraseTarget @s @t1 a, eraseTarget @s @t2 b, eraseTarget @s @t3 c, eraseTarget @s @t4 d]

-- | O lado direito de uma atribuição com desestruturação, com os tipos dos
-- componentes.
newtype TupSrc (s :: SCtx) (ts :: [Type]) = TupSrc (Er Stup)

-- | Os retornos de uma função interna.
fromCall :: forall s ps rs v m tup. (ArgsOf (CtrS s) ps tup, EffOk (ArgsEff tup) s, NotExternal v,
                                     CallPermOk m s)
         => Fn (CtrS s) ps rs v m -> tup -> TupSrc s rs
fromCall f args = TupSrc (TuCall . SxCall (fnName f) <$> eraseArgs @(CtrS s) @ps args)

-- | Os retornos de uma chamada externa.
fromExt :: forall s ps rs v m d tup e0 l0. ExtCallOk s ps rs v m d tup e0
        => Exp (CtrS s) e0 l0 (Contract d) -> Fn d ps rs v m -> tup -> TupSrc s rs
fromExt target f args = TupSrc $ do
  st <- eraseE target
  as <- eraseArgs @(CtrS s) @ps args
  pure (TuCall (SxExt st (fnName f) Nothing as))

-- | Tuplas de expressões @(e1, ..., en)@, com os tipos delas.
class ExpsTup ctr tup (ts :: [Type]) | tup -> ts where
  eraseExps :: tup -> Er [Sexpr]

instance (c1 ~ ctr, c2 ~ ctr) => ExpsTup ctr (Exp c1 e1 l1 t1, Exp c2 e2 l2 t2) '[t1, t2] where
  eraseExps (a, b) = sequence [eraseE a, eraseE b]

instance (c1 ~ ctr, c2 ~ ctr, c3 ~ ctr)
    => ExpsTup ctr (Exp c1 e1 l1 t1, Exp c2 e2 l2 t2, Exp c3 e3 l3 t3) '[t1, t2, t3] where
  eraseExps (a, b, c) = sequence [eraseE a, eraseE b, eraseE c]

instance (c1 ~ ctr, c2 ~ ctr, c3 ~ ctr, c4 ~ ctr)
    => ExpsTup ctr (Exp c1 e1 l1 t1, Exp c2 e2 l2 t2, Exp c3 e3 l3 t3, Exp c4 e4 l4 t4) '[t1, t2, t3, t4] where
  eraseExps (a, b, c, d) = sequence [eraseE a, eraseE b, eraseE c, eraseE d]

-- | Uma tupla de expressões de tipos valor sem @string@ (R-TUPLE-REF): todos
-- os componentes são avaliados antes de qualquer gravação, como em
-- @(x, y) = (y, x)@. Os componentes formam um grupo, sem efeitos por construção.
tupleOf :: forall s tup ts. (ExpsTup (CtrS s) tup ts, EffOk (ArgsEff tup) s, TupleComps ts)
        => tup -> TupSrc s ts
tupleOf xs = TupSrc (TuList <$> eraseExps @(CtrS s) xs)

-- | @(x1, , x3) = src;@: alvos distintos (R-TUPLE).
assignTup :: forall s ts tgts. TargetsOf s ts tgts => tgts -> TupSrc s ts -> Code s ()
assignTup tgts (TupSrc src) = do
  xs <- liftEr (eraseTargets @s @ts tgts)
  let ns = [x | Just x <- xs]
  if length (Set.fromList ns) /= length ns
    then liftEr (erErr "os alvos de uma atribuição com desestruturação são distintos (R-TUPLE)")
    else pure ()
  sr <- liftEr src
  emitStmt (SsAssignTup xs sr)

-- | O valor de uma chamada de baixo nível.
data CallValue (ctr :: Type) (e :: Eff) where
  NoValue :: CallValue ctr ConstE
  WithValue :: Exp ctr e l (UInt 256) -> CallValue ctr e

lowParts :: Exp ctr e0 l0 a -> CallValue ctr ev -> Code s (Sexpr, Maybe Sexpr)
lowParts target v = do
  st <- erase target
  sv <- case v of
    NoValue -> pure Nothing
    WithValue e -> Just <$> erase e
  pure (st, sv)

type LowOk s a e0 ev = (WriteOk s, AddressLike a, EffOk e0 s, EffOk ev s)

-- | @a.call{value: v}("");@ com o resultado descartado. A chamada nunca
-- reverte o chamador.
lowCall_ :: LowOk s a e0 ev => Exp (CtrS s) e0 l0 a -> CallValue (CtrS s) ev -> Code s ()
lowCall_ target v = do
  (st, sv) <- lowParts target v
  emitStmt (SsLow LtNone st sv)

-- | @(bool ok, ) = a.call{value: v}("");@
lowCallAs :: LowOk s a e0 ev => String -> Exp (CtrS s) e0 l0 a -> CallValue (CtrS s) ev
          -> Code s (Exp (CtrS s) PureE 'LLocal Bool)
lowCallAs hint target v = do
  (st, sv) <- lowParts target v
  x <- freshName hint
  emitStmt (SsLow (LtDecl x) st sv)
  pure (EVar x)

-- | @(ok, ) = a.call{value: v}("");@ com uma local @bool@ existente.
lowCallInto :: LowOk s a e0 ev => Exp (CtrS s) PureE 'LLocal Bool -> Exp (CtrS s) e0 l0 a
            -> CallValue (CtrS s) ev -> Code s ()
lowCallInto okVar target v = do
  x <- case okVar of
    EVar x -> pure x
    _ -> liftEr (erErr "lowCallInto: o destino não é uma local")
  (st, sv) <- lowParts target v
  emitStmt (SsLow (LtSet x) st sv)

-- | @(s, ) = a.call{value: v}("");@ com uma variável de estado @bool@ (F13d,
-- ADR 0034): o resultado é gravado depois da chamada. Um caminho (elemento
-- de mapeamento, campo) não é um alvo: erro residual da montagem.
lowCallIntoState :: LowOk s a e0 ev => Exp (CtrS s) ViewE 'LStore Bool -> Exp (CtrS s) e0 l0 a
                 -> CallValue (CtrS s) ev -> Code s ()
lowCallIntoState okVar target v = do
  x <- case okVar of
    EState x -> pure x
    _ -> liftEr (erErr "lowCallIntoState: o destino não é uma variável de estado")
  (st, sv) <- lowParts target v
  emitStmt (SsLow (LtSet x) st sv)

-- | As cláusulas de um @try@: ao menos uma (não há 'Monoid'), cada uma no
-- máximo uma vez.
data Catches s = Catches
  [Either (Code s ()) (Exp (CtrS s) PureE 'LLocal Str -> Code s ())]
  [Either (Code s ()) (Exp (CtrS s) PureE 'LLocal (UInt 256) -> Code s ())]
  [Code s ()]

instance Semigroup (Catches s) where
  Catches a b c <> Catches a' b' c' = Catches (a <> a') (b <> b') (c <> c')

-- | @catch Error(string memory) { ... }@, sem ligar a mensagem.
catchError :: Code s () -> Catches s
catchError b = Catches [Left b] [] []

-- | @catch Error(string memory reason) { ... }@ (ADR 0031).
catchErrorAs :: (Exp (CtrS s) PureE 'LLocal Str -> Code s ()) -> Catches s
catchErrorAs f = Catches [Right f] [] []

-- | @catch Panic(uint256 code) { ... }@
catchPanic :: (Exp (CtrS s) PureE 'LLocal (UInt 256) -> Code s ()) -> Catches s
catchPanic f = Catches [] [Right f] []

-- | @catch Panic(uint256) { ... }@
catchPanic_ :: Code s () -> Catches s
catchPanic_ b = Catches [] [Left b] []

-- | @catch { ... }@
catchAll :: Code s () -> Catches s
catchAll b = Catches [] [] [b]

-- | Os nomes de @returns@ de um @try@: todos os retornos, com os tipos deles.
class SolTypes rs => TryBind (rs :: [Type]) where
  tryBind :: Code s ([(Maybe String, Sty)], Tup (Exp (CtrS s) PureE 'LLocal) rs)

instance TryBind '[] where
  tryBind = pure ([], ())

instance SolType r => TryBind '[r] where
  tryBind = do
    x <- freshName "result"
    t <- ty @r
    pure ([(Just x, t)], EVar x)

type TryOk s ps rs v m d tup e0 = (ExtCallOk s ps rs v m d tup e0, TryBind rs)

tryWith :: forall s ps rs v m d tup e0 l0. TryOk s ps rs v m d tup e0
        => Exp (CtrS s) e0 l0 (Contract d) -> Fn d ps rs v m -> Maybe Sexpr -> tup
        -> (Tup (Exp (CtrS s) PureE 'LLocal) rs -> Code s ()) -> Catches s -> Code s ()
tryWith target f sv args success (Catches errs panics alls) = do
  (st, as) <- extParts @s @ps target args
  (rets, vars) <- tryBind @rs
  sb <- nested (success vars)
  ce <- one "Error" errs >>= traverse (\case
    Left b -> (Nothing,) <$> nested b
    Right k -> do
      x <- freshName "reason"
      b <- nested (k (EVar x))
      pure (Just x, b))
  cp <- one "Panic" panics >>= traverse (\case
    Left b -> (Nothing,) <$> nested b
    Right k -> do
      x <- freshName "code"
      b <- nested (k (EVar x))
      pure (Just x, b))
  ca <- one "geral" alls >>= traverse nested
  emitStmt (SsTry st (fnName f) sv as rets sb ce cp ca)
  where
    one :: String -> [x] -> Code s (Maybe x)
    one _ [] = pure Nothing
    one _ [x] = pure (Just x)
    one k _ = liftEr (erErr ("try com mais de uma cláusula catch " <> k))

-- | @try t.f(args) returns (r) { sucesso } catch ...@: o sucesso recebe o
-- retorno (ou @()@); só a falha do chamado é capturada.
try_ :: forall s ps rs v m d tup e0 l0. TryOk s ps rs v m d tup e0
     => Exp (CtrS s) e0 l0 (Contract d) -> Fn d ps rs v m -> tup
     -> (Tup (Exp (CtrS s) PureE 'LLocal) rs -> Code s ()) -> Catches s -> Code s ()
try_ target f = tryWith target f Nothing

tryV_ :: forall s ps rs v m d tup e0 l0 ev lv. (TryOk s ps rs v m d tup e0, PayableMut m, EffOk ev s)
      => Exp (CtrS s) e0 l0 (Contract d) -> Fn d ps rs v m -> Exp (CtrS s) ev lv (UInt 256) -> tup
      -> (Tup (Exp (CtrS s) PureE 'LLocal) rs -> Code s ()) -> Catches s -> Code s ()
tryV_ target f value args success cs = do
  sv <- erase value
  tryWith target f (Just sv) args success cs

-- * Modificadores e corpos

-- | Um modificador do contrato @ctr@ com parâmetros @ps@, que exige a
-- permissão @p@ e usa @msg.value@ se @v@.
newtype Modifier (ctr :: Type) (ps :: [Type]) (p :: Perm) (v :: Bool) = Modifier String

-- | O corpo de um modificador, com exatamente um @_@, no nível de cima
-- (fora de laços e de @unchecked@, R-PLACEHOLDER).
newtype ModBody (s :: SCtx) = ModBody (Code s ())

-- | @antes; _; depois@: as locais ligadas antes do @_@ valem depois dele.
around :: Code s a -> (a -> Code s ()) -> ModBody s
around b a = ModBody (b >>= \x -> emitStmt SsPlaceholder >> a x)

-- | @antes; _;@
before :: Code s () -> ModBody s
before b = around b pure

-- | @_; depois@
after :: Code s () -> ModBody s
after a = around (pure ()) (const a)

-- | A aplicação de um modificador a uma função: o nome e os argumentos,
-- tipados no contexto da função.
data ModUse (s :: SCtx) = ModUse String (Er [Sexpr])

use :: forall s ps p v tup. (ModOk p v s, ArgsOf (CtrS s) ps tup, EffOk (ArgsEff tup) s)
    => Modifier (CtrS s) ps p v -> tup -> ModUse s
use (Modifier n) args = ModUse n (eraseArgs @(CtrS s) @ps args)

-- | O corpo de uma função ou do construtor: os modificadores e os comandos.
data Body (s :: SCtx) = Body [ModUse s] (Code s ())

-- | Corpos: comandos (@Code s ()@, inclusive um @pure ()@ sozinho) ou
-- comandos com modificadores ('withMods').
class ToBody b (s :: SCtx) where
  toBody :: b -> Body s

instance (m ~ Code s) => ToBody (m ()) s where
  toBody = Body []

instance (s' ~ s) => ToBody (Body s') s where
  toBody = id

withMods :: [ModUse s] -> Code s () -> Body s
withMods = Body
