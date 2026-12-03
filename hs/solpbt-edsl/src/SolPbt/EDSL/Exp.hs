{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Expressões da EDSL (F5, ADR 0020): a AST tipada, os operadores e a
-- tradução para a forma concreta (@coq/Surface.v@).
--
-- Uma expressão @Exp ctr e l t@ pertence ao contrato @ctr@, tem o efeito @e@
-- ('Eff': a permissão que exige e se usa @msg.value@), denota @l@ ('Lv': um
-- valor ou um lugar) e tem o tipo Solidity @t@. Nenhuma expressão altera o
-- estado: chamadas que alteram o estado, ou que recebem memória, são comandos
-- ("SolPbt.EDSL.Code"), o que garante R-EFFECTS por construção.
module SolPbt.EDSL.Exp
  ( -- * Expressões
    Exp (..)
  , UnOp (..)
  , BinOp (..)
  , ArithOp (..)
  , ShiftOp (..)
  , BitOp (..)
  , CmpOp (..)
  , Env (..)
  , Indexable (..)
  , IdxBound (..)
  , StructT
  , ArrayT
    -- * Funções
  , Fn (..)
  , ExtTypesOk
    -- * Argumentos
  , ArgsOf (..)
  , ArgsEff
    -- * Literais e variáveis
  , lit
  , u8
  , u16
  , u32
  , u64
  , u128
  , u256
  , i8
  , i16
  , i32
  , i64
  , i128
  , i256
  , true
  , false
  , enumLit
  , constRef
    -- * Ambiente
  , sender
  , msgValue
  , timestamp
  , blockNumber
  , prevrandao
  , this
  , self
    -- * Operadores
  , (+)
  , (-)
  , (*)
  , (/)
  , (%)
  , (**)
  , neg
  , (.&.)
  , (.|.)
  , (.^.)
  , bnot
  , shl
  , shr
  , (==)
  , (/=)
  , (<)
  , (<=)
  , (>)
  , (>=)
  , (&&)
  , (||)
  , not
  , cond
  , conv
  , toPayable
  , typeMin
  , typeMax
  , (!)
  , field
  , len
  , bytesLen
  , copy
  , new
  , struct
  , balance
  , keccak256
  , keccak256Packed
  , KeccakArgs
  , KeccakArg
  , call
  , ext
    -- * Tradução
  , Er
  , runEr
  , runErFrom
  , erWith
  , erErr
  , erTy
  , erTys
  , erLocTy
  , erLocTys
  , erInfo
  , eraseE
  , eraseP
  , staticLit
  ) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)
import qualified Prelude as P

import Data.Kind (Type)
import Data.Proxy (Proxy (..))
import Data.String (IsString (..))
import Data.Type.Bool (type (&&), type (||))
import Data.Type.Equality (type (==))
import GHC.Records (HasField (..))
import GHC.TypeLits
import SolPbt.Core.Interp (Binop (..), Env_var (..), Sexpr (..), Sty (..), Unop (..))
import SolPbt.EDSL.Types

-- * Expressões

data ArithOp = OAdd | OSub | OMul | ODiv | OMod
data ShiftOp = OShl | OShr
data BitOp = OAnd | OOr | OXor
data CmpOp = OEq | ONe | OLt | OLe | OGt | OGe

-- | Operadores unários com os tipos ([unop_ty]).
data UnOp a where
  Not :: UnOp Bool
  Neg :: SignedType a => UnOp a
  BitNot :: IntOrBytes a => UnOp a

-- | Operadores binários com os tipos dos operandos e do resultado ([binop_ty]).
data BinOp a b r where
  Arith :: IntType a => ArithOp -> BinOp a a a
  Pow :: (IntType a, UIntType b) => BinOp a b a
  Shift :: (IntOrBytes a, UIntType b) => ShiftOp -> BinOp a b a
  Bit :: IntOrBytes a => BitOp -> BinOp a a a
  Eqv :: WordType a => CmpOp -> BinOp a a Bool
  Ord :: OrderedType a => CmpOp -> BinOp a a Bool

-- | Variáveis do ambiente, com o efeito e o tipo.
data Env e t where
  ESender :: Env ViewE Address
  EValue :: Env ValueE (UInt 256)
  ETimestamp :: Env ViewE (UInt 256)
  ENumber :: Env ViewE (UInt 256)
  EPrevrandao :: Env ViewE (UInt 256)
  ESelf :: Env ViewE Address

-- | Uma função do contrato @ctr@ com parâmetros @ps@, retornos @rs@,
-- visibilidade @v@ e mutabilidade @m@: o nome. Os tipos ficam no índice.
newtype Fn (ctr :: Type) (ps :: [Type]) (rs :: [Type]) (v :: VisK) (m :: MutK) = Fn {fnName :: String}

-- | O alvo de um índice: mapeamentos, arrays em storage e em memória, e
-- @bytesN@.
data IdxBound = NoBound | ArrBound Integer | ByteBound Integer

class Indexable t where
  type Key t :: Type
  type Elem t :: Type
  type IdxL (l :: Lv) t :: Lv
  type IdxEff t :: Eff
  idxBound :: Proxy t -> IdxBound

instance Indexable (Mapping k v) where
  type Key (Mapping k v) = k
  type Elem (Mapping k v) = v
  type IdxL l (Mapping k v) = MapL l
  type IdxEff (Mapping k v) = ViewE
  idxBound _ = NoBound

instance KnownNat n => Indexable (Array t n) where
  type Key (Array t n) = UInt 256
  type Elem (Array t n) = t
  type IdxL l (Array t n) = PathL l (Array t n)
  type IdxEff (Array t n) = ViewE
  idxBound _ = ArrBound (natVal (Proxy @n))

instance Indexable (DArray t) where
  type Key (DArray t) = UInt 256
  type Elem (DArray t) = t
  type IdxL l (DArray t) = PathL l (DArray t)
  type IdxEff (DArray t) = ViewE
  idxBound _ = NoBound

instance KnownNat n => Indexable (Mem (Array t n)) where
  type Key (Mem (Array t n)) = UInt 256
  type Elem (Mem (Array t n)) = MemOf t
  type IdxL l (Mem (Array t n)) = PathL l (Mem (Array t n))
  type IdxEff (Mem (Array t n)) = PureE
  idxBound _ = ArrBound (natVal (Proxy @n))

instance Indexable (Mem (DArray t)) where
  type Key (Mem (DArray t)) = UInt 256
  type Elem (Mem (DArray t)) = MemOf t
  type IdxL l (Mem (DArray t)) = PathL l (Mem (DArray t))
  type IdxEff (Mem (DArray t)) = PureE
  idxBound _ = NoBound

instance KnownNat n => Indexable (BytesN n) where
  type Key (BytesN n) = UInt 256
  type Elem (BytesN n) = BytesN 1
  type IdxL l (BytesN n) = 'R
  type IdxEff (BytesN n) = ConstE
  idxBound _ = ByteBound (natVal (Proxy @n))

-- | Structs em storage e em memória.
class StructT t
instance StructT (Struct s)
instance StructT (Mem (Struct s))

-- | Arrays em storage e em memória.
class ArrayT t
instance ArrayT (Array t n)
instance ArrayT (DArray t)
instance ArrayT (Mem (Array t n))
instance ArrayT (Mem (DArray t))

-- | A AST tipada. Os construtores não são exportados pelo módulo
-- "SolPbt.EDSL": os combinadores abaixo impõem as regras de tipagem.
data Exp (ctr :: Type) (e :: Eff) (l :: Lv) (t :: Type) where
  ELit :: ValueType t => t -> Exp ctr e 'R t
  -- | Um literal inválido (fora da faixa, por exemplo), relatado na montagem.
  EBad :: String -> Exp ctr e 'R t
  -- | Uma constante: o nome e, se o inicializador é um literal, o valor.
  EConst :: ValueType t => String -> Maybe Integer -> Exp ctr ConstE 'R t
  EVar :: SolType t => String -> Exp ctr PureE 'LLocal t
  EState :: SolType t => String -> Exp ctr ViewE 'LStore t
  EImm :: ValueType t => String -> Exp ctr ViewE 'LImm t
  EEnv :: Env e t -> Exp ctr e 'R t
  EThis :: Exp ctr ViewE 'R (Contract ctr)
  EUn :: ValueType a => UnOp a -> Exp ctr e l a -> Exp ctr e 'R a
  EBin :: (ValueType a, ValueType b) => BinOp a b r -> Exp ctr e1 l1 a -> Exp ctr e2 l2 b
       -> Exp ctr (Join e1 e2) 'R r
  EAnd :: Exp ctr e1 l1 Bool -> Exp ctr e2 l2 Bool -> Exp ctr (Join e1 e2) 'R Bool
  EOr :: Exp ctr e1 l1 Bool -> Exp ctr e2 l2 Bool -> Exp ctr (Join e1 e2) 'R Bool
  ECond :: (ValueType t, WordType t) => Exp ctr e0 l0 Bool -> Exp ctr e1 l1 t -> Exp ctr e2 l2 t
        -> Exp ctr (Join e0 (Join e1 e2)) 'R t
  EConv :: (ValueType a, ValueType b, ConvOk a b) => Exp ctr e l a -> Exp ctr e 'R b
  EPayable :: Exp ctr e l Address -> Exp ctr (Join e PureE) 'R AddressPayable
  EMin :: (ValueType t, MinMaxType t) => Exp ctr ConstE 'R t
  EMax :: (ValueType t, MinMaxType t) => Exp ctr ConstE 'R t
  EIdx :: (Indexable t, ValueType (Key t)) => Exp ctr e1 l1 t -> Exp ctr e2 l2 (Key t)
       -> Exp ctr (Join (Join e1 e2) (IdxEff t)) (IdxL l1 t) (Elem t)
  EField :: (KnownSymbol f, StructT t) => Proxy f -> Exp ctr e l t
         -> Exp ctr (Join e (LocEff t)) (PathL l t) (FieldOf t f)
  ELength :: ArrayT t => Exp ctr e l t -> Exp ctr (Join e (LocEff t)) 'R (UInt 256)
  EBytesLength :: Exp ctr e l (BytesN m) -> Exp ctr e 'R (UInt 8)
  -- | A cópia de storage para memória (implícita na forma concreta).
  ECopy :: MemOk t => Exp ctr e l t -> Exp ctr (Join e ViewE) 'R (Mem t)
  EStruct :: (SolStruct s, MemOk (Struct s), ArgsOf ctr (MemOfs (FieldTypes (Fields s))) tup)
          => Proxy s -> tup -> Exp ctr (Join PureE (ArgsEff tup)) 'R (Mem (Struct s))
  ENew :: (SolType t, MemOk (DArray t)) => Proxy t -> Exp ctr e l (UInt 256)
       -> Exp ctr (Join e PureE) 'R (Mem (DArray t))
  EBalance :: Exp ctr e l a -> Exp ctr (Join e ViewE) 'R (UInt 256)
  ECall :: ArgsOf ctr ps tup => Fn ctr ps '[r] v m -> tup
        -> Exp ctr (Join (ArgsEff tup) (FnEff m)) 'R r
  EExt :: ArgsOf ctr ps tup => Exp ctr e0 l0 (Contract d) -> Fn d ps '[r] v m -> tup
       -> Exp ctr (Join (Join e0 (ArgsEff tup)) (FnEff m)) 'R r
  -- | @keccak256(abi.encode(...))@ ou, com 'True', @keccak256(abi.encodePacked(...))@
  -- (ADR 0026).
  EKeccak :: KeccakArgs ctr tup => Bool -> tup -> Exp ctr (ArgsEff tup) 'R (BytesN 32)

-- | Literais numéricos (@fromInteger@) para inteiros, @bytesN@ e endereços. Um
-- literal fora da faixa vira 'EBad' e é relatado na montagem. Os operadores
-- aritméticos da EDSL são os deste módulo, não os de 'Num'.
instance (e ~ LitEff t, l ~ 'R, ValueType t) => Num (Exp ctr e l t) where
  fromInteger z = either EBad ELit (fromNum z)
  negate (ELit x) = case litInt x of
    Just z -> either EBad ELit (fromNum (P.negate z))
    Nothing -> EBad "menos unário num literal que não é numérico"
  negate _ = EBad "use neg para o menos unário de uma expressão"
  _ + _ = EBad "use o + da EDSL (esconda o do Prelude)"
  _ - _ = EBad "use o - da EDSL (esconda o do Prelude)"
  _ * _ = EBad "use o * da EDSL (esconda o do Prelude)"
  abs _ = EBad "abs não existe em Solidity"
  signum _ = EBad "signum não existe em Solidity"

-- | Literais de string (com @OverloadedStrings@): @"texto" :: Exp ctr e l Str@.
instance (e ~ ConstE, l ~ 'R) => IsString (Exp ctr e l Str) where
  fromString = ELit . Str

-- * Argumentos

-- | Tuplas de argumentos para os parâmetros @ts@: @()@, uma expressão, ou uma
-- tupla de expressões, cada uma com o seu efeito e lugar. Os argumentos
-- passam para os tipos dos parâmetros ([coerce_pass]).
class ArgsOf ctr (ts :: [Type]) tup where
  eraseArgs :: tup -> Er [Sexpr]

type family ArgsEff (tup :: Type) :: Eff where
  ArgsEff () = ConstE
  ArgsEff (Exp _ e _ _) = e
  ArgsEff (a, b) = Join (ArgsEff a) (ArgsEff b)
  ArgsEff (a, b, c) = Join (ArgsEff a) (ArgsEff (b, c))
  ArgsEff (a, b, c, d) = Join (ArgsEff a) (ArgsEff (b, c, d))
  ArgsEff (a, b, c, d, f) = Join (ArgsEff a) (ArgsEff (b, c, d, f))
  ArgsEff (a, b, c, d, f, g) = Join (ArgsEff a) (ArgsEff (b, c, d, f, g))

instance ArgsOf ctr '[] () where
  eraseArgs () = pure []

instance (a ~ Exp ctr e l t) => ArgsOf ctr '[t] a where
  eraseArgs x = (: []) <$> eraseP x

instance (a ~ Exp ctr e1 l1 t1, b ~ Exp ctr e2 l2 t2) => ArgsOf ctr '[t1, t2] (a, b) where
  eraseArgs (x1, x2) = sequence [eraseP x1, eraseP x2]

instance (a ~ Exp ctr e1 l1 t1, b ~ Exp ctr e2 l2 t2, c ~ Exp ctr e3 l3 t3)
    => ArgsOf ctr '[t1, t2, t3] (a, b, c) where
  eraseArgs (x1, x2, x3) = sequence [eraseP x1, eraseP x2, eraseP x3]

instance (a ~ Exp ctr e1 l1 t1, b ~ Exp ctr e2 l2 t2, c ~ Exp ctr e3 l3 t3, d ~ Exp ctr e4 l4 t4)
    => ArgsOf ctr '[t1, t2, t3, t4] (a, b, c, d) where
  eraseArgs (x1, x2, x3, x4) = sequence [eraseP x1, eraseP x2, eraseP x3, eraseP x4]

instance ( a ~ Exp ctr e1 l1 t1, b ~ Exp ctr e2 l2 t2, c ~ Exp ctr e3 l3 t3, d ~ Exp ctr e4 l4 t4
         , f ~ Exp ctr e5 l5 t5 )
    => ArgsOf ctr '[t1, t2, t3, t4, t5] (a, b, c, d, f) where
  eraseArgs (x1, x2, x3, x4, x5) = sequence [eraseP x1, eraseP x2, eraseP x3, eraseP x4, eraseP x5]

instance ( a ~ Exp ctr e1 l1 t1, b ~ Exp ctr e2 l2 t2, c ~ Exp ctr e3 l3 t3, d ~ Exp ctr e4 l4 t4
         , f ~ Exp ctr e5 l5 t5, g ~ Exp ctr e6 l6 t6 )
    => ArgsOf ctr '[t1, t2, t3, t4, t5, t6] (a, b, c, d, f, g) where
  eraseArgs (x1, x2, x3, x4, x5, x6) =
    sequence [eraseP x1, eraseP x2, eraseP x3, eraseP x4, eraseP x5, eraseP x6]

-- | Argumentos de @keccak256(abi.encode*(...))@: @()@, uma expressão ou uma
-- tupla de até seis expressões de tipos valor (T-Keccak). Cada argumento sai
-- como num contexto sem tipo esperado ('eraseE'): um literal leva o tipo
-- explícito, então nunca recebe o tipo móvel em @abi.encode@ nem é rejeitado
-- em @abi.encodePacked@ ([karg]).
class KeccakArgs ctr tup where
  eraseKeccak :: tup -> Er [Sexpr]

class KeccakArg ctr a where
  eraseKeccak1 :: a -> Er Sexpr

instance (a ~ Exp ctr e l t, ValueType t, WordType t) => KeccakArg ctr a where
  eraseKeccak1 = eraseE

instance KeccakArgs ctr () where
  eraseKeccak () = pure []

instance (c ~ ctr, ValueType t, WordType t) => KeccakArgs ctr (Exp c e l t) where
  eraseKeccak x = (: []) <$> eraseE x

instance (KeccakArg ctr a, KeccakArg ctr b) => KeccakArgs ctr (a, b) where
  eraseKeccak (x1, x2) = sequence [eraseKeccak1 @ctr x1, eraseKeccak1 @ctr x2]

instance (KeccakArg ctr a, KeccakArg ctr b, KeccakArg ctr c) => KeccakArgs ctr (a, b, c) where
  eraseKeccak (x1, x2, x3) =
    sequence [eraseKeccak1 @ctr x1, eraseKeccak1 @ctr x2, eraseKeccak1 @ctr x3]

instance (KeccakArg ctr a, KeccakArg ctr b, KeccakArg ctr c, KeccakArg ctr d)
    => KeccakArgs ctr (a, b, c, d) where
  eraseKeccak (x1, x2, x3, x4) =
    sequence [eraseKeccak1 @ctr x1, eraseKeccak1 @ctr x2, eraseKeccak1 @ctr x3, eraseKeccak1 @ctr x4]

instance (KeccakArg ctr a, KeccakArg ctr b, KeccakArg ctr c, KeccakArg ctr d, KeccakArg ctr f)
    => KeccakArgs ctr (a, b, c, d, f) where
  eraseKeccak (x1, x2, x3, x4, x5) =
    sequence [ eraseKeccak1 @ctr x1, eraseKeccak1 @ctr x2, eraseKeccak1 @ctr x3
             , eraseKeccak1 @ctr x4, eraseKeccak1 @ctr x5 ]

instance ( KeccakArg ctr a, KeccakArg ctr b, KeccakArg ctr c, KeccakArg ctr d, KeccakArg ctr f
         , KeccakArg ctr g )
    => KeccakArgs ctr (a, b, c, d, f, g) where
  eraseKeccak (x1, x2, x3, x4, x5, x6) =
    sequence [ eraseKeccak1 @ctr x1, eraseKeccak1 @ctr x2, eraseKeccak1 @ctr x3
             , eraseKeccak1 @ctr x4, eraseKeccak1 @ctr x5, eraseKeccak1 @ctr x6 ]

-- | Uma chamada externa ao contrato @d@ a partir de @ctr@: para outro
-- contrato, as structs e os enums dos tipos são de nível de arquivo (F13c):
-- os declarados em cada contrato são tipos diferentes em cada um.
type ExtTypesOk (ctr :: Type) (d :: Type) (ps :: [Type]) (rs :: [Type]) =
  Require ((ctr == d) || (AllShared ps && AllShared rs))
    ('Text "uma chamada a outro contrato só passa structs e enums de nível de arquivo (StructScope/EnumScope = FileScope)")

-- * Literais e variáveis

-- | Um literal de um tipo valor.
lit :: ValueType t => t -> Exp ctr (LitEff t) 'R t
lit = ELit

-- | Literais com o tipo escrito, para onde a inferência não chega
-- (@local "i" (u256 0)@, @2 ** u8 40@).
u8 :: Integer -> Exp ctr ConstE 'R (UInt 8)
u8 = fromInteger
u16 :: Integer -> Exp ctr ConstE 'R (UInt 16)
u16 = fromInteger
u32 :: Integer -> Exp ctr ConstE 'R (UInt 32)
u32 = fromInteger
u64 :: Integer -> Exp ctr ConstE 'R (UInt 64)
u64 = fromInteger
u128 :: Integer -> Exp ctr ConstE 'R (UInt 128)
u128 = fromInteger
u256 :: Integer -> Exp ctr ConstE 'R (UInt 256)
u256 = fromInteger
i8 :: Integer -> Exp ctr ConstE 'R (SInt 8)
i8 = fromInteger
i16 :: Integer -> Exp ctr ConstE 'R (SInt 16)
i16 = fromInteger
i32 :: Integer -> Exp ctr ConstE 'R (SInt 32)
i32 = fromInteger
i64 :: Integer -> Exp ctr ConstE 'R (SInt 64)
i64 = fromInteger
i128 :: Integer -> Exp ctr ConstE 'R (SInt 128)
i128 = fromInteger
i256 :: Integer -> Exp ctr ConstE 'R (SInt 256)
i256 = fromInteger

true, false :: Exp ctr ConstE 'R Bool
true = ELit True
false = ELit False

-- | Um membro de enum.
enumLit :: SolEnum en => en -> Exp ctr ConstE 'R (EnumOf en)
enumLit = ELit . EnumOf

-- | A referência a uma constante (criada por @constant@).
constRef :: ValueType t => String -> Maybe Integer -> Exp ctr ConstE 'R t
constRef = EConst

-- * Ambiente

sender :: Exp ctr ViewE 'R Address
sender = EEnv ESender

msgValue :: Exp ctr ValueE 'R (UInt 256)
msgValue = EEnv EValue

timestamp, blockNumber, prevrandao :: Exp ctr ViewE 'R (UInt 256)
timestamp = EEnv ETimestamp
blockNumber = EEnv ENumber
prevrandao = EEnv EPrevrandao

-- | @this@, com o tipo do contrato.
this :: Exp ctr ViewE 'R (Contract ctr)
this = EThis

-- | @address(this)@.
self :: Exp ctr ViewE 'R Address
self = EEnv ESelf

-- * Operadores

infixl 6 +, -
infixl 7 *, /, %
infixr 8 **
infix 4 ==, /=, <, <=, >, >=
infixr 3 &&
infixr 2 ||
infixl 7 .&.
infixl 5 .|.
infixl 6 .^.
infixl 9 !

arith :: (IntType t, ValueType t) => ArithOp -> Exp ctr e1 l1 t -> Exp ctr e2 l2 t
      -> Exp ctr (Join e1 e2) 'R t
arith op = EBin (Arith op)

(+), (-), (*), (/), (%) :: (IntType t, ValueType t) => Exp ctr e1 l1 t -> Exp ctr e2 l2 t
                        -> Exp ctr (Join e1 e2) 'R t
(+) = arith OAdd
(-) = arith OSub
(*) = arith OMul
(/) = arith ODiv
(%) = arith OMod

-- | Exponenciação: o expoente é um inteiro sem sinal.
(**) :: (IntType t, UIntType u, ValueType t, ValueType u) => Exp ctr e1 l1 t -> Exp ctr e2 l2 u
     -> Exp ctr (Join e1 e2) 'R t
(**) = EBin Pow

neg :: (SignedType t, ValueType t) => Exp ctr e l t -> Exp ctr e 'R t
neg = EUn Neg

(.&.), (.|.), (.^.) :: (IntOrBytes t, ValueType t) => Exp ctr e1 l1 t -> Exp ctr e2 l2 t
                    -> Exp ctr (Join e1 e2) 'R t
(.&.) = EBin (Bit OAnd)
(.|.) = EBin (Bit OOr)
(.^.) = EBin (Bit OXor)

bnot :: (IntOrBytes t, ValueType t) => Exp ctr e l t -> Exp ctr e 'R t
bnot = EUn BitNot

shl, shr :: (IntOrBytes t, UIntType u, ValueType t, ValueType u) => Exp ctr e1 l1 t
         -> Exp ctr e2 l2 u -> Exp ctr (Join e1 e2) 'R t
shl = EBin (Shift OShl)
shr = EBin (Shift OShr)

(==), (/=) :: (ValueType t, WordType t) => Exp ctr e1 l1 t -> Exp ctr e2 l2 t -> Exp ctr (Join e1 e2) 'R Bool
(==) = EBin (Eqv OEq)
(/=) = EBin (Eqv ONe)

(<), (<=), (>), (>=) :: (OrderedType t, ValueType t) => Exp ctr e1 l1 t -> Exp ctr e2 l2 t
                     -> Exp ctr (Join e1 e2) 'R Bool
(<) = EBin (Ord OLt)
(<=) = EBin (Ord OLe)
(>) = EBin (Ord OGt)
(>=) = EBin (Ord OGe)

(&&), (||) :: Exp ctr e1 l1 Bool -> Exp ctr e2 l2 Bool -> Exp ctr (Join e1 e2) 'R Bool
(&&) = EAnd
(||) = EOr

not :: Exp ctr e l Bool -> Exp ctr e 'R Bool
not = EUn Not

-- | @c ? a : b@ (só tipos valor, sem 'Str': R-TERNARY-REF).
cond :: (ValueType t, WordType t) => Exp ctr e0 l0 Bool -> Exp ctr e1 l1 t -> Exp ctr e2 l2 t
     -> Exp ctr (Join e0 (Join e1 e2)) 'R t
cond = ECond

-- | Conversão explícita @T(e)@: use com uma aplicação de tipo, @conv \@UInt8 x@.
conv :: forall b a ctr e l. (ValueType a, ValueType b, ConvOk a b) => Exp ctr e l a -> Exp ctr e 'R b
conv = EConv

-- | @payable(e)@.
toPayable :: Exp ctr e l Address -> Exp ctr (Join e PureE) 'R AddressPayable
toPayable = EPayable

typeMin, typeMax :: forall t ctr. (ValueType t, MinMaxType t) => Exp ctr ConstE 'R t
typeMin = EMin
typeMax = EMax

-- | Índice de mapeamento, array ou @bytesN@.
(!) :: (Indexable t, ValueType (Key t)) => Exp ctr e1 l1 t -> Exp ctr e2 l2 (Key t)
    -> Exp ctr (Join (Join e1 e2) (IdxEff t)) (IdxL l1 t) (Elem t)
(!) = EIdx

-- | Campo de struct: @field \@"owner" t@, ou @t.owner@ com @OverloadedRecordDot@.
field :: forall f t ctr e l. (KnownSymbol f, StructT t) => Exp ctr e l t
      -> Exp ctr (Join e (LocEff t)) (PathL l t) (FieldOf t f)
field = EField (Proxy @f)

instance (KnownSymbol f, StructT t, r ~ Exp ctr (Join e (LocEff t)) (PathL l t) (FieldOf t f))
    => HasField f (Exp ctr e l t) r where
  getField = EField (Proxy @f)

-- | @e.length@ de um array.
len :: ArrayT t => Exp ctr e l t -> Exp ctr (Join e (LocEff t)) 'R (UInt 256)
len = ELength

-- | @b.length@ de um @bytesM@: @M@, com @b@ avaliado (F13d, ADR 0034).
bytesLen :: Exp ctr e l (BytesN m) -> Exp ctr e 'R (UInt 8)
bytesLen = EBytesLength

-- | A cópia de um objeto em storage para a memória. Ela só aparece onde a
-- forma concreta copia implicitamente (inicializadores, atribuições,
-- argumentos, @return@); ler um componente dela lê o storage, por isso ela é
-- @view@.
copy :: MemOk t => Exp ctr e l t -> Exp ctr (Join e ViewE) 'R (Mem t)
copy = ECopy

-- | @new T[](n)@.
new :: forall t ctr e l. (SolType t, MemOk (DArray t)) => Exp ctr e l (UInt 256)
    -> Exp ctr (Join e PureE) 'R (Mem (DArray t))
new = ENew (Proxy @t)

-- | O construtor de struct @S(a, b, ...)@, em memória: @struct \@S (a, b)@.
struct :: forall s ctr tup. (SolStruct s, MemOk (Struct s), ArgsOf ctr (MemOfs (FieldTypes (Fields s))) tup)
       => tup -> Exp ctr (Join PureE (ArgsEff tup)) 'R (Mem (Struct s))
struct = EStruct (Proxy @s)

-- | @keccak256(abi.encode(args))@: o hash da codificação ABI dos argumentos,
-- cada um numa palavra de 32 bytes (ADR 0026). O efeito é o dos argumentos:
-- o hash de expressões constantes é uma expressão constante.
keccak256 :: KeccakArgs ctr tup => tup -> Exp ctr (ArgsEff tup) 'R (BytesN 32)
keccak256 = EKeccak False

-- | @keccak256(abi.encodePacked(args))@: cada argumento no tamanho do seu tipo.
keccak256Packed :: KeccakArgs ctr tup => tup -> Exp ctr (ArgsEff tup) 'R (BytesN 32)
keccak256Packed = EKeccak True

-- | @e.balance@.
balance :: AddressLike a => Exp ctr e l a -> Exp ctr (Join e ViewE) 'R (UInt 256)
balance = EBalance

-- | Chamada interna como expressão: a função é @pure@ ou @view@, não tem
-- parâmetros em memória e devolve um valor. As demais chamadas são comandos.
call :: (ArgsOf ctr ps tup, NotEffectful m, NotExternal v, NoMemParams ps)
     => Fn ctr ps '[r] v m -> tup -> Exp ctr (Join (ArgsEff tup) (FnEff m)) 'R r
call = ECall

-- | Chamada externa estática (a uma função @pure@ ou @view@) como expressão.
ext :: (ArgsOf ctr ps tup, StaticMut m, PublicVis v, ExtTypesOk ctr d ps '[r])
    => Exp ctr e0 l0 (Contract d) -> Fn d ps '[r] v m -> tup
    -> Exp ctr (Join (Join e0 (ArgsEff tup)) (FnEff m)) 'R r
ext = EExt

-- * Tradução

-- | A tradução acumula as declarações exigidas pelos tipos e pode falhar com
-- um erro residual (literal inválido, índice literal fora do array).
newtype Er a = Er {unEr :: TyInfo -> Either String (a, TyInfo)}

instance Functor Er where
  fmap f (Er g) = Er (fmap (\(a, i) -> (f a, i)) . g)

instance Applicative Er where
  pure a = Er (\i -> Right (a, i))
  Er f <*> Er g = Er (\i -> case f i of
                              Left err -> Left err
                              Right (h, i') -> fmap (\(a, i'') -> (h a, i'')) (g i'))

instance Monad Er where
  Er g >>= k = Er (\i -> case g i of
                           Left err -> Left err
                           Right (a, i') -> unEr (k a) i')

runEr :: Er a -> Either String (a, TyInfo)
runEr (Er g) = g mempty

runErFrom :: TyInfo -> Er a -> Either String (a, TyInfo)
runErFrom i (Er g) = g i

-- | Lê e substitui as declarações acumuladas.
erWith :: (TyInfo -> (a, TyInfo)) -> Er a
erWith f = Er (Right . f)

erErr :: String -> Er a
erErr msg = Er (const (Left msg))

erInfo :: TyInfo -> Er ()
erInfo t = Er (\i -> Right ((), i <> t))

-- | O tipo da forma concreta, registrando as declarações que ele exige.
erTy :: forall t. SolType t => Proxy t -> Er Sty
erTy p = erInfo (tyDecls p []) >> pure (solTy p)

erTys :: forall ts. SolTypes ts => Proxy ts -> Er [Sty]
erTys p = erInfo (tysDecls p []) >> pure (solTys p)

-- | O tipo numa local, num parâmetro ou num retorno ('solLocTy').
erLocTy :: forall t. SolType t => Proxy t -> Er Sty
erLocTy p = erInfo (tyDecls p []) >> pure (solLocTy p)

erLocTys :: forall ts. SolTypes ts => Proxy ts -> Er [Sty]
erLocTys p = erInfo (tysDecls p []) >> pure (solLocTys p)

-- | O resultado da tradução de uma subexpressão: a forma concreta e o que a
-- elaboração faria com ela.
data Ex = Ex Sexpr K

data K
  = KTyped Sexpr  -- ^ literal com o tipo explícito; o argumento é o literal sem ele
  | KEval         -- ^ avaliável na compilação ([evaluable]): literais, constantes e operadores
  | KOther

isTyped, isEval :: K -> Bool
isTyped (KTyped _) = True
isTyped _ = False
isEval KEval = True
isEval _ = False

-- | A forma concreta de uma expressão onde a elaboração conhece o tipo
-- esperado: inicializadores, argumentos, @return@, lado direito de atribuições,
-- chaves e índices. Um literal fica sem o tipo explícito.
eraseP :: Exp ctr e l t -> Er Sexpr
eraseP x = do
  Ex s k <- eraseX x
  pure (case k of KTyped p -> p; _ -> s)

-- | A forma concreta de uma expressão num contexto sem tipo esperado.
eraseE :: Exp ctr e l t -> Er Sexpr
eraseE x = (\(Ex s _) -> s) <$> eraseX x

sx :: Exp ctr e l t -> Er Sexpr
sx = eraseE

other :: Sexpr -> Er Ex
other s = pure (Ex s KOther)

-- | A tradução. Literais saem com o tipo explícito, exceto onde a elaboração
-- dá a eles exatamente o tipo da EDSL (o operando ao lado de um não literal,
-- mas nunca à esquerda de um @bytesM@, e as posições de 'eraseP'): assim um literal nunca é dobrado com outro nem
-- recebe o tipo móvel. Um operador nunca fica entre dois operandos avaliáveis
-- na compilação ([evaluable]: literais sem tipo explícito e constantes): a
-- constante sai com uma conversão para o próprio tipo (@126 * int8(CI)@), que
-- o solc não avalia. Assim nenhuma subexpressão é avaliada na compilação
-- ([div_ok], R-CONST-EVAL, ADR 0024), e a conta é feita na execução, como as
-- demais.
eraseX :: forall ctr e l t. Exp ctr e l t -> Er Ex
eraseX = \case
  ELit v -> do
    _ <- erTy (Proxy @t)
    pure (case litTyped v of
            Just s -> Ex s (KTyped (litPlain v))
            Nothing -> Ex (litPlain v) KOther)
  EBad msg -> erErr msg
  EConst n _ -> pure (Ex (SxName n) KEval)
  EVar n -> other (SxName n)
  EState n -> other (SxName n)
  EImm n -> other (SxName n)
  EEnv ev -> other (SxEnv (envVar ev))
  EThis -> other SxThis
  EUn op a -> do
    Ex s k <- eraseX a
    st <- erTy (Proxy @t)
    pure (if isEval k P.&& P.not (isLitS s)
            then Ex (SxUn (unop op) (SxConv st s)) KOther
            else Ex (SxUn (unop op) s) (if isEval k then KEval else KOther))
  EBin op (a :: Exp ctr e1 l1 a) b -> do
    l0 <- eraseX a
    r0 <- eraseX b
    let (bop, based, isDiv) = binop op
    pure (eraseBin bop based isDiv (solTy (Proxy @a)) l0 r0)
  EAnd a b -> SxAnd <$> sx a <*> sx b >>= other
  EOr a b -> SxOr <$> sx a <*> sx b >>= other
  ECond c a b -> SxCond <$> sx c <*> sx a <*> sx b >>= other
  EConv a -> do
    st <- erTy (Proxy @t)
    SxConv st <$> sx a >>= other
  EPayable a -> SxPayable <$> sx a >>= other
  EMin -> erTy (Proxy @t) >>= other . SxMin
  EMax -> erTy (Proxy @t) >>= other . SxMax
  EIdx (base :: Exp ctr e1 l1 b) key -> do
    sb <- sx base
    sk <- eraseP key
    checkIndex (idxBound (Proxy @b)) key
    other (SxIndex sb sk)
  EField p a -> do
    s <- sx a
    other (SxField s (symbolVal p))
  ELength a -> SxLength <$> sx a >>= other
  EBytesLength a -> SxLength <$> sx a >>= other
  ECopy a -> eraseX a
  EStruct (_ :: Proxy s) (args :: tup) -> do
    _ <- erTy (Proxy @(Struct s))
    as <- eraseArgs @ctr @(MemOfs (FieldTypes (Fields s))) args
    other (SxCall (typeName (Proxy @s)) as)
  ENew p n -> do
    st <- erTy p
    SxNew st <$> eraseP n >>= other
  EBalance a -> SxBalance <$> sx a >>= other
  ECall (f :: Fn ctr ps rs v m) (args :: tup) -> do
    as <- eraseArgs @ctr @ps args
    other (SxCall (fnName f) as)
  EExt target (f :: Fn d ps rs v m) (args :: tup) -> do
    st <- sx target
    as <- eraseArgs @ctr @ps args
    other (SxExt st (fnName f) Nothing as)
  EKeccak p args -> do
    as <- eraseKeccak @ctr args
    other (SxKeccak p as)

eraseBin :: Binop -> Bool -> Bool -> Sty -> Ex -> Ex -> Ex
eraseBin op based _isDiv ty (Ex ls lk) (Ex rs rk) =
  let plainR = case rk of KTyped p -> Just p; _ -> Nothing
      plainL = case lk of KTyped p -> Just p; _ -> Nothing
      (l1, r1)
        | Just p <- plainR, based P.|| P.not (isTyped lk) = (Ex ls lk, Ex p KEval)
        -- um literal à esquerda de um bytesM é um erro no solc (bin): fica com o tipo
        | Just p <- plainL, P.not based, P.not (isBytes ty) = (Ex p KEval, Ex rs rk)
        | Just p <- plainR = (Ex ls lk, Ex p KEval)
        | otherwise = (Ex ls lk, Ex rs rk)
      Ex ls1 lk1 = l1
      Ex rs1 rk1 = r1
      -- entre dois avaliáveis, a constante (o que não é literal) ganha a
      -- conversão; nos operadores com base, o da esquerda, que nunca é um
      -- literal sem tipo
      (ls2, rs2)
        | isEval lk1 P.&& isEval rk1 =
            if isLitS ls1 P.&& P.not based then (ls1, SxConv ty rs1) else (SxConv ty ls1, rs1)
        | otherwise = (ls1, rs1)
  in Ex (SxBin op ls2 rs2) KOther

-- | Um literal sem tipo explícito (inclusive negativo).
isLitS :: Sexpr -> Bool
isLitS = \case
  SxNum _ -> True
  SxHex _ _ -> True
  SxUn UNeg e -> isLitS e
  _ -> False

isBytes :: Sty -> Bool
isBytes = \case SyBytes _ -> True; _ -> False

envVar :: Env e t -> Env_var
envVar = \case
  ESender -> EvSender
  EValue -> EvValue
  ETimestamp -> EvTimestamp
  ENumber -> EvNumber
  EPrevrandao -> EvPrevrandao
  ESelf -> EvThis

unop :: UnOp a -> Unop
unop = \case
  Not -> UNot
  Neg -> UNeg
  BitNot -> UBitNot

-- | O operador, se é de base ([is_base_op]) e se é divisão ou resto.
binop :: BinOp a b r -> (Binop, Bool, Bool)
binop = \case
  Arith OAdd -> (BAdd, False, False)
  Arith OSub -> (BSub, False, False)
  Arith OMul -> (BMul, False, False)
  Arith ODiv -> (BDiv, False, True)
  Arith OMod -> (BMod, False, True)
  Pow -> (BExp, True, False)
  Shift OShl -> (BShl, True, False)
  Shift OShr -> (BShr, True, False)
  Bit OAnd -> (BBitAnd, False, False)
  Bit OOr -> (BBitOr, False, False)
  Bit OXor -> (BBitXor, False, False)
  Eqv c -> (cmp c, False, False)
  Ord c -> (cmp c, False, False)
  where
    cmp = \case
      OEq -> BEq
      ONe -> BNe
      OLt -> BLt
      OLe -> BLe
      OGt -> BGt
      OGe -> BGe

-- | O valor de uma expressão que a elaboração transforma num literal anotado:
-- literais, constantes com literal e @type(T).min/max@.
staticLit :: Exp ctr e l t -> Maybe Integer
staticLit = \case
  ELit v -> litInt v
  EConst _ v -> v
  (EMin :: Exp ctr e l t) -> minOf (Proxy @t)
  (EMax :: Exp ctr e l t) -> maxOf (Proxy @t)
  _ -> Nothing
  where
    minOf :: forall u. SolType u => Proxy u -> Maybe Integer
    minOf p = case solTy p of
      SyUint _ -> Just 0
      SyInt n -> Just (P.negate (2 ^ (n P.- 1)))
      _ -> Just 0
    maxOf :: forall u. SolType u => Proxy u -> Maybe Integer
    maxOf p = case solTy p of
      SyUint n -> Just (2 ^ n P.- 1)
      SyInt n -> Just (2 ^ (n P.- 1) P.- 1)
      _ -> Nothing

-- | Índices literais: num array fixo, o literal precisa estar dentro do array
-- ([elab_index]); num @bytesN@, todo índice que a elaboração transforma em
-- literal ([lit_index_ok]). Fora disso, o solc também rejeita o programa.
checkIndex :: IdxBound -> Exp ctr e l t -> Er ()
checkIndex b key = case (b, key) of
  (ArrBound n, ELit v) | Just z <- litInt v, z P.>= n ->
    erErr ("índice literal " <> show z <> " fora de um array de " <> show n <> " elementos")
  (ByteBound m, _) | Just z <- staticLit key, z P.>= m ->
    erErr ("índice literal " <> show z <> " fora de um bytes" <> show m)
  _ -> pure ()
