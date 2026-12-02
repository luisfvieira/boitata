{-# LANGUAGE NoStarIsType #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE UndecidableSuperClasses #-}

-- | Os tipos da EDSL (F5, ADR 0020): os tipos Solidity como tipos Haskell, os
-- efeitos das expressões e os contextos dos comandos como índices de tipo, e
-- as restrições (famílias de tipos com mensagens de erro) que fazem um
-- programa mal tipado não compilar.
--
-- Os tipos valor têm representação Haskell ('UInt', 'SInt', 'BytesN',
-- 'Address', 'AddressPayable', 'Bool', 'EnumOf', 'Contract'): a EDSL só aceita
-- valores de tipos Solidity ('ValueType'). Os tipos referência ('Mapping',
-- 'Array', 'DArray', 'Struct') não têm valores Haskell; 'Mem' marca a
-- memória.
--
-- 'Str' é a @string@ (F13a, ADR 0031). Como na forma anotada, ela se comporta
-- como um tipo valor imutável: uma local, um parâmetro ou um retorno 'Str' é
-- @string memory@, e não há ponteiro @string storage@ (R-STRING-STORAGE). Ela
-- não se compara ('WordType'), não é ramo do condicional (R-TERNARY-REF), não
-- entra em @keccak256@ (R-KECCAK-VALUE) e não é @immutable@.
module SolPbt.EDSL.Types
  ( -- * Tipos valor
    UInt (..)
  , SInt (..)
  , BytesN (..)
  , Address (..)
  , AddressPayable (..)
  , EnumOf (..)
  , Contract (..)
  , Str (..)
  , UInt8
  , UInt16
  , UInt32
  , UInt64
  , UInt128
  , UInt160
  , UInt256
  , Int8
  , Int16
  , Int32
  , Int64
  , Int128
  , Int256
  , Bytes1
  , Bytes2
  , Bytes4
  , Bytes20
  , Bytes32
    -- * Tipos referência
  , Mapping
  , Array
  , DArray
  , Struct
  , Mem
  , Indexed
  , FieldK (..)
  , SolStruct (..)
  , KnownFields (..)
  , SolEnum (..)
  , Scope (..)
  , KnownScope (..)
  , enumMembers
  , enumIndex
  , typeName
    -- * Classes
  , SolType (..)
  , ValueType (..)
  , SolTypes (..)
  , TyInfo (..)
  , tyInfoStruct
  , tyInfoEnum
  , tyInfoContract
  , tyInfoError
    -- * Propriedades dos tipos
  , IsValue
  , WordType
  , IsMem
  , HasMap
  , HasStructArray
  , MemOf
  , MemOfs
  , MemOk
  , Decl0Ok
  , NotMem
  , ValidKey
  , FieldNames
  , FieldTypes
  , FieldOf
  , LookupField
  , GetterKeys
  , GetterRets
  , GetterOk
  , Shared
  , AllShared
  , IntType
  , UIntType
  , SignedType
  , IntOrBytes
  , OrderedType
  , ConvOk
  , AddressLike
  , MinMaxType
    -- * Efeitos e lugares
  , Perm (..)
  , Eff (..)
  , ConstE
  , PureE
  , ViewE
  , ValueE
  , LitEff
  , PermOfE
  , Join
  , PermLe
  , Lv (..)
  , PathL
  , MapL
  , LocEff
    -- * Contextos dos comandos
  , SCtx (..)
  , CtrS
  , PermS
  , ValS
  , RetS
  , LoopS
  , UnckS
  , CtorS
  , InLoop
  , InUnck
  , EffOk
  , WriteOk
  , LoopOk
  , NotUnck
  , Require
    -- * Funções
  , MutK (..)
  , VisK (..)
  , VisS (..)
  , MutS (..)
  , PermOf
  , FnEff
  , IsExternalVis
  , FnS
  , CtorCtx
  , ModCtx
  , FnOk
  , CallPermOk
  , NotEffectful
  , NotExternal
  , PublicVis
  , NoMemParams
  , ParamsOk
  , RetsOk
  , TupleComps
  , ModOk
  , visVal
  , mutVal
  , StaticMut
  , PayableMut
  , IsPayable
    -- * Eventos
  , UnIdx
  , UnIdxs
  , IndexedCount
  , IsIndexed
  , EventParamsOk
  , ErrorParamsOk
    -- * Tuplas
  , Tup
  , Len
  ) where

import Data.Kind (Constraint, Type)
import Data.Proxy (Proxy (..))
import Data.Type.Bool (If, Not, type (&&), type (||))
import Data.Type.Equality (type (==))
import Data.Typeable (Typeable, tyConName, typeRep, typeRepTyCon)
import GHC.TypeLits
import SolPbt.Core.Interp (Serror_decl, Sevent_decl, Dval (..), Mutability (..), Senum_decl (..), Sexpr (..), Sstruct_decl (..),
                           Sty (..), Unop (..), Value (..), Visibility (..))
import SolPbt.Core.Utf8 (decodeUtf8, encodeUtf8)

-- * Tipos valor

-- | @uintN@: um inteiro em @[0, 2^N)@.
newtype UInt (n :: Nat) = UInt Integer
  deriving (Eq, Ord, Show)

-- | @intN@: um inteiro em @[-2^(N-1), 2^(N-1))@.
newtype SInt (n :: Nat) = SInt Integer
  deriving (Eq, Ord, Show)

-- | @bytesN@: o inteiro sem sinal de @8N@ bits cujo byte mais significativo é o
-- primeiro.
newtype BytesN (n :: Nat) = BytesN Integer
  deriving (Eq, Ord, Show)

newtype Address = Address Integer
  deriving (Eq, Ord, Show)

newtype AddressPayable = AddressPayable Integer
  deriving (Eq, Ord, Show)

-- | Um membro do enum Solidity descrito pelo tipo Haskell @e@ ('SolEnum').
newtype EnumOf (e :: Type) = EnumOf e
  deriving (Eq, Ord, Show)

-- | Um endereço com o tipo do contrato (ou interface) @d@: o tipo Haskell que
-- marca o contrato na EDSL, cujo nome é o nome do contrato.
newtype Contract (d :: Type) = ContractAt Integer
  deriving (Eq, Ord, Show)

-- | @string@: o texto (pontos de código), codificado em UTF-8 na forma
-- concreta.
newtype Str = Str String
  deriving (Eq, Ord, Show)

type UInt8 = UInt 8
type UInt16 = UInt 16
type UInt32 = UInt 32
type UInt64 = UInt 64
type UInt128 = UInt 128
type UInt160 = UInt 160
type UInt256 = UInt 256
type Int8 = SInt 8
type Int16 = SInt 16
type Int32 = SInt 32
type Int64 = SInt 64
type Int128 = SInt 128
type Int256 = SInt 256
type Bytes1 = BytesN 1
type Bytes2 = BytesN 2
type Bytes4 = BytesN 4
type Bytes20 = BytesN 20
type Bytes32 = BytesN 32

-- * Tipos referência

-- | @mapping(K => V)@: só em storage.
data Mapping (k :: Type) (v :: Type)

-- | @T[n]@.
data Array (t :: Type) (n :: Nat)

-- | @T[]@.
data DArray (t :: Type)

-- | A struct Solidity descrita pelo tipo Haskell @s@ ('SolStruct').
data Struct (s :: Type)

-- | @T memory@: uma referência para um objeto em memória.
data Mem (t :: Type)

-- | Um parâmetro @indexed@ de evento.
data Indexed (t :: Type)

-- | Um campo de struct: o nome e o tipo.
data FieldK = Symbol ::: Type

infixr 6 :::

-- | Onde uma struct ou um enum é declarado (F13c, ADR 0033): em cada
-- contrato que o usa (o padrão) ou uma vez, no nível do arquivo. Só os de
-- nível de arquivo passam de um contrato a outro (chamadas externas e
-- interfaces), porque têm o mesmo nome em todo o programa.
data Scope = ContractScope | FileScope

class KnownScope (sc :: Scope) where
  scopeVal :: Proxy sc -> Scope

instance KnownScope 'ContractScope where
  scopeVal _ = ContractScope

instance KnownScope 'FileScope where
  scopeVal _ = FileScope

-- | Uma struct: os campos, na ordem da declaração. O nome Solidity é o nome do
-- tipo Haskell. @type StructScope S = 'FileScope@ a declara no nível do
-- arquivo.
class (Typeable s, KnownFields (Fields s), KnownScope (StructScope s)) => SolStruct s where
  type Fields s :: [FieldK]
  type StructScope s :: Scope
  type StructScope s = 'ContractScope

-- | Um enum: os construtores do tipo Haskell, na ordem de 'Enum', são os
-- membros; o nome Solidity é o nome do tipo. @type EnumScope E = 'FileScope@
-- o declara no nível do arquivo.
class (Typeable e, Show e, Enum e, Bounded e, KnownScope (EnumScope e)) => SolEnum e where
  type EnumScope e :: Scope
  type EnumScope e = 'ContractScope

enumMembers :: forall e. SolEnum e => Proxy e -> [String]
enumMembers _ = map show [minBound .. maxBound :: e]

enumIndex :: forall e. SolEnum e => e -> Integer
enumIndex x = toInteger (fromEnum x - fromEnum (minBound :: e))

-- | O nome Solidity de uma struct, enum ou contrato: o nome do tipo Haskell.
typeName :: forall a. Typeable a => Proxy a -> String
typeName _ = tyConName (typeRepTyCon (typeRep (Proxy @a)))

-- * Classes

-- | As declarações que um tipo exige no contrato: structs, enums e contratos
-- referenciados, e os erros encontrados (struct recursiva, enum inválido).
-- As de nível de arquivo (F13c) ficam à parte: structs, enums, e os eventos
-- e erros de nível de arquivo emitidos.
data TyInfo = TyInfo
  { tiStructs :: [Sstruct_decl]
  , tiEnums :: [Senum_decl]
  , tiContracts :: [String]
  , tiErrors :: [String]
  , tiFileStructs :: [Sstruct_decl]
  , tiFileEnums :: [Senum_decl]
  , tiFileEvents :: [Sevent_decl]
  , tiFileErrors :: [Serror_decl]
  }

instance Semigroup TyInfo where
  TyInfo a b c d e f g h <> TyInfo a' b' c' d' e' f' g' h' =
    TyInfo (a <> a') (b <> b') (c <> c') (d <> d') (e <> e') (f <> f') (g <> g') (h <> h')

instance Monoid TyInfo where
  mempty = TyInfo [] [] [] [] [] [] [] []

tyInfoStruct :: Sstruct_decl -> TyInfo
tyInfoStruct d = mempty { tiStructs = [d] }

tyInfoEnum :: Senum_decl -> TyInfo
tyInfoEnum d = mempty { tiEnums = [d] }

tyInfoContract :: String -> TyInfo
tyInfoContract c = mempty { tiContracts = [c] }

tyInfoError :: String -> TyInfo
tyInfoError e = mempty { tiErrors = [e] }

-- | Um tipo Solidity: o tipo da forma concreta e as declarações que ele exige.
-- O argumento de 'tyDecls' é a pilha de structs em expansão (para achar
-- structs recursivas).
class SolType t where
  solTy :: Proxy t -> Sty
  -- | O tipo numa local, num parâmetro ou num retorno: 'solTy', exceto
  -- @string memory@ para 'Str'.
  solLocTy :: Proxy t -> Sty
  solLocTy = solTy
  tyDecls :: Proxy t -> [String] -> TyInfo
  tyDecls _ _ = mempty

-- | Um tipo valor: tem valores Haskell e literais.
class SolType t => ValueType t where
  -- | O literal onde a elaboração conhece o tipo esperado (inicializador,
  -- argumento, @return@, atribuição, operando ao lado de um não literal).
  litPlain :: t -> Sexpr
  -- | O literal com o tipo explícito, onde a elaboração calcularia o tipo de
  -- um literal sozinho (ADR 0020). 'Nothing' quando 'litPlain' já tem o tipo.
  litTyped :: t -> Maybe Sexpr
  litTyped _ = Nothing
  -- | O valor inteiro do literal, para conferir índices literais.
  litInt :: t -> Maybe Integer
  litInt _ = Nothing
  -- | O valor a partir de um literal numérico Haskell.
  fromNum :: Integer -> Either String t
  fromNum _ = Left ("literais numéricos não têm o tipo " <> show (solTy (Proxy @t)))
  toDval :: t -> Dval
  fromDval :: Dval -> Maybe t

-- | Listas de tipos Solidity.
class SolTypes (ts :: [Type]) where
  solTys :: Proxy ts -> [Sty]
  solLocTys :: Proxy ts -> [Sty]
  tysDecls :: Proxy ts -> [String] -> TyInfo

instance SolTypes '[] where
  solTys _ = []
  solLocTys _ = []
  tysDecls _ _ = mempty

instance (SolType t, SolTypes ts) => SolTypes (t ': ts) where
  solTys _ = solTy (Proxy @t) : solTys (Proxy @ts)
  solLocTys _ = solLocTy (Proxy @t) : solLocTys (Proxy @ts)
  tysDecls _ st = tyDecls (Proxy @t) st <> tysDecls (Proxy @ts) st

class KnownFields (fs :: [FieldK]) where
  fieldList :: Proxy fs -> [(String, Sty)]
  fieldDecls :: Proxy fs -> [String] -> TyInfo

instance KnownFields '[] where
  fieldList _ = []
  fieldDecls _ _ = mempty

instance (KnownSymbol f, SolType t, KnownFields fs) => KnownFields ((f ::: t) ': fs) where
  fieldList _ = (symbolVal (Proxy @f), solTy (Proxy @t)) : fieldList (Proxy @fs)
  fieldDecls _ st = tyDecls (Proxy @t) st <> fieldDecls (Proxy @fs) st

-- ** Instâncias

instance SolType Bool where
  solTy _ = SyBool

instance ValueType Bool where
  litPlain = SxBool
  toDval = DVal . VBool
  fromDval (DVal (VBool b)) = Just b
  fromDval _ = Nothing

-- | Larguras de @uintN@/@intN@: múltiplos de 8 de 8 a 256.
type ValidWidth (n :: Nat) =
  Require ((8 <=? n) && (n <=? 256) && (Mod n 8 == 0))
    ('Text "largura de inteiro inválida: " ':<>: 'ShowType n ':<>: 'Text " (use 8, 16, ..., 256)")

type ValidBytes (n :: Nat) =
  Require ((1 <=? n) && (n <=? 32))
    ('Text "bytes" ':<>: 'ShowType n ':<>: 'Text " não existe (use bytes1 a bytes32)")

rangeErr :: String -> Integer -> Either String a
rangeErr t z = Left ("o literal " <> show z <> " não cabe em " <> t)

instance (KnownNat n, ValidWidth n) => SolType (UInt n) where
  solTy _ = SyUint (natVal (Proxy @n))

instance (KnownNat n, ValidWidth n) => ValueType (UInt n) where
  litPlain (UInt z) = SxNum z
  litTyped (UInt z) = Just (SxConv (SyUint (natVal (Proxy @n))) (SxNum z))
  litInt (UInt z) = Just z
  fromNum z
    | 0 <= z && z < 2 ^ natVal (Proxy @n) = Right (UInt z)
    | otherwise = rangeErr ("uint" <> show (natVal (Proxy @n))) z
  toDval (UInt z) = DVal (VInt z)
  fromDval (DVal (VInt z)) | 0 <= z && z < 2 ^ natVal (Proxy @n) = Just (UInt z)
  fromDval _ = Nothing

-- | Um literal negativo é @-z@ (o menos unário aplicado ao literal), como na
-- sintaxe Solidity.
signedLit :: Integer -> Sexpr
signedLit z
  | z < 0 = SxUn UNeg (SxNum (negate z))
  | otherwise = SxNum z

instance (KnownNat n, ValidWidth n) => SolType (SInt n) where
  solTy _ = SyInt (natVal (Proxy @n))

instance (KnownNat n, ValidWidth n) => ValueType (SInt n) where
  litPlain (SInt z) = signedLit z
  litTyped (SInt z) = Just (SxConv (SyInt (natVal (Proxy @n))) (signedLit z))
  litInt (SInt z) = Just z
  fromNum z
    | negate h <= z && z < h = Right (SInt z)
    | otherwise = rangeErr ("int" <> show (natVal (Proxy @n))) z
    where h = 2 ^ (natVal (Proxy @n) - 1)
  toDval (SInt z) = DVal (VInt z)
  fromDval (DVal (VInt z)) | negate h <= z && z < h = Just (SInt z)
    where h = 2 ^ (natVal (Proxy @n) - 1)
  fromDval _ = Nothing

instance (KnownNat n, ValidBytes n) => SolType (BytesN n) where
  solTy _ = SyBytes (natVal (Proxy @n))

-- | Um literal @bytesN@ é hexadecimal com exatamente @2N@ dígitos. Com
-- @N = 20@ seriam 40 dígitos, um literal de endereço no solc (T-Hex,
-- R-ADDRESS-LITERAL): @bytes20@ é escrito @bytes20(uint160(z))@, que já tem
-- o tipo exato.
instance (KnownNat n, ValidBytes n) => ValueType (BytesN n) where
  litPlain (BytesN z)
    | natVal (Proxy @n) == 20 = SxConv (SyBytes 20) (SxConv (SyUint 160) (SxNum z))
    | otherwise = SxHex z (2 * natVal (Proxy @n))
  litTyped b
    | natVal (Proxy @n) == 20 = Nothing
    | otherwise = Just (SxConv (SyBytes (natVal (Proxy @n))) (litPlain b))
  litInt (BytesN z) = Just z
  fromNum z
    | 0 <= z && z < 2 ^ (8 * natVal (Proxy @n)) = Right (BytesN z)
    | otherwise = rangeErr ("bytes" <> show (natVal (Proxy @n))) z
  toDval (BytesN z) = DVal (VInt z)
  fromDval (DVal (VInt z)) | 0 <= z && z < 2 ^ (8 * natVal (Proxy @n)) = Just (BytesN z)
  fromDval _ = Nothing

addrBound :: Integer
addrBound = 2 ^ (160 :: Integer)

instance SolType Address where
  solTy _ = SyAddress

-- | Um literal de endereço é a conversão @address(z)@ (CE-LitA).
instance ValueType Address where
  litPlain (Address z) = SxConv SyAddress (SxNum z)
  fromNum z
    | 0 <= z && z < addrBound = Right (Address z)
    | otherwise = rangeErr "address" z
  toDval (Address z) = DVal (VInt z)
  fromDval (DVal (VInt z)) | 0 <= z && z < addrBound = Just (Address z)
  fromDval _ = Nothing

instance SolType AddressPayable where
  solTy _ = SyAddrPay

-- | @payable(address(z))@.
instance ValueType AddressPayable where
  litPlain (AddressPayable z) = SxPayable (SxConv SyAddress (SxNum z))
  fromNum z
    | 0 <= z && z < addrBound = Right (AddressPayable z)
    | otherwise = rangeErr "address payable" z
  toDval (AddressPayable z) = DVal (VInt z)
  fromDval (DVal (VInt z)) | 0 <= z && z < addrBound = Just (AddressPayable z)
  fromDval _ = Nothing

instance SolEnum e => SolType (EnumOf e) where
  solTy _ = SyNamed (typeName (Proxy @e))
  tyDecls _ _ =
    (case scopeVal (Proxy @(EnumScope e)) of
       ContractScope -> tyInfoEnum (MkSEnum n ms)
       FileScope -> mempty {tiFileEnums = [MkSEnum n ms]})
      <> if 1 <= length ms && length ms <= 256 then mempty
         else tyInfoError ("o enum " <> n <> " precisa ter de 1 a 256 membros")
    where
      n = typeName (Proxy @e)
      ms = enumMembers (Proxy @e)

instance SolEnum e => ValueType (EnumOf e) where
  litPlain (EnumOf x) = SxEnumVal (typeName (Proxy @e)) (show x)
  toDval (EnumOf x) = DVal (VInt (enumIndex x))
  fromDval (DVal (VInt z))
    | 0 <= z && z < toInteger (length ms) = Just (EnumOf (ms !! fromInteger z))
    where ms = [minBound .. maxBound :: e]
  fromDval _ = Nothing

instance Typeable d => SolType (Contract d) where
  solTy _ = SyNamed (typeName (Proxy @d))
  tyDecls _ _ = tyInfoContract (typeName (Proxy @d))

-- | Um endereço convertido para o tipo do contrato (CE-LitA e CE-Con).
instance Typeable d => ValueType (Contract d) where
  litPlain (ContractAt z) = SxConv (SyNamed (typeName (Proxy @d))) (SxConv SyAddress (SxNum z))
  toDval (ContractAt z) = DVal (VInt z)
  fromDval (DVal (VInt z)) | 0 <= z && z < addrBound = Just (ContractAt z)
  fromDval _ = Nothing

instance SolType Str where
  solTy _ = SyString
  solLocTy _ = SyMem SyString

-- | Um literal de string, já em UTF-8 (cada 'Char' da forma concreta é um
-- byte).
instance ValueType Str where
  litPlain (Str x) = SxStr (encodeUtf8 x)
  toDval (Str x) = DVal (VStr (encodeUtf8 x))
  fromDval (DVal (VStr b)) = Str <$> decodeUtf8 b
  fromDval _ = Nothing

instance (ValidKey k, ValueType k, SolType v, NotMem v) => SolType (Mapping k v) where
  solTy _ = SyMapping (solTy (Proxy @k)) (solTy (Proxy @v))
  tyDecls _ st = tyDecls (Proxy @k) st <> tyDecls (Proxy @v) st

instance (SolType t, NotMem t, KnownNat n, ValidLength n) => SolType (Array t n) where
  solTy _ = SyArray (solTy (Proxy @t)) (natVal (Proxy @n))
  tyDecls _ = tyDecls (Proxy @t)

instance (SolType t, NotMem t) => SolType (DArray t) where
  solTy _ = SyDArray (solTy (Proxy @t))
  tyDecls _ = tyDecls (Proxy @t)

-- | A declaração da struct e as dos tipos dos campos; uma struct que aparece
-- na própria expansão é recursiva (R-RECURSIVE-STRUCT).
instance SolStruct s => SolType (Struct s) where
  solTy _ = SyNamed (typeName (Proxy @s))
  tyDecls _ st
    | n `elem` st = tyInfoError ("a struct " <> n <> " é recursiva")
    | otherwise =
        (case scopeVal (Proxy @(StructScope s)) of
           ContractScope -> tyInfoStruct d
           FileScope -> mempty {tiFileStructs = [d]})
          <> fieldDecls (Proxy @(Fields s)) (n : st)
    where
      n = typeName (Proxy @s)
      d = MkSStruct n (fieldList (Proxy @(Fields s)))

instance (SolType t, MemOk t) => SolType (Mem t) where
  solTy _ = SyMem (solTy (Proxy @t))
  tyDecls _ = tyDecls (Proxy @t)

type ValidLength (n :: Nat) =
  ( Require (1 <=? n) ('Text "um array fixo tem ao menos um elemento")
  , Require (n <=? 2 ^ 256 - 1) ('Text "um array fixo tem no máximo 2^256 - 1 elementos") )

-- * Propriedades dos tipos

type family IsValue (t :: Type) :: Bool where
  IsValue Bool = 'True
  IsValue (UInt _) = 'True
  IsValue (SInt _) = 'True
  IsValue (BytesN _) = 'True
  IsValue Address = 'True
  IsValue AddressPayable = 'True
  IsValue (EnumOf _) = 'True
  IsValue (Contract _) = 'True
  IsValue Str = 'True
  IsValue _ = 'False

-- | Os tipos valor do Solidity: os da EDSL, exceto 'Str' ([is_word]). São os
-- que @==@, o condicional (R-TERNARY-REF), @keccak256@ (R-KECCAK-VALUE) e
-- @immutable@ aceitam.
type family WordType (t :: Type) :: Constraint where
  WordType Str =
    TypeError ('Text "string não se compara, não é ramo do condicional, não entra em keccak256"
               ':$$: 'Text "e não é immutable (R-STRING, R-TERNARY-REF, R-KECCAK-VALUE)")
  WordType _ = ()

type family IsMem (t :: Type) :: Bool where
  IsMem (Mem _) = 'True
  IsMem _ = 'False

-- | O tipo é ou contém um mapeamento ([has_map]).
type family HasMap (t :: Type) :: Bool where
  HasMap (Mapping _ _) = 'True
  HasMap (Array t _) = HasMap t
  HasMap (DArray t) = HasMap t
  HasMap (Mem t) = HasMap t
  HasMap (Struct s) = AnyMap (FieldTypes (Fields s))
  HasMap _ = 'False

type family AnyMap (ts :: [Type]) :: Bool where
  AnyMap '[] = 'False
  AnyMap (t ': ts) = HasMap t || AnyMap ts

type family IsStruct (t :: Type) :: Bool where
  IsStruct (Struct _) = 'True
  IsStruct _ = 'False

-- | O tipo contém um array de structs ([has_struct_array], R-STRUCT-ARRAY-COPY).
type family HasStructArray (t :: Type) :: Bool where
  HasStructArray (Struct s) = AnyStructArray (FieldTypes (Fields s))
  HasStructArray (Array t _) = IsStruct t || HasStructArray t
  HasStructArray (DArray t) = IsStruct t || HasStructArray t
  HasStructArray _ = 'False

type family AnyStructArray (ts :: [Type]) :: Bool where
  AnyStructArray '[] = 'False
  AnyStructArray (t ': ts) = HasStructArray t || AnyStructArray ts

-- | O tipo de um componente de um objeto em memória ([mem_of]).
type family MemOf (t :: Type) :: Type where
  MemOf t = If (IsValue t) t (Mem t)

type family MemOfs (ts :: [Type]) :: [Type] where
  MemOfs '[] = '[]
  MemOfs (t ': ts) = MemOf t ': MemOfs ts

-- | Tipos que podem estar em memória: referências sem mapeamentos ([mem_ok]).
type MemOk (t :: Type) =
  ( Require (Not (IsValue t)) ('Text "o tipo valor " ':<>: 'ShowType t ':<>: 'Text " não fica em memória")
  , Require (Not (IsMem t)) ('Text "memória dentro de memória: " ':<>: 'ShowType t)
  , Require (Not (HasMap t))
      ('Text "o tipo " ':<>: 'ShowType t ':<>: 'Text " contém um mapeamento e não fica em memória")
  )

type NotMem (t :: Type) =
  Require (Not (IsMem t))
    ('Text "o marcador de memória só aparece no topo do tipo de uma local, parâmetro ou retorno: "
     ':<>: 'ShowType t)

-- | Tipos de declarações sem inicializador, parâmetros externos e retornos:
-- tipos valor ou referências em memória ([decl0_ok]).
type family Decl0Ok (t :: Type) :: Constraint where
  Decl0Ok (Mem _) = ()
  Decl0Ok t =
    Require (IsValue t)
      ('Text "o tipo " ':<>: 'ShowType t
       ':<>: 'Text " precisa ser um tipo valor ou estar em memória (Mem) aqui")

-- | A chave de um mapeamento: tipo valor, exceto @address payable@.
type family ValidKey (k :: Type) :: Constraint where
  ValidKey AddressPayable =
    TypeError ('Text "address payable não é chave de mapeamento (use Address)")
  ValidKey k = Require (IsValue k) ('Text "a chave de um mapeamento é um tipo valor: " ':<>: 'ShowType k)

type family FieldNames (fs :: [FieldK]) :: [Symbol] where
  FieldNames '[] = '[]
  FieldNames ((f ::: _) ': fs) = f ': FieldNames fs

type family FieldTypes (fs :: [FieldK]) :: [Type] where
  FieldTypes '[] = '[]
  FieldTypes ((_ ::: t) ': fs) = t ': FieldTypes fs

type family LookupField (s :: Type) (f :: Symbol) (fs :: [FieldK]) :: Type where
  LookupField s f '[] =
    TypeError ('Text "a struct " ':<>: 'ShowType s ':<>: 'Text " não tem o campo " ':<>: 'ShowType f)
  LookupField s f ((f ::: t) ': _) = t
  LookupField s f (_ ': fs) = LookupField s f fs

-- | O tipo do campo @f@ de uma struct em storage, ou em memória.
type family FieldOf (t :: Type) (f :: Symbol) :: Type where
  FieldOf (Struct s) f = LookupField s f (Fields s)
  FieldOf (Mem (Struct s)) f = MemOf (LookupField s f (Fields s))
  FieldOf t f = TypeError ('Text "acesso ao campo " ':<>: 'ShowType f
                           ':<>: 'Text " de um tipo que não é struct: " ':<>: 'ShowType t)

-- | Parâmetros e retornos do getter de uma variável pública ([getter_sig]).
type family GetterKeys (t :: Type) :: [Type] where
  GetterKeys (Mapping k v) = k ': GetterKeys v
  GetterKeys (Array t _) = UInt 256 ': GetterKeys t
  GetterKeys (DArray t) = UInt 256 ': GetterKeys t
  GetterKeys _ = '[]

type family GetterRets (t :: Type) :: [Type] where
  GetterRets (Mapping _ v) = GetterRets v
  GetterRets (Array t _) = GetterRets t
  GetterRets (DArray t) = GetterRets t
  GetterRets (Struct s) = NotSkipped (FieldTypes (Fields s))
  GetterRets t = '[t]

type family Skipped (t :: Type) :: Bool where
  Skipped (Mapping _ _) = 'True
  Skipped (Array _ _) = 'True
  Skipped (DArray _) = 'True
  Skipped _ = 'False

type family NotSkipped (ts :: [Type]) :: [Type] where
  NotSkipped '[] = '[]
  NotSkipped (t ': ts) = If (Skipped t) (NotSkipped ts) (t ': NotSkipped ts)

-- | O getter devolve algum valor, e cada retorno é um tipo valor ou fica em
-- memória ([getter_ok]).
type family GetterOk (t :: Type) :: Constraint where
  GetterOk t =
    ( Require (Not (GetterRets t == '[]))
        ('Text "o getter de uma variável pública do tipo " ':<>: 'ShowType t
         ':<>: 'Text " não devolveria nada")
    , AllGetterRets (GetterRets t) )

type family AllGetterRets (ts :: [Type]) :: Constraint where
  AllGetterRets '[] = ()
  AllGetterRets (t ': ts) =
    ( Require (IsValue t || Not (HasMap t))
        ('Text "o getter devolveria um tipo com mapeamento: " ':<>: 'ShowType t)
    , AllGetterRets ts )

-- | Tipos sem structs nem enums: os de outro contrato não têm nome no
-- chamador ([unnamed]).
-- | Os tipos que passam de um contrato a outro (F13c): structs e enums só de
-- nível de arquivo ('FileScope').
type family Shared (t :: Type) :: Bool where
  Shared (Struct s) = IsFileScope (StructScope s)
  Shared (EnumOf e) = IsFileScope (EnumScope e)
  Shared (Mapping k v) = Shared k && Shared v
  Shared (Array t _) = Shared t
  Shared (DArray t) = Shared t
  Shared (Mem t) = Shared t
  Shared _ = 'True

type family IsFileScope (sc :: Scope) :: Bool where
  IsFileScope 'FileScope = 'True
  IsFileScope 'ContractScope = 'False

type family AllShared (ts :: [Type]) :: Bool where
  AllShared '[] = 'True
  AllShared (t ': ts) = Shared t && AllShared ts

type family IntType (t :: Type) :: Constraint where
  IntType (UInt _) = ()
  IntType (SInt _) = ()
  IntType t = TypeError ('Text "operação aritmética num tipo que não é inteiro: " ':<>: 'ShowType t)

type family UIntType (t :: Type) :: Constraint where
  UIntType (UInt _) = ()
  UIntType t = TypeError ('Text "o expoente e o deslocamento são inteiros sem sinal, não "
                          ':<>: 'ShowType t)

type family SignedType (t :: Type) :: Constraint where
  SignedType (SInt _) = ()
  SignedType t = TypeError ('Text "o menos unário só se aplica a inteiros com sinal, não "
                            ':<>: 'ShowType t)

type family IntOrBytes (t :: Type) :: Constraint where
  IntOrBytes (UInt _) = ()
  IntOrBytes (SInt _) = ()
  IntOrBytes (BytesN _) = ()
  IntOrBytes t = TypeError ('Text "operação bit a bit num tipo que não é inteiro nem bytesN: "
                            ':<>: 'ShowType t)

-- | Tipos comparáveis com @<@ ([is_ordered]).
type family OrderedType (t :: Type) :: Constraint where
  OrderedType (UInt _) = ()
  OrderedType (SInt _) = ()
  OrderedType (BytesN _) = ()
  OrderedType Address = ()
  OrderedType AddressPayable = ()
  OrderedType (Contract _) = ()
  OrderedType (EnumOf _) = ()
  OrderedType t = TypeError ('Text "o tipo " ':<>: 'ShowType t ':<>: 'Text " não é ordenado")

-- | Conversões explícitas ([conv_ok]); para @address payable@, use
-- @toPayable@ ([elab_conv]).
type family ConvOk (a :: Type) (b :: Type) :: Constraint where
  ConvOk _ AddressPayable = TypeError ('Text "para address payable, use toPayable")
  ConvOk Bool Bool = ()
  ConvOk Address Address = ()
  ConvOk AddressPayable Address = ()
  ConvOk Address (Contract _) = ()
  ConvOk AddressPayable (Contract _) = ()
  ConvOk (Contract _) Address = ()
  ConvOk (Contract d) (Contract d) = ()
  ConvOk (UInt _) (UInt _) = ()
  ConvOk (SInt _) (SInt _) = ()
  ConvOk (UInt m) (SInt n) =
    Require (m == n) ('Text "uintM para intN muda o sinal e a largura; converta em dois passos")
  ConvOk (SInt m) (UInt n) =
    Require (m == n) ('Text "intM para uintN muda o sinal e a largura; converta em dois passos")
  ConvOk (BytesN _) (BytesN _) = ()
  ConvOk (UInt n) (BytesN m) = Require (n == 8 * m) ('Text "uintN para bytesM exige N = 8M")
  ConvOk (BytesN m) (UInt n) = Require (n == 8 * m) ('Text "bytesM para uintN exige N = 8M")
  ConvOk (UInt n) Address = Require (n == 160) ('Text "só uint160 converte para address")
  ConvOk Address (UInt n) = Require (n == 160) ('Text "address só converte para uint160")
  ConvOk (BytesN m) Address = Require (m == 20) ('Text "só bytes20 converte para address")
  ConvOk Address (BytesN m) = Require (m == 20) ('Text "address só converte para bytes20")
  ConvOk (UInt _) (EnumOf _) = ()
  ConvOk (EnumOf _) (UInt _) = ()
  ConvOk (EnumOf e) (EnumOf e) = ()
  ConvOk a b = TypeError ('Text "conversão não permitida de " ':<>: 'ShowType a
                          ':<>: 'Text " para " ':<>: 'ShowType b)

-- | Endereços, que têm saldo e são destino de chamadas de baixo nível.
type family AddressLike (t :: Type) :: Constraint where
  AddressLike Address = ()
  AddressLike AddressPayable = ()
  AddressLike t = TypeError ('Text "esperava address ou address payable, não " ':<>: 'ShowType t)

-- | @type(T).min@ e @type(T).max@: inteiros e enums.
type family MinMaxType (t :: Type) :: Constraint where
  MinMaxType (UInt _) = ()
  MinMaxType (SInt _) = ()
  MinMaxType (EnumOf _) = ()
  MinMaxType t = TypeError ('Text "type(T).min/max só para inteiros e enums, não " ':<>: 'ShowType t)

-- * Efeitos e lugares

-- | Permissões, da menor para a maior: expressão constante, @pure@, @view@ e
-- o que altera o estado.
data Perm = PConst | PPure | PView | PMut

-- | O efeito de uma expressão: a permissão que ela exige e se ela usa
-- @msg.value@. Expressões nunca alteram o estado (R-EFFECTS por construção).
data Eff = Eff Perm Bool

type ConstE = 'Eff 'PConst 'False
type PureE = 'Eff 'PPure 'False
type ViewE = 'Eff 'PView 'False
type ValueE = 'Eff 'PView 'True

-- | O efeito de um literal: constante, exceto @payable(address(z))@, que não é
-- uma expressão constante ([const_expr]).
type family LitEff (t :: Type) :: Eff where
  LitEff AddressPayable = PureE
  LitEff _ = ConstE

type family PermOfE (e :: Eff) :: Perm where
  PermOfE ('Eff p _) = p

type family MaxP (a :: Perm) (b :: Perm) :: Perm where
  MaxP 'PConst b = b
  MaxP a 'PConst = a
  MaxP 'PPure b = b
  MaxP a 'PPure = a
  MaxP 'PView b = b
  MaxP a 'PView = a
  MaxP 'PMut 'PMut = 'PMut

type family Join (a :: Eff) (b :: Eff) :: Eff where
  Join ('Eff p v) ('Eff q w) = 'Eff (MaxP p q) (v || w)

type family PermLe (a :: Perm) (b :: Perm) :: Bool where
  PermLe 'PConst _ = 'True
  PermLe 'PPure 'PConst = 'False
  PermLe 'PPure _ = 'True
  PermLe 'PView 'PView = 'True
  PermLe 'PView 'PMut = 'True
  PermLe 'PView _ = 'False
  PermLe 'PMut 'PMut = 'True
  PermLe 'PMut _ = 'False

-- | O que uma expressão denota: um valor ('R'), uma local, um lugar em
-- storage, um lugar em memória ou uma variável @immutable@. Só lugares são
-- alvos de atribuição ([lv_type]).
data Lv = R | LLocal | LStore | LMem | LImm

-- | O lugar de um elemento ou campo: o de uma base que é lugar depende de a
-- base estar em memória ([kind_of]).
type family PathL (l :: Lv) (t :: Type) :: Lv where
  PathL 'R _ = 'R
  PathL _ (Mem _) = 'LMem
  PathL _ _ = 'LStore

-- | O valor de um mapeamento é sempre um lugar em storage.
type family MapL (l :: Lv) :: Lv where
  MapL 'R = 'R
  MapL _ = 'LStore

-- | Acessar um componente em storage é @view@; em memória, não ([loc_mut]).
type family LocEff (t :: Type) :: Eff where
  LocEff (Mem _) = PureE
  LocEff _ = ViewE

-- * Contextos dos comandos

-- | O contexto de um comando: o contrato, a permissão, se @msg.value@ é
-- permitido, os tipos dos retornos, dentro de laço, dentro de @unchecked@ e no
-- corpo do construtor.
data SCtx = SCtx Type Perm Bool [Type] Bool Bool Bool

type family CtrS (s :: SCtx) :: Type where CtrS ('SCtx c _ _ _ _ _ _) = c
type family PermS (s :: SCtx) :: Perm where PermS ('SCtx _ p _ _ _ _ _) = p
type family ValS (s :: SCtx) :: Bool where ValS ('SCtx _ _ v _ _ _ _) = v
type family RetS (s :: SCtx) :: [Type] where RetS ('SCtx _ _ _ r _ _ _) = r
type family LoopS (s :: SCtx) :: Bool where LoopS ('SCtx _ _ _ _ l _ _) = l
type family UnckS (s :: SCtx) :: Bool where UnckS ('SCtx _ _ _ _ _ u _) = u
type family CtorS (s :: SCtx) :: Bool where CtorS ('SCtx _ _ _ _ _ _ k) = k

type family InLoop (s :: SCtx) :: SCtx where
  InLoop ('SCtx c p v r _ u k) = 'SCtx c p v r 'True u k

type family InUnck (s :: SCtx) :: SCtx where
  InUnck ('SCtx c p v r l _ k) = 'SCtx c p v r l 'True k

type family Require (b :: Bool) (msg :: ErrorMessage) :: Constraint where
  Require 'True _ = ()
  Require 'False msg = TypeError msg

type family PermName (p :: Perm) :: Symbol where
  PermName 'PConst = "constante"
  PermName 'PPure = "pure"
  PermName 'PView = "view"
  PermName 'PMut = "que altera o estado"

-- | Uma expressão de efeito @e@ cabe no contexto @s@.
type family EffOk (e :: Eff) (s :: SCtx) :: Constraint where
  EffOk ('Eff p v) s =
    ( Require (PermLe p (PermS s))
        ('Text "a expressão exige um contexto " ':<>: 'Text (PermName p)
         ':<>: 'Text ", mas o contexto é " ':<>: 'Text (PermName (PermS s)))
    , Require (Not v || ValS s)
        ('Text "msg.value só em funções payable, internas ou privadas, num construtor payable"
         ':<>: 'Text " ou num modificador que o permite") )

-- | Escrever no storage, emitir um evento ou fazer uma chamada que altera o
-- estado exige um contexto que altera o estado.
type WriteOk (s :: SCtx) =
  Require (PermLe 'PMut (PermS s))
    ('Text "alterar o estado exige uma função nonpayable ou payable, mas o contexto é "
     ':<>: 'Text (PermName (PermS s)))

type LoopOk (s :: SCtx) = Require (LoopS s) ('Text "break e continue só dentro de um laço")

type NotUnck (s :: SCtx) = Require (Not (UnckS s)) ('Text "unchecked dentro de unchecked")

-- * Funções

-- | Mutabilidade declarada de uma função.
data MutK = MPure | MView | MNonpayable | MPayable

data VisK = VPublic | VExternal | VInternal | VPrivate

-- | Singletons de visibilidade e mutabilidade.
data VisS (v :: VisK) where
  SPublic :: VisS 'VPublic
  SExternal :: VisS 'VExternal
  SInternal :: VisS 'VInternal
  SPrivate :: VisS 'VPrivate

data MutS (m :: MutK) where
  SPure :: MutS 'MPure
  SView :: MutS 'MView
  SNonpayable :: MutS 'MNonpayable
  SPayable :: MutS 'MPayable

visVal :: VisS v -> Visibility
visVal = \case
  SPublic -> Public
  SExternal -> External
  SInternal -> Internal
  SPrivate -> Private

mutVal :: MutS m -> Mutability
mutVal = \case
  SPure -> Pure
  SView -> View
  SNonpayable -> Nonpayable
  SPayable -> Payable

type family PermOf (m :: MutK) :: Perm where
  PermOf 'MPure = 'PPure
  PermOf 'MView = 'PView
  PermOf 'MNonpayable = 'PMut
  PermOf 'MPayable = 'PMut

-- | O efeito de uma chamada sem efeito colateral a uma função @pure@ ou
-- @view@ ([mut_of]).
type family FnEff (m :: MutK) :: Eff where
  FnEff 'MPure = PureE
  FnEff 'MView = ViewE
  FnEff m = TypeError ('Text "uma chamada a uma função que altera o estado não é uma expressão")

type family IsExternalVis (v :: VisK) :: Bool where
  IsExternalVis 'VPublic = 'True
  IsExternalVis 'VExternal = 'True
  IsExternalVis _ = 'False

type family IsPayable (m :: MutK) :: Bool where
  IsPayable 'MPayable = 'True
  IsPayable _ = 'False

-- | O contexto do corpo de uma função: a permissão da mutabilidade declarada,
-- e @msg.value@ nas funções internas e nas @payable@ (F-Fun, item 6).
type FnS (ctr :: Type) (v :: VisK) (m :: MutK) (rs :: [Type]) =
  'SCtx ctr (PermOf m) (Not (IsExternalVis v) || IsPayable m) rs 'False 'False 'False

-- | O contexto do corpo do construtor.
type CtorCtx (ctr :: Type) (pay :: Bool) = 'SCtx ctr 'PMut pay '[] 'False 'False 'True

-- | O contexto do corpo de um modificador ([kmod]): sem retornos e fora do
-- construtor.
type ModCtx (ctr :: Type) (p :: Perm) (v :: Bool) = 'SCtx ctr p v '[] 'False 'False 'False

-- | Só funções @public@ e @external@ são @payable@ ([type/internal-payable]).
type FnOk (v :: VisK) (m :: MutK) =
  Require (IsExternalVis v || Not (IsPayable m))
    ('Text "só funções public e external podem ser payable")

-- | A mutabilidade do chamado cabe no contexto.
type CallPermOk (m :: MutK) (s :: SCtx) =
  Require (PermLe (PermOf m) (PermS s))
    ('Text "a função chamada é mais permissiva (" ':<>: 'ShowType m
     ':<>: 'Text ") do que o contexto (" ':<>: 'Text (PermName (PermS s)) ':<>: 'Text ")")

-- | Uma chamada dentro de uma expressão não tem efeito: o chamado é @pure@ ou
-- @view@ ([fun_eff], R-EFFECTS por construção). As demais são comandos.
type NotEffectful (m :: MutK) =
  Require (PermLe (PermOf m) 'PView)
    ('Text "a função chamada altera o estado: chame-a como comando (call_ ou callAs)")

type NotExternal (v :: VisK) =
  Require (Not (v == 'VExternal)) ('Text "uma função external não é chamada internamente")

type PublicVis (v :: VisK) =
  Require (IsExternalVis v)
    ('Text "só funções public e external são chamadas externamente")

-- | Uma função com parâmetro em memória pode alterar o argumento: chamá-la é
-- um efeito ([fun_eff]).
type family NoMemParams (ps :: [Type]) :: Constraint where
  NoMemParams '[] = ()
  NoMemParams (Mem t ': _) =
    TypeError ('Text "a função tem um parâmetro em memória (" ':<>: 'ShowType (Mem t)
               ':<>: 'Text "): chame-a como comando (call_ ou callAs)")
  NoMemParams (_ ': ps) = NoMemParams ps

-- | Parâmetros de funções @public@/@external@ são tipos valor ou referências
-- em memória; os de funções internas também podem ser ponteiros de storage
-- ([param_ty_ok]).
type family ParamsOk (v :: VisK) (ps :: [Type]) :: Constraint where
  ParamsOk _ '[] = ()
  ParamsOk v (p ': ps) = (If (IsExternalVis v) (Decl0Ok p) (() :: Constraint), ParamsOk v ps)

-- | No máximo um retorno, tipo valor ou em memória ([ret_ty_ok]).
type family RetsOk (rs :: [Type]) :: Constraint where
  RetsOk '[] = ()
  RetsOk (r ': rs) = (Decl0Ok r, RetsOk rs)

-- | R-TUPLE-REF (F13b, ADR 0032): numa atribuição a partir de uma tupla, os
-- componentes são de tipos valor, sem @string@.
type family TupleComp (t :: Type) :: Constraint where
  TupleComp Str =
    TypeError ('Text "numa atribuição a partir de uma tupla, os componentes são de tipos valor, sem string"
               ':<>: 'Text " (R-TUPLE-REF)")
  TupleComp t =
    Require (IsValue t)
      ('Text "numa atribuição a partir de uma tupla, os componentes são de tipos valor, sem string"
       ':<>: 'Text " (R-TUPLE-REF): " ':<>: 'ShowType t)

type family TupleComps (ts :: [Type]) :: Constraint where
  TupleComps '[] = ()
  TupleComps (t ': ts) = (TupleComp t, TupleComps ts)

-- | Um modificador de permissão @p@ que usa @msg.value@ se @v@ cabe no
-- contexto da função.
type ModOk (p :: Perm) (v :: Bool) (s :: SCtx) =
  ( Require (PermLe p (PermS s))
      ('Text "o modificador exige um contexto " ':<>: 'Text (PermName p)
       ':<>: 'Text ", mas a função é " ':<>: 'Text (PermName (PermS s)))
  , Require (Not v || ValS s) ('Text "o modificador usa msg.value, e a função não permite") )

type family StaticMut (m :: MutK) :: Constraint where
  StaticMut 'MPure = ()
  StaticMut 'MView = ()
  StaticMut m = TypeError ('Text "uma chamada externa a uma função que altera o estado não é uma"
                           ':<>: 'Text " expressão: use ext_ ou extAs")

type family PayableMut (m :: MutK) :: Constraint where
  PayableMut 'MPayable = ()
  PayableMut m = TypeError ('Text "só funções payable recebem valor (a função é " ':<>: 'ShowType m
                            ':<>: 'Text ")")

-- * Eventos

type family UnIdx (t :: Type) :: Type where
  UnIdx (Indexed t) = t
  UnIdx t = t

type family UnIdxs (ts :: [Type]) :: [Type] where
  UnIdxs '[] = '[]
  UnIdxs (t ': ts) = UnIdx t ': UnIdxs ts

type family IsIndexed (t :: Type) :: Bool where
  IsIndexed (Indexed _) = 'True
  IsIndexed _ = 'False

type family IndexedCount (ts :: [Type]) :: Nat where
  IndexedCount '[] = 0
  IndexedCount (t ': ts) = If (IsIndexed t) 1 0 + IndexedCount ts

-- | Parâmetros de eventos: tipos valor ou referências sem mapeamento, sem o
-- marcador de memória, e no máximo três @indexed@ ([wt_event]).
type family EventParamsOk (ts :: [Type]) :: Constraint where
  EventParamsOk ts =
    ( Require (IndexedCount ts <=? 3) ('Text "um evento tem no máximo três parâmetros indexed")
    , ErrorParamsOk (UnIdxs ts) )

type family ErrorParamsOk (ts :: [Type]) :: Constraint where
  ErrorParamsOk '[] = ()
  ErrorParamsOk (t ': ts) =
    ( NotMem t
    , Require (IsValue t || Not (HasMap t))
        ('Text "parâmetro de evento ou erro com mapeamento: " ':<>: 'ShowType t)
    , Require (Not (IsIndexed t)) ('Text "Indexed só em parâmetros de evento")
    , ErrorParamsOk ts )

-- * Tuplas

-- | A tupla Haskell com um componente @f a@ para cada tipo da lista (um tipo:
-- o próprio componente; nenhum: @()@).
type family Tup (f :: Type -> Type) (as :: [Type]) :: Type where
  Tup f '[] = ()
  Tup f '[a] = f a
  Tup f '[a, b] = (f a, f b)
  Tup f '[a, b, c] = (f a, f b, f c)
  Tup f '[a, b, c, d] = (f a, f b, f c, f d)
  Tup f '[a, b, c, d, e] = (f a, f b, f c, f d, f e)
  Tup f '[a, b, c, d, e, g] = (f a, f b, f c, f d, f e, f g)

type family Len (as :: [k]) :: Nat where
  Len '[] = 0
  Len (_ ': as) = 1 + Len as
