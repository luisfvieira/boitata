-- | EDSL Haskell tipada para o MiniSol (F5, ADR 0020).
--
-- Um programa escrito com esta API que compila em Haskell se elabora e passa
-- no type checker extraído do Rocq: os tipos, as permissões (@pure@, @view@,
-- @payable@), a disciplina de efeitos, os lugares atribuíveis, os retornos e
-- o escopo das locais são conferidos pelo compilador Haskell. O que resta
-- (nomes de membros repetidos ou inválidos, literais fora da faixa, índices
-- literais fora do array, structs recursivas, contratos fora do programa) é
-- conferido na montagem ('program'). Handles, locais e comandos só são
-- criados pelos combinadores: os construtores ficam escondidos, e as classes
-- internas não são feitas para instâncias do usuário.
--
-- Os operadores aritméticos, de comparação e lógicos têm os nomes do
-- Prelude; esconda os do Prelude num módulo que usa a EDSL:
--
-- > import Prelude hiding ((+), (-), (*), (/), (**), (==), (/=), (<), (<=), (>), (>=), (&&), (||), not)
module SolPbt.EDSL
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
  , SolEnum (..)
  , Scope (..)
  , SolType
  , ValueType (toDval, fromDval)
    -- * Índices de tipo
  , Exp
  , Eff
  , Perm (..)
  , ConstE
  , PureE
  , ViewE
  , ValueE
  , LitEff
  , Join
  , Lv (..)
  , SCtx (..)
  , FnS
  , CtorCtx
  , ModCtx
  , MutK (..)
  , VisK (..)
  , VisS
  , MutS
    -- * Restrições (para assinaturas de funções auxiliares)
  , EffOk
  , PermLe
  , PermOf
  , IsPayable
  , MinMaxType
  , NoMemParams
  , WriteOk
  , AssignOk
  , Src
  , IntType
  , UIntType
  , SignedType
  , IntOrBytes
  , OrderedType
  , ConvOk
  , MemOk
  , Decl0Ok
  , WordType
  , MemOf
  , CtrS
  , Indexable
  , ArgsOf
  , ArgsEff
  , KeccakArgs
  , StructT
  , ArrayT
    -- * Literais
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
  , call
  , ext
    -- * Comandos
  , Code
  , local
  , local0
  , (.=)
  , (+=)
  , (-=)
  , (*=)
  , delete
  , push
  , push0
  , pop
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
  , Event
  , ErrorH
  , emit
  , revertWith
  , requireWith
    -- * Chamadas
  , Fn
  , fnName
  , call_
  , callAs
  , ext_
  , extV_
  , extAs
  , extVAs
    -- * Tuplas (F13b, ADR 0032)
  , callTup
  , extTup
  , Skip (..)
  , TupSrc
  , fromCall
  , fromExt
  , tupleOf
  , assignTup
  , TupleComps
  , CallValue (..)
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
  , try_
  , tryV_
    -- * Modificadores e corpos
  , Modifier
  , ModBody
  , around
  , before
  , after
  , ModUse
  , use
  , Body
  , ToBody
  , withMods
    -- * Contratos
  , ContractM
  , ContractDef
  , contractName
  , handles
  , contract
  , AnyContract
  , anyContract
  , Arg
  , arg
  , ParamSpec
  , public
  , external
  , internal
  , private
  , pureFn
  , view
  , nonpayable
  , payable
  , stateVar
  , stateVarInit
  , publicVar
  , constant
  , immutable
  , immutableInit
  , fn
  , ctor
  , ctorPayable
  , receive
  , fallback
  , event
  , customError
  , fileEvent
  , fileError
  , modifier
  , modifierV
  , IfaceM
  , interface
  , ifaceFn
    -- * Programa
  , program
  , compileProgram
  , elaborateProgram
  , newWorldEdsl
  ) where

import Prelude ()

import SolPbt.EDSL.Code
import SolPbt.EDSL.Decl
import SolPbt.EDSL.Exp
import SolPbt.EDSL.Run
import SolPbt.EDSL.Types
