-- | Construtores para escrever programas MiniSol na sintaxe concreta
-- (@coq/Surface.v@), até existirem o parser (F7) e a EDSL tipada (F5).
--
-- Não fazem nenhuma verificação. A elaboração extraída do Rocq (ADR 0010)
-- calcula os tipos dos literais e o tipo comum das operações, insere as
-- conversões implícitas e resolve os nomes; o type checker decide o resto.
-- Para a sintaxe anotada, veja "SolPbt.Core.Build.Annotated".
module SolPbt.Core.Build
  ( -- * Tipos
    Visibility (..)
  , Mutability (..)
  , Sty
  , uint256
  , uint8
  , uintN
  , intN
  , bytesN
  , boolT
  , addressT
  , addressPayable
  , stringT
  , mapping
  , arrayOf
  , arrayLen
  , dynArray
  , named
  , memory
    -- * Expressões
  , lit
  , hex
  , litBool
  , litStr
  , addressZero
  , var
  , st
  , (!)
  , sender
  , msgValue
  , self
  , payableE
  , balanceE
  , keccakE
  , keccakPackedE
  , thisE
  , extCall
  , extCallV
  , timestamp
  , blockNumber
  , callE
  , add
  , sub
  , mul
  , divE
  , modE
  , pow
  , shl
  , shr
  , bitAnd
  , bitOr
  , bitXor
  , eq
  , ne
  , lt
  , le
  , gt
  , ge
  , notE
  , andE
  , orE
  , neg
  , bitNot
  , conv
  , cond
  , typeMin
  , typeMax
  , field
  , enumVal
  , lengthE
  , new
  , structE
    -- * Comandos
  , decl
  , decl0
  , (=:)
  , (+=:)
  , (-=:)
  , opAssign
  , callS
  , ifS
  , ifThen
  , while
  , unchecked
  , ret
  , ret0
  , retTup
  , declTup
  , assignTup
  , tupCall
  , tupList
  , require
  , requireMsg
  , requireMsgE
  , revertMsg
  , revertMsgE
  , revert0
  , emit
  , revertE
  , requireE
  , assert
  , delete
  , push
  , push0
  , pop
  , extS
  , extSV
  , Ltarget (..)
  , lowCall
  , tryCall
  , Catch (..)
  , noCatch
    -- * Declarações
  , stateVar
  , constant
  , immutable
  , fun
  , ctor
  , contract
  , contractT
  , interface
  , interfaceT
  , fileProgram
  , qualified
  , extFun
  , withReceive
  , withFallback
  , struct
  , enum
  , event
  , customError
  , withEvents
    -- * Modificadores
  , modifier
  , placeholder
  , withModifiers
  , mods
  , ctorMods
    -- * Ether
  , payableCtor
    -- * Elaboração
  , elaborated
  ) where

import SolPbt.Core.Interp

uint256, uint8, boolT, addressT :: Sty
uint256 = SyUint 256
uint8 = SyUint 8
boolT = SyBool
addressT = SyAddress

-- | @address payable@ (ADR 0017).
addressPayable :: Sty
addressPayable = SyAddrPay

-- | @string@ (ADR 0031): numa local, num parâmetro ou num retorno, use
-- @memory stringT@ (@string memory@).
stringT :: Sty
stringT = SyString

-- | @uintN@, @intN@ e @bytesM@.
uintN, intN, bytesN :: Integer -> Sty
uintN = SyUint
intN = SyInt
bytesN = SyBytes

-- | @mapping(K => V)@, @T[n]@ e @T[]@.
mapping :: Sty -> Sty -> Sty
mapping = SyMapping

arrayOf :: Sty -> Integer -> Sty
arrayOf = SyArray

dynArray :: Sty -> Sty
dynArray = SyDArray

-- | Uma struct ou um enum declarado no contrato ('contractT').
named :: String -> Sty
named = SyNamed

-- | @T[l]@ com o tamanho dado por uma expressão constante (F13d): literais,
-- constantes e operadores ('Slen').
arrayLen :: Sty -> Slen -> Sty
arrayLen = SyArrayC

-- | @T memory@: uma local, um parâmetro ou um retorno em memória. Um tipo
-- referência sem 'memory' é um ponteiro de storage.
memory :: Sty -> Sty
memory = SyMem

-- | Literal decimal.
lit :: Integer -> Sexpr
lit = SxNum

-- | Um literal de string: os bytes (um 'Char' por byte; texto ASCII como
-- está).
litStr :: String -> Sexpr
litStr = SxStr

-- | Literal hexadecimal com o número de dígitos dado: @hex 4 0x1234@ é
-- @0x1234@ (o número de dígitos decide se ele converte para @bytesM@).
hex :: Integer -> Integer -> Sexpr
hex d z = SxHex z d

litBool :: Bool -> Sexpr
litBool = SxBool

-- | @address(0)@.
addressZero :: Sexpr
addressZero = conv addressT (lit 0)

-- | Um nome: variável local, parâmetro ou variável de estado (a elaboração
-- resolve). 'st' é o mesmo construtor, para destacar variáveis de estado.
var, st :: String -> Sexpr
var = SxName
st = SxName

-- | Indexação: @m ! k@ é @m[k]@ (mapeamento ou @bytesM@).
(!) :: Sexpr -> Sexpr -> Sexpr
(!) = SxIndex
infixl 9 !

sender, timestamp, blockNumber :: Sexpr
sender = SxEnv EvSender

-- | @msg.value@ e @address(this)@ (ADR 0017).
msgValue, self :: Sexpr
msgValue = SxEnv EvValue
self = SxEnv EvThis

-- | @this@, de tipo @contract C@ (ADR 0018); @address(this)@ é 'self'.
thisE :: Sexpr
thisE = SxThis

-- | Chamada externa @e.f(args)@ e com valor, @e.f{value: v}(args)@. O alvo
-- tem tipo de contrato ou de interface (@named "D"@).
extCall :: Sexpr -> String -> [Sexpr] -> Sexpr
extCall e f = SxExt e f Nothing

extCallV :: Sexpr -> String -> Sexpr -> [Sexpr] -> Sexpr
extCallV e f v = SxExt e f (Just v)

-- | @payable(e)@ e @e.balance@.
payableE, balanceE :: Sexpr -> Sexpr
payableE = SxPayable
balanceE = SxBalance

-- | @keccak256(abi.encode(...))@ e @keccak256(abi.encodePacked(...))@ (ADR 0026).
keccakE, keccakPackedE :: [Sexpr] -> Sexpr
keccakE = SxKeccak False
keccakPackedE = SxKeccak True

timestamp = SxEnv EvTimestamp
blockNumber = SxEnv EvNumber

callE :: String -> [Sexpr] -> Sexpr
callE = SxCall

add, sub, mul, divE, modE, pow, shl, shr, bitAnd, bitOr, bitXor :: Sexpr -> Sexpr -> Sexpr
add = SxBin BAdd
sub = SxBin BSub
mul = SxBin BMul
divE = SxBin BDiv
modE = SxBin BMod
pow = SxBin BExp
shl = SxBin BShl
shr = SxBin BShr
bitAnd = SxBin BBitAnd
bitOr = SxBin BBitOr
bitXor = SxBin BBitXor

eq, ne, lt, le, gt, ge :: Sexpr -> Sexpr -> Sexpr
eq = SxBin BEq
ne = SxBin BNe
lt = SxBin BLt
le = SxBin BLe
gt = SxBin BGt
ge = SxBin BGe

notE, neg, bitNot :: Sexpr -> Sexpr
notE = SxUn UNot
neg = SxUn UNeg
bitNot = SxUn UBitNot

andE, orE :: Sexpr -> Sexpr -> Sexpr
andE = SxAnd
orE = SxOr

-- | Conversão explícita @T(e)@.
conv :: Sty -> Sexpr -> Sexpr
conv = SxConv

-- | @c ? a : b@.
cond :: Sexpr -> Sexpr -> Sexpr -> Sexpr
cond = SxCond

-- | @type(T).min@ e @type(T).max@.
typeMin, typeMax :: Sty -> Sexpr
typeMin = SxMin
typeMax = SxMax

-- | @e.fl@.
field :: Sexpr -> String -> Sexpr
field = SxField

-- | @E.V@.
enumVal :: String -> String -> Sexpr
enumVal = SxEnumVal

-- | @e.length@ de um array.
lengthE :: Sexpr -> Sexpr
lengthE = SxLength

-- | @new T[](e)@: um array em memória com @e@ elementos zerados.
new :: Sty -> Sexpr -> Sexpr
new = SxNew

-- | O construtor de struct @S(e1, ..., en)@.
structE :: String -> [Sexpr] -> Sexpr
structE = SxCall

decl :: Sty -> String -> Sexpr -> Sstmt
decl t x e = SsDecl t x (Just e)

decl0 :: Sty -> String -> Sstmt
decl0 t x = SsDecl t x Nothing

-- | Atribuição.
(=:) :: Sexpr -> Sexpr -> Sstmt
(=:) = SsAssign
infix 1 =:

-- | @lv += e@ e @lv -= e@.
(+=:), (-=:) :: Sexpr -> Sexpr -> Sstmt
(+=:) = SsOpAssign BAdd
(-=:) = SsOpAssign BSub
infix 1 +=:, -=:

-- | @lv op= e@.
opAssign :: Binop -> Sexpr -> Sexpr -> Sstmt
opAssign = SsOpAssign

callS :: String -> [Sexpr] -> Sstmt
callS = SsCall

ifS :: Sexpr -> [Sstmt] -> [Sstmt] -> Sstmt
ifS c a b = SsIf c (SsBlock a) (SsBlock b)

ifThen :: Sexpr -> [Sstmt] -> Sstmt
ifThen c a = ifS c a []

while :: Sexpr -> [Sstmt] -> Sstmt
while c b = SsWhile c (SsBlock b)

unchecked :: [Sstmt] -> Sstmt
unchecked = SsUnchecked

ret :: Sexpr -> Sstmt
ret = SsReturn . Just

ret0 :: Sstmt
ret0 = SsReturn Nothing

-- | @return (e1, ..., en);@ (F13b, ADR 0032).
retTup :: [Sexpr] -> Sstmt
retTup = SsReturnTup

-- | @(T1 x1, , T3 x3) = src;@: 'Nothing' é um componente omitido.
declTup :: [Maybe (String, Sty)] -> Stup -> Sstmt
declTup = SsDeclTup

-- | @(x1, , x3) = src;@
assignTup :: [Maybe String] -> Stup -> Sstmt
assignTup = SsAssignTup

-- | O lado direito de uma desestruturação: uma chamada com vários retornos ou
-- uma tupla.
tupCall :: Sexpr -> Stup
tupCall = TuCall

tupList :: [Sexpr] -> Stup
tupList = TuList

require :: Sexpr -> Sstmt
require c = SsRequire c Nothing

-- | @require(c, "m")@; a mensagem é a sequência de bytes (um 'Char' por byte).
requireMsg :: Sexpr -> String -> Sstmt
requireMsg c m = SsRequire c (Just (SxStr m))

revertMsg :: String -> Sstmt
revertMsg = SsRevert . Just . SxStr

-- | @require(c, m)@ e @revert(m)@ com uma mensagem @string@ qualquer.
requireMsgE :: Sexpr -> Sexpr -> Sstmt
requireMsgE c m = SsRequire c (Just m)

revertMsgE :: Sexpr -> Sstmt
revertMsgE = SsRevert . Just

-- | @revert()@, sem dados.
revert0 :: Sstmt
revert0 = SsRevert Nothing

-- | @emit E(args)@.
emit :: String -> [Sexpr] -> Sstmt
emit = SsEmit

-- | @revert E(args)@, com @E@ um erro customizado.
revertE :: String -> [Sexpr] -> Sstmt
revertE = SsRevertErr

-- | @require(c, E(args))@: os argumentos são avaliados mesmo quando @c@ vale.
requireE :: Sexpr -> String -> [Sexpr] -> Sstmt
requireE = SsRequireErr

assert :: Sexpr -> Sstmt
assert = SsAssert

-- | @delete lv@, @lv.push(e)@, @lv.push()@ e @lv.pop()@.
delete :: Sexpr -> Sstmt
delete = SsDelete

push :: Sexpr -> Sexpr -> Sstmt
push lv e = SsPush lv (Just e)

push0 :: Sexpr -> Sstmt
push0 lv = SsPush lv Nothing

pop :: Sexpr -> Sstmt
pop = SsPop

-- | Chamada de baixo nível @ea.call{value: v}("")@ (ADR 0019), com o resultado
-- descartado ('LtNone'), numa local nova (@(bool ok, ) = ...@, 'LtDecl') ou
-- numa local existente ('LtSet').
lowCall :: Ltarget -> Sexpr -> Maybe Sexpr -> Sstmt
lowCall = SsLow

-- | As cláusulas de um @try@: @catch Error(string memory x)@ e @catch Panic(uint256
-- x)@ (nomes opcionais) e @catch@.
data Catch = Catch
  { catchError :: Maybe (Maybe String, [Sstmt])
  , catchPanic :: Maybe (Maybe String, [Sstmt])
  , catchAll :: Maybe [Sstmt]
  }

noCatch :: Catch
noCatch = Catch Nothing Nothing Nothing

-- | @try e.f{value: v}(args) returns (T1 x1, ...) { corpo } catch ...@ (ADR 0019).
tryCall :: Sexpr -> String -> Maybe Sexpr -> [Sexpr] -> [(Maybe String, Sty)] -> [Sstmt]
        -> Catch -> Sstmt
tryCall e f v args rets body (Catch ce cp ca) = SsTry e f v args rets body ce cp ca

-- | Chamada externa como comando (os retornos são descartados).
extS :: Sexpr -> String -> [Sexpr] -> Sstmt
extS e f = SsExt e f Nothing

extSV :: Sexpr -> String -> Sexpr -> [Sexpr] -> Sstmt
extSV e f v = SsExt e f (Just v)

stateVar :: Visibility -> Sty -> String -> Maybe Sexpr -> Svar_decl
stateVar vis t x i = MkSVar x t vis i VkVar

-- | @T constant x = e@: o inicializador é obrigatório (ADR 0015).
constant :: Visibility -> Sty -> String -> Sexpr -> Svar_decl
constant vis t x e = MkSVar x t vis (Just e) VkConst

-- | @T immutable x [= e]@: atribuível só no corpo do construtor.
immutable :: Visibility -> Sty -> String -> Maybe Sexpr -> Svar_decl
immutable vis t x i = MkSVar x t vis i VkImmut

-- | @fun nome parâmetros retornos visibilidade mutabilidade corpo@. Um retorno
-- sem nome usa o nome vazio.
fun :: String -> [(String, Sty)] -> [(String, Sty)] -> Visibility -> Mutability -> [Sstmt]
    -> Sfun_decl
fun n ps rs vis m body = MkSFun n ps rs vis m body []

ctor :: [(String, Sty)] -> [Sstmt] -> Sctor_decl
ctor ps body = MkSCtor ps body [] False

-- | Torna o construtor @payable@.
payableCtor :: Sctor_decl -> Sctor_decl
payableCtor (MkSCtor ps body is _) = MkSCtor ps body is True

-- | Contrato sem declarações de tipos, eventos, erros nem modificadores.
contract :: String -> [Svar_decl] -> [Sfun_decl] -> Maybe Sctor_decl -> Scontract
contract n vs fs k = MkSContract n [] [] vs fs k [] [] [] False Nothing Nothing

-- | Contrato com structs e enums.
contractT :: String -> [Sstruct_decl] -> [Senum_decl] -> [Svar_decl] -> [Sfun_decl]
          -> Maybe Sctor_decl -> Scontract
contractT n ss es vs fs k = MkSContract n ss es vs fs k [] [] [] False Nothing Nothing

-- | @interface I { function f(...) external ...; ... }@ (ADR 0018).
interface :: String -> [Sfun_decl] -> Scontract
interface n fs = MkSContract n [] [] [] fs Nothing [] [] [] True Nothing Nothing

-- | Interface com structs e enums (F13c, ADR 0033); eventos e erros vêm de
-- 'withEvents'.
interfaceT :: String -> [Sstruct_decl] -> [Senum_decl] -> [Sfun_decl] -> Scontract
interfaceT n ss es fs = MkSContract n ss es [] fs Nothing [] [] [] True Nothing Nothing

-- | Um programa com structs, enums, eventos e erros de nível de arquivo
-- (F13c, ADR 0033).
fileProgram :: [Sstruct_decl] -> [Senum_decl] -> [Sevent_decl] -> [Serror_decl] -> [Scontract] -> Sprogram
fileProgram = MkSProgram

-- | O nome qualificado @D.T@ (F13c): um identificador com ponto, que serve
-- em 'named', 'enumVal', 'structE', 'emit', 'revertE' e 'requireE'.
qualified :: String -> String -> String
qualified d x = d <> "." <> x

-- | @receive() external payable { corpo }@ (ADR 0019).
withReceive :: [Sstmt] -> Scontract -> Scontract
withReceive body (MkSContract n ss es vs fs k evs ers ms i _ fb) =
  MkSContract n ss es vs fs k evs ers ms i (Just (MkSFun "receive" [] [] External Payable body [])) fb

-- | @fallback() external [payable] { corpo }@.
withFallback :: Bool -> [Sstmt] -> Scontract -> Scontract
withFallback p body (MkSContract n ss es vs fs k evs ers ms i rv _) =
  MkSContract n ss es vs fs k evs ers ms i rv
    (Just (MkSFun "fallback" [] [] External (if p then Payable else Nonpayable) body []))

-- | Assinatura de função de interface: @external@, sem corpo.
extFun :: String -> [(String, Sty)] -> [(String, Sty)] -> Mutability -> Sfun_decl
extFun n ps rs m = MkSFun n ps rs External m [] []

-- | Acrescenta eventos e erros customizados a um contrato.
withEvents :: [Sevent_decl] -> [Serror_decl] -> Scontract -> Scontract
withEvents evs ers (MkSContract n ss es vs fs k evs0 ers0 ms i rv fb) =
  MkSContract n ss es vs fs k (evs0 <> evs) (ers0 <> ers) ms i rv fb

-- | @modifier m(T1 q1, ...) { corpo }@: o corpo tem exatamente um
-- 'placeholder' (ADR 0016).
modifier :: String -> [(String, Sty)] -> [Sstmt] -> Smod_decl
modifier = MkSMod

-- | O @_@ de um modificador.
placeholder :: Sstmt
placeholder = SsPlaceholder

-- | Acrescenta declarações de modificadores a um contrato.
withModifiers :: [Smod_decl] -> Scontract -> Scontract
withModifiers ms (MkSContract n ss es vs fs k evs ers ms0 i rv fb) =
  MkSContract n ss es vs fs k evs ers (ms0 <> ms) i rv fb

-- | Aplica modificadores a uma função, na ordem dada: @mods [("m", [args])] f@.
mods :: [(String, [Sexpr])] -> Sfun_decl -> Sfun_decl
mods is (MkSFun n ps rs vis m body is0) = MkSFun n ps rs vis m body (is0 <> is)

-- | Aplica modificadores ao construtor.
ctorMods :: [(String, [Sexpr])] -> Sctor_decl -> Sctor_decl
ctorMods is (MkSCtor ps body is0 p) = MkSCtor ps body (is0 <> is) p

-- | @event E(T1 [indexed], ...)@: cada parâmetro com o tipo e a marca
-- @indexed@. Parâmetros não indicam localização (tipos referência são
-- tratados como memória).
event :: String -> [(Sty, Bool)] -> Sevent_decl
event = MkSEvent

-- | @error E(T1, ...)@.
customError :: String -> [Sty] -> Serror_decl
customError = MkSError

-- | @struct S { T1 f1; ... }@ e @enum E { V1, ... }@.
struct :: String -> [(String, Sty)] -> Sstruct_decl
struct = MkSStruct

enum :: String -> [String] -> Senum_decl
enum = MkSEnum

-- | A elaboração de um contrato escrito com estes construtores. Erro se ele
-- não se elabora (o type checker ainda decide se a forma anotada é bem
-- tipada, em 'SolPbt.Core.World.newWorld').
elaborated :: Scontract -> Contract
elaborated c = case elabContract c of
  Just c' -> c'
  Nothing -> error ("elaborated: contract " <> name <> " does not elaborate")
  where
    MkSContract name _ _ _ _ _ _ _ _ _ _ _ = c
