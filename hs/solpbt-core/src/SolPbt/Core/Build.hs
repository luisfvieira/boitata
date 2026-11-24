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
  , uint256
  , uint8
  , uintN
  , intN
  , bytesN
    -- * Expressões
  , lit
  , hex
  , litBool
  , addressZero
  , var
  , st
  , (!)
  , sender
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
  , require
  , requireMsg
  , revertMsg
  , assert
    -- * Declarações
  , stateVar
  , fun
  , ctor
  , contract
    -- * Elaboração
  , elaborated
  ) where

import SolPbt.Core.Interp

uint256, uint8 :: Ty
uint256 = TUint 256
uint8 = TUint 8

-- | @uintN@, @intN@ e @bytesM@.
uintN, intN, bytesN :: Integer -> Ty
uintN = TUint
intN = TInt
bytesN = TBytes

-- | Literal decimal.
lit :: Integer -> Sexpr
lit = SxNum

-- | Literal hexadecimal com o número de dígitos dado: @hex 4 0x1234@ é
-- @0x1234@ (o número de dígitos decide se ele converte para @bytesM@).
hex :: Integer -> Integer -> Sexpr
hex d z = SxHex z d

litBool :: Bool -> Sexpr
litBool = SxBool

-- | @address(0)@.
addressZero :: Sexpr
addressZero = conv TAddress (lit 0)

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
conv :: Ty -> Sexpr -> Sexpr
conv = SxConv

-- | @c ? a : b@.
cond :: Sexpr -> Sexpr -> Sexpr -> Sexpr
cond = SxCond

-- | @type(T).min@ e @type(T).max@.
typeMin, typeMax :: Ty -> Sexpr
typeMin = SxMin
typeMax = SxMax

decl :: Ty -> String -> Sexpr -> Sstmt
decl t x e = SsDecl t x (Just e)

decl0 :: Ty -> String -> Sstmt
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

require :: Sexpr -> Sstmt
require c = SsRequire c MNone

requireMsg :: Sexpr -> String -> Sstmt
requireMsg c m = SsRequire c (MStr m)

revertMsg :: String -> Sstmt
revertMsg = SsRevert . MStr

assert :: Sexpr -> Sstmt
assert = SsAssert

stateVar :: Visibility -> Ty -> String -> Maybe Sexpr -> Svar_decl
stateVar vis t x = MkSVar x t vis

-- | @fun nome parâmetros retornos visibilidade mutabilidade corpo@. Um retorno
-- sem nome usa o nome vazio.
fun :: String -> [(String, Ty)] -> [(String, Ty)] -> Visibility -> Mutability -> [Sstmt]
    -> Sfun_decl
fun = MkSFun

ctor :: [(String, Ty)] -> [Sstmt] -> Sctor_decl
ctor = MkSCtor

contract :: String -> [Svar_decl] -> [Sfun_decl] -> Maybe Sctor_decl -> Scontract
contract = MkSContract

-- | A elaboração de um contrato escrito com estes construtores. Erro se ele
-- não se elabora (o type checker ainda decide se a forma anotada é bem
-- tipada, em 'SolPbt.Core.World.newWorld').
elaborated :: Scontract -> Contract
elaborated c = case elabContract c of
  Just c' -> c'
  Nothing -> error ("elaborated: o contrato " <> name <> " não se elabora")
  where
    MkSContract name _ _ _ = c
