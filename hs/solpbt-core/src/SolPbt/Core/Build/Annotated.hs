-- | Construtores da sintaxe anotada do núcleo, para escrever à mão os resultados
-- esperados da elaboração nos testes (ADR 0010). Não fazem nenhuma
-- verificação: o type checker extraído ('SolPbt.Core.World.newWorld') decide.
module SolPbt.Core.Build.Annotated
  ( -- * Tipos
    Visibility (..)
  , uint256
  , uint8
  , uintN
  , intN
  , bytesN
    -- * Expressões
  , lit
  , litT
  , litBool
  , litAddr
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
  , unchecked'
  , eq
  , ne
  , lt
  , le
  , gt
  , ge
  , notE
  , andE
  , orE
    -- * Operadores com tipo anotado (F3b)
  , binT
  , neg
  , bitNot
  , conv
  , byteAt
  , cond
    -- * Comandos
  , decl
  , decl0
  , (=:)
  , (+=:)
  , (-=:)
  , callS
  , ifS
  , ifThen
  , while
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

-- | Literal @uint256@.
lit :: Integer -> Expr
lit = ELit uint256 . VInt

-- | Literal de um tipo inteiro ou @bytesM@ qualquer, já calculado.
litT :: Ty -> Integer -> Expr
litT t = ELit t . VInt

litBool :: Bool -> Expr
litBool = ELit TBool . VBool

litAddr :: Integer -> Expr
litAddr = ELit TAddress . VInt

-- | @address(0)@ já elaborado.
addressZero :: Expr
addressZero = litAddr 0

var, st :: String -> Expr
var = EVar
st = EState

-- | Indexação de mapeamento: @m ! k@ é @m[k]@.
(!) :: Expr -> Expr -> Expr
(!) = EIndex
infixl 9 !

sender, timestamp, blockNumber :: Expr
sender = EEnv EvSender
timestamp = EEnv EvTimestamp
blockNumber = EEnv EvNumber

callE :: String -> [Expr] -> Expr
callE = ECall

-- | Aritmética @uint256@ checked (fora de @unchecked@).
add, sub, mul, divE, modE :: Expr -> Expr -> Expr
add = EBin BAdd uint256 Chk
sub = EBin BSub uint256 Chk
mul = EBin BMul uint256 Chk
divE = EBin BDiv uint256 Chk
modE = EBin BMod uint256 Chk

-- | Troca o modo de todas as operações da expressão para 'Wrap', como a
-- elaboração faz dentro de @unchecked { ... }@.
unchecked' :: Expr -> Expr
unchecked' e = case e of
  EBin op t _ a b -> EBin op t Wrap (unchecked' a) (unchecked' b)
  EUn op t _ a -> EUn op t Wrap (unchecked' a)
  EConv t1 t2 a -> EConv t1 t2 (unchecked' a)
  EByteAt m a b -> EByteAt m (unchecked' a) (unchecked' b)
  ECond a b c -> ECond (unchecked' a) (unchecked' b) (unchecked' c)
  EAnd a b -> EAnd (unchecked' a) (unchecked' b)
  EOr a b -> EOr (unchecked' a) (unchecked' b)
  EIndex a b -> EIndex (unchecked' a) (unchecked' b)
  ECall f as -> ECall f (map unchecked' as)
  _ -> e

-- | Comparações; o primeiro argumento é o tipo dos operandos.
eq, ne, lt, le, gt, ge :: Ty -> Expr -> Expr -> Expr
eq t = EBin BEq t Chk
ne t = EBin BNe t Chk
lt t = EBin BLt t Chk
le t = EBin BLe t Chk
gt t = EBin BGt t Chk
ge t = EBin BGe t Chk

notE :: Expr -> Expr
notE = EUn UNot TBool Chk

-- | Operação binária checked com o tipo anotado: o tipo comum dos operandos, ou o
-- tipo da base em 'BExp', 'BShl' e 'BShr'.
binT :: Binop -> Ty -> Expr -> Expr -> Expr
binT op t = EBin op t Chk

-- | @-e@ (só @intN@) e @~e@, com o tipo do operando.
neg, bitNot :: Ty -> Expr -> Expr
neg t = EUn UNeg t Chk
bitNot t = EUn UBitNot t Chk

-- | @conv t1 t2 e@: @e : t1@ convertido para @t2@ (explícita ou implícita).
conv :: Ty -> Ty -> Expr -> Expr
conv = EConv

-- | @byteAt m e i@: o byte @i@ de @e : bytesM@; o índice tem tipo @uint256@.
byteAt :: Integer -> Expr -> Expr -> Expr
byteAt = EByteAt

-- | @c ? a : b@.
cond :: Expr -> Expr -> Expr -> Expr
cond = ECond

andE, orE :: Expr -> Expr -> Expr
andE = EAnd
orE = EOr

decl :: Ty -> String -> Expr -> Stmt
decl t x e = SDecl t x (Just e)

decl0 :: Ty -> String -> Stmt
decl0 t x = SDecl t x Nothing

-- | Atribuição.
(=:) :: Expr -> Expr -> Stmt
(=:) = SAssign
infix 1 =:

-- | @lv += e@ e @lv -= e@ elaborados: a operação anotada de @lv op e@ num
-- 'SOpAssign', que avalia @e@ antes do lugar (ADR 0027).
(+=:), (-=:) :: Expr -> Expr -> Stmt
lv +=: e = SOpAssign BAdd uint256 Chk lv e
lv -=: e = SOpAssign BSub uint256 Chk lv e
infix 1 +=:, -=:

callS :: String -> [Expr] -> Stmt
callS f args = SCall f args []

ifS :: Expr -> [Stmt] -> [Stmt] -> Stmt
ifS c a b = SIf c (SBlock a) (SBlock b)

ifThen :: Expr -> [Stmt] -> Stmt
ifThen c a = ifS c a []

while :: Expr -> [Stmt] -> Stmt
while c b = SWhile c (SBlock b)

ret :: Expr -> Stmt
ret = SReturn . Just

ret0 :: Stmt
ret0 = SReturn Nothing

require :: Expr -> Stmt
require c = SRequire c Nothing

-- | @require(c, "m")@; a mensagem é a sequência de bytes (um 'Char' por byte).
requireMsg :: Expr -> String -> Stmt
requireMsg c m = SRequire c (Just (ELit TString (VStr m)))

revertMsg :: String -> Stmt
revertMsg m = SRevert (Just (ELit TString (VStr m)))

assert :: Expr -> Stmt
assert = SAssert

stateVar :: Visibility -> Ty -> String -> Maybe Expr -> Var_decl
stateVar vis t x i = MkVar x t vis i False

-- | @fun nome parâmetros retornos visibilidade mutabilidade corpo@.
fun :: String -> [(String, Ty)] -> [(String, Ty)] -> Visibility -> Mutability -> [Stmt]
    -> Fun_decl
fun = MkFun

ctor :: [(String, Ty)] -> [Stmt] -> Ctor_decl
ctor ps body = MkCtor ps body False

-- | Contrato sem eventos nem erros.
contract :: String -> [Var_decl] -> [Fun_decl] -> Maybe Ctor_decl -> Contract
contract n vs fs k = MkContract n vs fs k [] [] Nothing Nothing
