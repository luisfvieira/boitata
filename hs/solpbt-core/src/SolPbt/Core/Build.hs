-- | Construtores para escrever à mão programas na sintaxe anotada do núcleo,
-- até existirem o parser (F7) e a EDSL tipada (F5). Não fazem nenhuma
-- verificação: o type checker extraído ('SolPbt.Core.World.newWorld') decide.
module SolPbt.Core.Build
  ( -- * Tipos
    Visibility (..)
  , uint256
  , uint8
    -- * Expressões
  , lit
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

-- | Literal @uint256@.
lit :: Integer -> Expr
lit = ELit uint256 . VInt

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
  EUn op a -> EUn op (unchecked' a)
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
notE = EUn UNot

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

-- | @lv += e@ e @lv -= e@ elaborados (@lv := lv op e@, seção "Elaboração").
(+=:), (-=:) :: Expr -> Expr -> Stmt
lv +=: e = SAssign lv (add lv e)
lv -=: e = SAssign lv (sub lv e)
infix 1 +=:, -=:

callS :: String -> [Expr] -> Stmt
callS = SCall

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
require c = SRequire c MNone

requireMsg :: Expr -> String -> Stmt
requireMsg c m = SRequire c (MStr m)

revertMsg :: String -> Stmt
revertMsg = SRevert . MStr

assert :: Expr -> Stmt
assert = SAssert

stateVar :: Visibility -> Ty -> String -> Maybe Expr -> Var_decl
stateVar vis t x = MkVar x t vis

-- | @fun nome parâmetros retornos visibilidade mutabilidade corpo@.
fun :: String -> [(String, Ty)] -> [(String, Ty)] -> Visibility -> Mutability -> [Stmt]
    -> Fun_decl
fun = MkFun

ctor :: [(String, Ty)] -> [Stmt] -> Ctor_decl
ctor = MkCtor

contract :: String -> [Var_decl] -> [Fun_decl] -> Maybe Ctor_decl -> Contract
contract = MkContract
