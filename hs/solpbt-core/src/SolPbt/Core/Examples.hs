-- | Programas de exemplo na sintaxe anotada, escritos à mão até existir o
-- parser (F7). Cada um corresponde a um arquivo de @examples/@ conferido
-- contra o solc pelo @scripts/check-corpus.py@.
module SolPbt.Core.Examples
  ( myTokenM1
  , uint256
  , addressZero
  ) where

import SolPbt.Core.Interp

uint256 :: Ty
uint256 = TUint 256

addressZero :: Expr
addressZero = ELit TAddress (VInt 0)

-- Abreviações para a forma anotada (fora de @unchecked@: modo Chk).
var, st :: String -> Expr
var = EVar
st = EState

add, sub :: Expr -> Expr -> Expr
add = EBin BAdd uint256 Chk
sub = EBin BSub uint256 Chk

ge :: Expr -> Expr -> Expr
ge = EBin BGe uint256 Chk

neAddr, eqAddr :: Expr -> Expr -> Expr
neAddr = EBin BNe TAddress Chk
eqAddr = EBin BEq TAddress Chk

sender :: Expr
sender = EEnv EvSender

true :: Expr
true = ELit TBool (VBool True)

requireMsg :: Expr -> String -> Stmt
requireMsg c m = SRequire c (MStr m)

-- | @examples/MyTokenM1.sol@. O @+=@ aparece elaborado (@x := x + e@).
myTokenM1 :: Contract
myTokenM1 = MkContract "MyTokenM1" vars funs (Just ctor)
  where
    mapAddrUint = TMapping TAddress uint256
    vars =
      [ MkVar "totalSupply" uint256 Public Nothing
      , MkVar "minter" TAddress Public Nothing
      , MkVar "balanceOf" mapAddrUint Public Nothing
      , MkVar "allowance" (TMapping TAddress mapAddrUint) Public Nothing
      ]
    ctor = MkCtor [("initialSupply", uint256)]
      [ SAssign (st "minter") sender
      , SCall "_mint" [sender, var "initialSupply"]
      ]
    balanceOf k = EIndex (st "balanceOf") k
    allowance a b = EIndex (EIndex (st "allowance") a) b
    okRet = [("ok", TBool)]
    funs =
      [ MkFun "transfer" [("to", TAddress), ("value", uint256)] okRet Public Nonpayable
          [ SCall "_transfer" [sender, var "to", var "value"]
          , SReturn (Just true)
          ]
      , MkFun "approve" [("spender", TAddress), ("value", uint256)] okRet Public Nonpayable
          [ requireMsg (neAddr (var "spender") addressZero) "zero address"
          , SAssign (allowance sender (var "spender")) (var "value")
          , SReturn (Just true)
          ]
      , MkFun "transferFrom" [("from", TAddress), ("to", TAddress), ("value", uint256)]
          okRet Public Nonpayable
          [ SDecl uint256 "allowed" (Just (allowance (var "from") sender))
          , requireMsg (ge (var "allowed") (var "value")) "insufficient allowance"
          , SAssign (allowance (var "from") sender) (sub (var "allowed") (var "value"))
          , SCall "_transfer" [var "from", var "to", var "value"]
          , SReturn (Just true)
          ]
      , MkFun "mint" [("to", TAddress), ("value", uint256)] [] Public Nonpayable
          [ requireMsg (eqAddr sender (st "minter")) "not minter"
          , SCall "_mint" [var "to", var "value"]
          ]
      , MkFun "_transfer" [("from", TAddress), ("to", TAddress), ("value", uint256)] []
          Internal Nonpayable
          [ requireMsg (neAddr (var "to") addressZero) "zero address"
          , SDecl uint256 "available" (Just (balanceOf (var "from")))
          , requireMsg (ge (var "available") (var "value")) "insufficient balance"
          , SAssign (balanceOf (var "from")) (sub (var "available") (var "value"))
          , SAssign (balanceOf (var "to")) (add (balanceOf (var "to")) (var "value"))
          ]
      , MkFun "_mint" [("to", TAddress), ("value", uint256)] [] Internal Nonpayable
          [ requireMsg (neAddr (var "to") addressZero) "zero address"
          , SAssign (st "totalSupply") (add (st "totalSupply") (var "value"))
          , SAssign (balanceOf (var "to")) (add (balanceOf (var "to")) (var "value"))
          ]
      ]
