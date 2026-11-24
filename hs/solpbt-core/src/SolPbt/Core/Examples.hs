-- | Programas de exemplo na sintaxe anotada, escritos à mão até existir o
-- parser (F7). Cada um corresponde a um arquivo de @examples/@ conferido
-- contra o solc pelo @scripts/check-corpus.py@, e os resultados esperados
-- foram confirmados no EVM por @tests/semantica/test/ExamplesM1.t.sol@.
module SolPbt.Core.Examples
  ( myTokenM1
  , adoptionM1
    -- * Variantes com bugs plantados (alvos do motor PBT, F8)
  , myTokenM1SelfTransfer
  , myTokenM1Unchecked
  ) where

import SolPbt.Core.Build
import SolPbt.Core.Interp

-- | @examples/MyTokenM1.sol@.
myTokenM1 :: Contract
myTokenM1 = tokenM1 "MyTokenM1"
  [ requireMsg (ne TAddress (var "to") addressZero) "zero address"
  , decl uint256 "available" (st "balanceOf" ! var "from")
  , requireMsg (ge uint256 (var "available") (var "value")) "insufficient balance"
  , st "balanceOf" ! var "from" =: sub (var "available") (var "value")
  , st "balanceOf" ! var "to" +=: var "value"
  ]

-- | @examples/MyTokenM1SelfTransfer.sol@: @_transfer@ lê os dois saldos antes
-- de escrever, então uma transferência para si mesmo cria tokens.
myTokenM1SelfTransfer :: Contract
myTokenM1SelfTransfer = tokenM1 "MyTokenM1SelfTransfer"
  [ requireMsg (ne TAddress (var "to") addressZero) "zero address"
  , decl uint256 "fromBalance" (st "balanceOf" ! var "from")
  , decl uint256 "toBalance" (st "balanceOf" ! var "to")
  , requireMsg (ge uint256 (var "fromBalance") (var "value")) "insufficient balance"
  , st "balanceOf" ! var "from" =: sub (var "fromBalance") (var "value")
  , st "balanceOf" ! var "to" =: add (var "toBalance") (var "value")
  ]

-- | @examples/MyTokenM1Unchecked.sol@: @_transfer@ não confere o saldo e
-- subtrai dentro de @unchecked@, então o saldo do remetente dá a volta.
myTokenM1Unchecked :: Contract
myTokenM1Unchecked = tokenM1 "MyTokenM1Unchecked"
  [ requireMsg (ne TAddress (var "to") addressZero) "zero address"
  , SUnchecked
      [ from =: unchecked' (sub from (var "value"))
      , to =: unchecked' (add to (var "value"))
      ]
  ]
  where
    from = st "balanceOf" ! var "from"
    to = st "balanceOf" ! var "to"

-- | O MyTokenM1 com o nome e o corpo de @_transfer@ dados.
tokenM1 :: String -> [Stmt] -> Contract
tokenM1 name transferBody = contract name
  [ stateVar Public uint256 "totalSupply" Nothing
  , stateVar Public TAddress "minter" Nothing
  , stateVar Public (TMapping TAddress uint256) "balanceOf" Nothing
  , stateVar Public (TMapping TAddress (TMapping TAddress uint256)) "allowance" Nothing
  ]
  [ fun "transfer" [("to", TAddress), ("value", uint256)] okRet Public Nonpayable
      [ callS "_transfer" [sender, var "to", var "value"]
      , ret (litBool True)
      ]
  , fun "approve" [("spender", TAddress), ("value", uint256)] okRet Public Nonpayable
      [ requireMsg (ne TAddress (var "spender") addressZero) "zero address"
      , st "allowance" ! sender ! var "spender" =: var "value"
      , ret (litBool True)
      ]
  , fun "transferFrom" [("from", TAddress), ("to", TAddress), ("value", uint256)]
      okRet Public Nonpayable
      [ decl uint256 "allowed" (st "allowance" ! var "from" ! sender)
      , requireMsg (ge uint256 (var "allowed") (var "value")) "insufficient allowance"
      , st "allowance" ! var "from" ! sender =: sub (var "allowed") (var "value")
      , callS "_transfer" [var "from", var "to", var "value"]
      , ret (litBool True)
      ]
  , fun "mint" [("to", TAddress), ("value", uint256)] [] Public Nonpayable
      [ requireMsg (eq TAddress sender (st "minter")) "not minter"
      , callS "_mint" [var "to", var "value"]
      ]
  , fun "_transfer" [("from", TAddress), ("to", TAddress), ("value", uint256)] []
      Internal Nonpayable transferBody
  , fun "_mint" [("to", TAddress), ("value", uint256)] [] Internal Nonpayable
      [ requireMsg (ne TAddress (var "to") addressZero) "zero address"
      , st "totalSupply" +=: var "value"
      , st "balanceOf" ! var "to" +=: var "value"
      ]
  ]
  (Just (ctor [("initialSupply", uint256)]
    [ st "minter" =: sender
    , callS "_mint" [sender, var "initialSupply"]
    ]))
  where
    okRet = [("ok", TBool)]

-- | @examples/AdoptionM1.sol@.
adoptionM1 :: Contract
adoptionM1 = contract "AdoptionM1"
  [ stateVar Public (TMapping uint256 TAddress) "adopters" Nothing ]
  [ fun "adopt" [("petId", uint256)] [("id", uint256)] Public Nonpayable
      [ requireMsg (le uint256 (var "petId") (lit 15)) "invalid pet"
      , st "adopters" ! var "petId" =: sender
      , ret (var "petId")
      ]
  ]
  Nothing
