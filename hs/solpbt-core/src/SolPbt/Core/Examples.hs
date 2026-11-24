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
    -- * Tipos valor e operadores (primeiro incremento da F3b)
  , valueTypes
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

-- | @examples/ValueTypes.sol@, na forma anotada: as conversões implícitas
-- aparecem como 'conv' (por exemplo, @return a@ com @a : int16@ numa função que
-- devolve @int256@) e os literais já têm o tipo comum da operação.
valueTypes :: Contract
valueTypes = contract "ValueTypes"
  [ stateVar Public i16 "last" Nothing ]
  [ pureFun "quotient" [("a", i8), ("b", i8)] i8 (binT BDiv i8 (var "a") (var "b"))
  , pureFun "remainder" [("a", i8), ("b", i8)] i8 (binT BMod i8 (var "a") (var "b"))
  , pureFun "negate" [("a", i8)] i8 (neg i8 (var "a"))
  , fun "negateUnchecked" [("a", i8)] [("", i8)] Public Pure
      [SUnchecked [ret (unchecked' (neg i8 (var "a")))]]
  , pureFun "power" [("b", uint8), ("e", uint8)] uint8 (binT BExp uint8 (var "b") (var "e"))
  , fun "powerUnchecked" [("b", i8), ("e", uint256)] [("", i8)] Public Pure
      [SUnchecked [ret (unchecked' (binT BExp i8 (var "b") (var "e")))]]
  , pureFun "shiftLeft" [("a", i16), ("n", uint8)] i16 (binT BShl i16 (var "a") (var "n"))
  , pureFun "shiftRight" [("a", i16), ("n", uint8)] i16 (binT BShr i16 (var "a") (var "n"))
  , pureFun "bitAnd" [("a", i8), ("b", i8)] i8 (binT BBitAnd i8 (var "a") (var "b"))
  , pureFun "bitOr" [("a", i8), ("b", i8)] i8 (binT BBitOr i8 (var "a") (var "b"))
  , pureFun "bitXor" [("a", i8), ("b", i8)] i8 (binT BBitXor i8 (var "a") (var "b"))
  , pureFun "bitNot" [("a", i8)] i8 (bitNot i8 (var "a"))
  , pureFun "byteAt" [("x", b2), ("i", uint256)] b1 (byteAt 2 (var "x") (var "i"))
  , pureFun "widen" [("x", b2)] (bytesN 4) (conv b2 (bytesN 4) (var "x"))
  , pureFun "narrow" [("x", b2)] b1 (conv b2 b1 (var "x"))
  , pureFun "bytesToUint" [("x", b2)] (uintN 16) (conv b2 (uintN 16) (var "x"))
  , pureFun "toUint16" [("a", i16)] (uintN 16) (conv i16 (uintN 16) (var "a"))
  , pureFun "toInt8" [("a", i16)] i8 (conv i16 i8 (var "a"))
  , pureFun "toInt256" [("a", i16)] (intN 256) (conv i16 (intN 256) (var "a"))
  , pureFun "choose" [("c", TBool), ("a", uint8), ("b", uint8)] uint8
      (cond (var "c") (var "a") (var "b"))
  , fun "store" [("v", i16)] [] Public Nonpayable
      [ st "last" =: binT BSub i16 (var "v") (litT i16 1) ]
  ]
  Nothing
  where
    i8 = intN 8
    i16 = intN 16
    b1 = bytesN 1
    b2 = bytesN 2
    -- Função pública pura com um retorno sem nome: @return e@.
    pureFun f ps t e = fun f ps [("", t)] Public Pure [ret e]
