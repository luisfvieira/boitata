-- | Testes sobre a forma anotada, escrita à mão com
-- "SolPbt.Core.Build.Annotated": o type checker extraído (T4) e a elaboração
-- dos exemplos, que precisa reproduzir exatamente as formas anotadas abaixo.
-- Estas formas são as que os testes do EVM (@tests/semantica/test/@)
-- confirmaram antes de existir a elaboração (ADR 0010).
module Annotated (typecheckTests, elabExampleTests) where

import SolPbt.Core.Build.Annotated
import qualified SolPbt.Core.Examples as Ex
import SolPbt.Core.Interp (Binop (..), Contract (..), Mode (..), Scontract (..), Stmt (..), convOk,
                           elabContract)
import SolPbt.Core.World
import Test.Tasty
import Test.Tasty.HUnit

elabExampleTests :: [TestTree]
elabExampleTests =
  [ testCase (name src) $ elabContract src @?= Just expected
  | (src, expected) <-
      [ (Ex.myTokenM1Source, myTokenM1)
      , (Ex.myTokenM1SelfTransferSource, myTokenM1SelfTransfer)
      , (Ex.myTokenM1UncheckedSource, myTokenM1Unchecked)
      , (Ex.adoptionM1Source, adoptionM1)
      , (Ex.valueTypesSource, valueTypes)
      ]
  ]
  where
    name (MkSContract n _ _ _ _ _ _ _ _ _ _ _) = "elaboração de " <> n

uintMax :: Integer
uintMax = 2 ^ (256 :: Int) - 1

typecheckTests :: [TestTree]
typecheckTests =
  [ testCase "MyTokenM1 e AdoptionM1 são bem tipados" $ do
      assertRight (newWorld [myTokenM1])
      assertRight (newWorld [adoptionM1, myTokenM1])
  , testCase "contratos com o mesmo nome" $
      rejects [myTokenM1, myTokenM1] (DuplicateContracts ["MyTokenM1"])
  , testCase "função view que escreve no storage" $
      rejects [withFun (fun "f" [] [] Public View [st "totalSupply" =: lit 1])]
        (IllTypedContract "MyTokenM1" ["f"])
  , testCase "return sem valor numa função com retorno: aceito na forma anotada (F13b)" $
      -- A elaboração o produz para o return de tupla e rejeita o do programa
      -- (corpus type/return-without-values).
      assertRight (newWorld [withFun (fun "f" [] [("r", uint256)] Public Nonpayable [ret0])])
  , testCase "R-SIMPLE-TARGET: m[k] = g() com g mutável" $
      rejects [withFuns
        [ fun "f" [] [] Public Nonpayable [st "balanceOf" ! litAddr 1 =: callE "g" []]
        , fun "g" [] [("r", uint256)] Internal Nonpayable [] ]]
        (IllTypedContract "MyTokenM1" ["f"])
  , testCase "declaração como corpo de if" $
      rejects [withFun (fun "f" [] [] Public Pure
        [SIf (litBool True) (decl0 uint256 "x") (SBlock [])])]
        (IllTypedContract "MyTokenM1" ["f"])
  , testCase "ValueTypes é bem tipado" $ assertRight (newWorld [valueTypes])
  , testCase "F3b: negação de uintN" $
      rejects [withFun (fun "f" [("a", uint8)] [("r", uint8)] Public Pure
        [var "r" =: neg uint8 (var "a")])]
        (IllTypedContract "MyTokenM1" ["f"])
  , testCase "F3b: conversão que muda sinal e largura (int8 -> uint16)" $
      rejects [withFun (fun "f" [("a", intN 8)] [("r", uintN 16)] Public Pure
        [var "r" =: conv (intN 8) (uintN 16) (var "a")])]
        (IllTypedContract "MyTokenM1" ["f"])
  , testCase "F3b: deslocamento por um inteiro com sinal" $
      rejects [withFun (fun "f" [("a", uint8), ("n", intN 8)] [("r", uint8)] Public Pure
        [var "r" =: binT BShl uint8 (var "a") (var "n")])]
        (IllTypedContract "MyTokenM1" ["f"])
  , testCase "F3b: aritmética em bytesM" $
      rejects [withFun (fun "f" [("a", bytesN 2)] [("r", bytesN 2)] Public Pure
        [var "r" =: binT BAdd (bytesN 2) (var "a") (var "a")])]
        (IllTypedContract "MyTokenM1" ["f"])
  , testCase "F3b: índice literal fora de bytesM" $
      rejects [withFun (fun "f" [("a", bytesN 2)] [("r", bytesN 1)] Public Pure
        [var "r" =: byteAt 2 (var "a") (lit 2)])]
        (IllTypedContract "MyTokenM1" ["f"])
  , testCase "F3b: ramos do condicional com tipos diferentes" $
      rejects [withFun (fun "f" [("c", TBool)] [("r", uint8)] Public Pure
        [var "r" =: cond (var "c") (litT uint8 1) (lit 2)])]
        (IllTypedContract "MyTokenM1" ["f"])
  , testCase "F3b: conversões admitidas (seção Conversões explícitas)" $ do
      convOk (intN 8) (intN 16) @?= True
      convOk (intN 8) (uintN 8) @?= True
      convOk (intN 8) (uintN 16) @?= False
      convOk (uintN 16) (bytesN 2) @?= True
      convOk (uintN 8) (bytesN 2) @?= False
      convOk (intN 16) (bytesN 2) @?= False
      convOk (uintN 160) TAddress @?= True
      convOk (bytesN 20) TAddress @?= True
      convOk (uintN 256) TAddress @?= False
      convOk TBool (uintN 8) @?= False
  , testCase "literal fora da faixa" $
      rejects [withFun (fun "f" [] [("r", uint256)] Public Pure [ret (lit (uintMax + 1))])]
        (IllTypedContract "MyTokenM1" ["f"])
  , testCase "membro com o nome de um contrato" $
      rejects [withFun (fun "MyTokenM1" [] [] Public Pure [])]
        (IllTypedContract "MyTokenM1" [])
  ]
  where
    withFuns fds = case myTokenM1 of MkContract n vs fs c evs ers rv fb -> MkContract n vs (fs ++ fds) c evs ers rv fb
    withFun fd = withFuns [fd]
    assertRight (Right _) = pure ()
    assertRight (Left e) = assertFailure (renderTypeError e)
    rejects p err = case newWorld p of
      Left e -> e @?= err
      Right _ -> assertFailure "esperava erro de tipo"

-- * Formas anotadas dos exemplos

-- | Forma anotada de @examples/MyTokenM1.sol@.
myTokenM1 :: Contract
myTokenM1 = tokenM1 "MyTokenM1"
  [ requireMsg (ne TAddress (var "to") addressZero) "zero address"
  , decl uint256 "available" (st "balanceOf" ! var "from")
  , requireMsg (ge uint256 (var "available") (var "value")) "insufficient balance"
  , st "balanceOf" ! var "from" =: sub (var "available") (var "value")
  , st "balanceOf" ! var "to" +=: var "value"
  ]

-- | Forma anotada de @examples/MyTokenM1SelfTransfer.sol@: @_transfer@ lê os dois saldos antes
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

-- | Forma anotada de @examples/MyTokenM1Unchecked.sol@: @_transfer@ não confere o saldo e
-- subtrai dentro de @unchecked@, então o saldo do remetente dá a volta.
myTokenM1Unchecked :: Contract
myTokenM1Unchecked = tokenM1 "MyTokenM1Unchecked"
  [ requireMsg (ne TAddress (var "to") addressZero) "zero address"
  , SUnchecked
      [ SOpAssign BSub uint256 Wrap from (var "value")
      , SOpAssign BAdd uint256 Wrap to (var "value")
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

-- | Forma anotada de @examples/AdoptionM1.sol@.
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

-- | Forma anotada de @examples/ValueTypes.sol@, na forma anotada: as conversões implícitas
-- aparecem como 'conv' (por exemplo, @return a@ com @a : int16@ numa função que
-- devolve @int256@) e os literais já têm o tipo comum da operação.
valueTypes :: Contract
valueTypes = contract "ValueTypes"
  [ stateVar Public i16 "last" Nothing ]
  [ pureFun "quotient" [("a", i8), ("b", i8)] i8 (binT BDiv i8 (var "a") (var "b"))
  , pureFun "remainder" [("a", i8), ("b", i8)] i8 (binT BMod i8 (var "a") (var "b"))
  , pureFun "negate" [("a", i8)] i8 (neg i8 (var "a"))
  , fun "negateUnchecked" [("a", i8)] [("#r0", i8)] Public Pure
      [SUnchecked [ret (unchecked' (neg i8 (var "a")))]]
  , pureFun "power" [("b", uint8), ("e", uint8)] uint8 (binT BExp uint8 (var "b") (var "e"))
  , fun "powerUnchecked" [("b", i8), ("e", uint256)] [("#r0", i8)] Public Pure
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
    -- Função pública pura com um retorno sem nome (nome oculto @#r0@, F13b):
    -- @return e@.
    pureFun f ps t e = fun f ps [("#r0", t)] Public Pure [ret e]
