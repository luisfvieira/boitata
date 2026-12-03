module Main (main) where

import qualified Data.Map.Strict as Map
import Annotated (elabExampleTests, typecheckTests)
import SolPbt.Core.Build
import qualified SolPbt.Core.Build as B
import SolPbt.Core.Examples
import SolPbt.Core.Interp (Binop (..), Expr (..), Fun_decl (..), Mode (..), Revdata (..), Scontract (..),
                           Sexpr, Sfun_decl, Sprogram, Sstmt, Stmt (..),
                           Xres (..), elabContract, evalBinop, zLand, zLor, zLxor, zQuot, zRem,
                           zOfNat, zToNat, zmapSum)
import qualified SolPbt.Core.Interp as I
import SolPbt.Core.World
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.QuickCheck hiding (Success)

main :: IO ()
main = defaultMain $ testGroup "solpbt-core (API de execução sobre o interpretador extraído)"
  [ testGroup "type checker" typecheckTests
  , testGroup "elaboração dos exemplos (ADR 0010)" elabExampleTests
  , testGroup "elaboração" elabTests
  , testGroup "MyTokenM1" tokenTests
  , testGroup "AdoptionM1" adoptionTests
  , testGroup "ValueTypes (F3b: tipos valor e operadores)" valueTypesTests
  , testGroup "Registry (F3b: arrays, structs e enums em storage)" registryTests
  , testGroup "Ledger (F3b: memória)" ledgerTests
  , testGroup "Payroll (F3b: valores profundos na fronteira ABI)" payrollTests
  , testGroup "Catalog (F3b: eventos e erros customizados)" catalogTests
  , testGroup "FeeVault (F3b: constantes e imutáveis)" feeVaultTests
  , testGroup "constantes e imutáveis: corpus e fatos de execução" constTests
  , testGroup "Timelock (F3b: modificadores)" timelockTests
  , testGroup "modificadores: corpus e fatos de execução" modTests
  , testGroup "Crowdfund (F3b: ether e payable)" crowdfundTests
  , testGroup "ether e payable: corpus e fatos de execução" etherTests
  , testGroup "Vault (F3b: chamadas externas)" vaultTests
  , testGroup "chamadas externas: corpus e fatos de execução" extCallTests
  , testGroup "Bank (F3b: receive, chamada de baixo nível)" bankTests
  , testGroup "try, baixo nível, receive e fallback: fatos de execução" lowTryTests
  , testGroup "CoinFlip (F11a: keccak256)" coinFlipTests
  , testGroup "Profiles (F13a: string)" profilesTests
  , testGroup "Pool (F13b: tuplas)" poolTests
  , testGroup "Market (F13c: nível de arquivo)" marketTests
  , testGroup "Ring (F13d: tamanhos por constante)" ringTests
  , testGroup "string: fatos de execução (Strings.t.sol)" stringFactTests
  , testGroup "tuplas: fatos de execução (Tuples.t.sol)" tupleFactTests
  , testGroup "nível de arquivo: fatos de execução (FileLevel.t.sol)" fileLevelFactTests
  , testGroup "chamada de baixo nível: resultado numa variável de estado (Calls.t.sol)" lowStateTests
  , testGroup "bytesM.length avalia o operando (Arithmetic.t.sol)" bytesLengthTests
  , testGroup "atribuição composta (ADR 0027): fatos de execução" compoundTests
  , testGroup "API" apiTests
  , testGroup "realizadores (ExtrSolPbt.v)" realizerTests
  ]

-- * Atores e mundos

alice, bob, carol :: Address
alice = 0xA11CE
bob = 0xB0B
carol = 0xCA201

world :: [Contract] -> World
world p = either (error . renderTypeError) id (newWorld p)

-- | MyTokenM1 implantado por alice com 100 tokens.
tokenWorld :: (Address, World)
tokenWorld = case deploy alice "MyTokenM1" [uint 100] (world [myTokenM1]) of
  (Success [], a, w) -> (a, w)
  (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)

token :: Address
token = fst tokenWorld

deployed :: World
deployed = snd tokenWorld

balance :: Address -> World -> Maybe Dval
balance a = getter token "balanceOf" [address a]

supply :: World -> Maybe Dval
supply = getter token "totalSupply" []

-- | Estados comparados pelo que os getters observam.
observe :: World -> [Maybe Dval]
observe w =
  [supply w, balance alice w, balance bob w, getter token "allowance" [address alice, address bob] w]

uintMax :: Integer
uintMax = 2 ^ (256 :: Int) - 1

tokenTests :: [TestTree]
tokenTests =
  [ testCase "implantação: totalSupply, saldo e minter" $ do
      supply deployed @?= Just (uint 100)
      balance alice deployed @?= Just (uint 100)
      getter token "minter" [] deployed @?= Just (address alice)
      codeAt token deployed @?= Just "MyTokenM1"
  , testCase "transfer(bob, 30)" $ do
      let (o, w) = call alice token "transfer" [address bob, uint 30] deployed
      o @?= Success [bool True]
      balance alice w @?= Just (uint 70)
      balance bob w @?= Just (uint 30)
      supply w @?= Just (uint 100)
  , testCase "transfer acima do saldo reverte e não altera o estado (T5)" $ do
      let (o, w) = call alice token "transfer" [address bob, uint 101] deployed
      o @?= Reverted (RevertError "insufficient balance")
      observe w @?= observe deployed
  , testCase "transfer para address(0) reverte" $
      fst (call alice token "transfer" [address 0, uint 1] deployed)
        @?= Reverted (RevertError "zero address")
  , testCase "approve + transferFrom" $ do
      let (o1, w1) = call alice token "approve" [address bob, uint 50] deployed
      o1 @?= Success [bool True]
      getter token "allowance" [address alice, address bob] w1 @?= Just (uint 50)
      let (o2, w2) = call bob token "transferFrom" [address alice, address carol, uint 20] w1
      o2 @?= Success [bool True]
      balance carol w2 @?= Just (uint 20)
      getter token "allowance" [address alice, address bob] w2 @?= Just (uint 30)
      fst (call bob token "transferFrom" [address alice, address bob, uint 31] w2)
        @?= Reverted (RevertError "insufficient allowance")
  , testCase "mint por quem não é o minter reverte" $
      fst (call bob token "mint" [address bob, uint 1] deployed)
        @?= Reverted (RevertError "not minter")
  , testCase "mint que estoura totalSupply: Panic(0x11), estado intacto" $ do
      let (o, w) = call alice token "mint" [address bob, uint uintMax] deployed
      o @?= Reverted (RevertPanic 0x11)
      observe w @?= observe deployed
  , testCase "função internal não é chamável por transação" $
      fst (call alice token "_mint" [address alice, uint 1] deployed) @?= Reverted RevertEmpty
  , testCase "argumento fora da faixa reverte sem dados" $ do
      fst (call alice token "transfer" [address bob, uint (uintMax + 1)] deployed)
        @?= Reverted RevertEmpty
      -- ExamplesM1.t.sol (test_m1BadArgument): address com bits altos sujos
      fst (call alice token "transfer" [address (2 ^ (160 :: Int)), uint 1] deployed)
        @?= Reverted RevertEmpty
  , testCase "remetente com código: transação inválida" $
      fst (call token token "transfer" [address bob, uint 1] deployed) @?= Invalid
  , testCase "destino sem código: sucesso sem efeito" $
      fst (call alice bob "transfer" [] deployed) @?= Success []
  , testCase "implantar no mesmo endereço é inválido" $
      fst (deployAt alice token "MyTokenM1" [uint 1] deployed) @?= Invalid
  , testProperty "invariante: soma dos saldos = totalSupply" $
      forAll (listOf genOp) $ \ops ->
        let (_, final) = runSequence ops deployed
            held = sum [n | Just (DVal (VInt n)) <- map (`balance` final) holders]
        in supply final === Just (uint held)
  ]
  where
    holders = [alice, bob, carol]
    genOp = do
      from <- elements holders
      to <- elements holders
      owner <- elements holders
      v <- frequency [(4, choose (0, 120)), (1, pure uintMax)]
      f <- elements ["transfer", "mint", "approve", "transferFrom"]
      pure $ CallTx from token f $ case f of
        "transferFrom" -> [address owner, address to, uint v]
        _ -> [address to, uint v]

adoptionTests :: [TestTree]
adoptionTests =
  [ testCase "adopt(3) grava o adotante e devolve 3" $ do
      let (o, w) = call alice shop "adopt" [uint 3] shopWorld
      o @?= Success [uint 3]
      getter shop "adopters" [uint 3] w @?= Just (address alice)
      getter shop "adopters" [uint 4] w @?= Just (address 0)
  , testCase "adopt(16) reverte com Error(\"invalid pet\") e não altera o estado" $ do
      let (_, w1) = call alice shop "adopt" [uint 3] shopWorld
          (o, w2) = call bob shop "adopt" [uint 16] w1
      o @?= Reverted (RevertError "invalid pet")
      getter shop "adopters" [uint 3] w2 @?= Just (address alice)
  , testCase "readVar lê o mapeamento diretamente" $ do
      let (_, w) = call bob shop "adopt" [uint 15] shopWorld
      readVar shop "adopters" [uint 15] w @?= Just (address bob)
      readVar shop "adopters" [] w @?= Nothing
  ]
  where
    (shop, shopWorld) = case deploy alice "AdoptionM1" [] (world [adoptionM1]) of
      (Success [], a, w) -> (a, w)
      (o, _, _) -> error (renderOutcome o)

-- * API

apiTests :: [TestTree]
apiTests =
  [ testCase "interface externa do MyTokenM1" $ do
      let entries = externalInterface myTokenM1
      map entryName entries @?=
        ["transfer", "approve", "transferFrom", "mint", "totalSupply", "minter", "balanceOf"
        , "allowance"]
      lookup "allowance" [(entryName e, (entryParams e, entryReturns e)) | e <- entries]
        @?= Just ([TAddress, TAddress], [TUint 256])
      lookup "mint" [(entryName e, entryMutability e) | e <- entries] @?= Just Nonpayable
  , testCase "deploy usa endereços distintos" $ do
      let w0 = world [myTokenM1]
          (_, a1, w1) = deploy alice "MyTokenM1" [uint 1] w0
          (_, a2, _) = deploy alice "MyTokenM1" [uint 1] w1
      assertBool "endereços diferentes" (a1 /= a2)
  , testCase "laço infinito termina em OutOfFuel, sem alterar o estado" $ do
      let loopC = contract "Loop" [stateVar Public uint256 "n" Nothing]
            [fun "spin" [] [] Public Nonpayable
               [st "n" =: lit 1, while (litBool True) []]] Nothing
          (_, a, w) = deploy alice "Loop" [] (withFuel 5000 (world [elaborated loopC]))
          (o, w') = call alice a "spin" [] w
      o @?= OutOfFuel
      getter a "n" [] w' @?= Just (uint 0)
  , testCase "block.timestamp vem do mundo (warp)" $ do
      let clock = contract "Clock" []
            [fun "now" [] [("t", uint256)] Public View [ret timestamp]] Nothing
          (_, a, w) = deploy alice "Clock" [] (world [elaborated clock])
      query alice a "now" [] (warp 1234 w) @?= Success [uint 1234]
  , testCase "renderOutcome" $ do
      renderOutcome (Reverted (RevertPanic 0x11)) @?= "revert Panic(0x11): estouro aritmético"
      renderOutcome (Success [bool True, uint 7]) @?= "ok (true, 7)"
  ]

-- * Type checker

-- * ValueTypes (examples/ValueTypes.sol; confirmados em ExamplesF3b.t.sol)

valueTypesWorld :: (Address, World)
valueTypesWorld = case deploy alice "ValueTypes" [] (world [valueTypes]) of
  (Success [], a, w) -> (a, w)
  (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)

vt :: String -> [Dval] -> Outcome
vt f args = let (a, w) = valueTypesWorld in query alice a f args w

valueTypesTests :: [TestTree]
valueTypesTests =
  [ testCase "divisão e resto com sinal" $ do
      vt "quotient" [int (-7), int 2] @?= Success [int (-3)]
      vt "remainder" [int (-7), int 2] @?= Success [int (-1)]
      vt "quotient" [int 7, int (-2)] @?= Success [int (-3)]
      vt "remainder" [int 7, int (-2)] @?= Success [int 1]
      vt "quotient" [int (-128), int (-1)] @?= Reverted (RevertPanic 0x11)
      vt "remainder" [int (-128), int (-1)] @?= Success [int 0]
      vt "quotient" [int 5, int 0] @?= Reverted (RevertPanic 0x12)
      vt "remainder" [int 5, int 0] @?= Reverted (RevertPanic 0x12)
  , testCase "negação checked e unchecked" $ do
      vt "negate" [int 5] @?= Success [int (-5)]
      vt "negate" [int (-128)] @?= Reverted (RevertPanic 0x11)
      vt "negateUnchecked" [int (-128)] @?= Success [int (-128)]
  , testCase "potência, inclusive com expoente maior que a largura" $ do
      vt "power" [uint 2, uint 7] @?= Success [uint 128]
      vt "power" [uint 0, uint 0] @?= Success [uint 1]
      vt "power" [uint 3, uint 5] @?= Success [uint 243]
      vt "power" [uint 2, uint 8] @?= Reverted (RevertPanic 0x11)
      let big = 2 ^ (200 :: Int)
      vt "powerUnchecked" [int 3, uint (big + 5)] @?= Success [int (-13)]
      vt "powerUnchecked" [int (-1), uint big] @?= Success [int 1]
      vt "powerUnchecked" [int (-1), uint (big + 1)] @?= Success [int (-1)]
      vt "powerUnchecked" [int 2, uint 300] @?= Success [int 0]
      vt "powerUnchecked" [int (-2), uint 7] @?= Success [int (-128)]
  , testCase "deslocamentos" $ do
      vt "shiftLeft" [int (-5), uint 1] @?= Success [int (-10)]
      vt "shiftRight" [int (-5), uint 1] @?= Success [int (-3)]
      vt "shiftLeft" [int 16384, uint 1] @?= Success [int (-32768)]
      vt "shiftRight" [int 16384, uint 1] @?= Success [int 8192]
      vt "shiftLeft" [int (-1), uint 200] @?= Success [int 0]
      vt "shiftRight" [int (-1), uint 200] @?= Success [int (-1)]
      vt "shiftRight" [int 1000, uint 16] @?= Success [int 0]
  , testCase "operações bit a bit" $ do
      vt "bitAnd" [int (-6), int 13] @?= Success [int 8]
      vt "bitOr" [int (-6), int 13] @?= Success [int (-1)]
      vt "bitXor" [int (-6), int 13] @?= Success [int (-9)]
      vt "bitNot" [int (-6)] @?= Success [int 5]
  , testCase "bytesM: acesso a byte e conversões" $ do
      vt "byteAt" [bytes 0x1234, uint 1] @?= Success [bytes 0x34]
      vt "byteAt" [bytes 0x1234, uint 2] @?= Reverted (RevertPanic 0x32)
      vt "widen" [bytes 0x1234] @?= Success [bytes 0x12340000]
      vt "narrow" [bytes 0x1234] @?= Success [bytes 0x12]
      vt "bytesToUint" [bytes 0x1234] @?= Success [uint 0x1234]
  , testCase "conversões entre inteiros" $ do
      vt "toUint16" [int (-1)] @?= Success [uint 65535]
      vt "toInt8" [int (-1)] @?= Success [int (-1)]
      vt "toInt256" [int (-1)] @?= Success [int (-1)]
      vt "toInt8" [int 300] @?= Success [int 44]
      vt "toUint16" [int (-200)] @?= Success [uint 65336]
      vt "toInt8" [int (-200)] @?= Success [int 56]
  , testCase "condicional" $ do
      vt "choose" [bool True, uint 1, uint 2] @?= Success [uint 1]
      vt "choose" [bool False, uint 1, uint 2] @?= Success [uint 2]
  , testCase "variável de estado int16" $ do
      let (a, w0) = valueTypesWorld
          (o1, w1) = call alice a "store" [int 10] w0
      o1 @?= Success []
      getter a "last" [] w1 @?= Just (int 9)
      let (o2, w2) = call alice a "store" [int (-32768)] w1
      o2 @?= Reverted (RevertPanic 0x11)
      getter a "last" [] w2 @?= Just (int 9)
  , testCase "argumento int8 fora da faixa reverte sem dados" $
      vt "negate" [int 128] @?= Reverted RevertEmpty
  ]

-- * Registry (incremento 3a)

-- | Registry implantado por alice, com uma tarefa de alice (0) e uma de bob (1).
registryWorld :: (Address, World)
registryWorld =
  let (o0, a, w0) = deploy alice "Registry" [] (world [registry])
      (o1, w1) = call alice a "add" [] w0
      (o2, w2) = call bob a "add" [] w1
  in case (o0, o1, o2) of
       (Success [], Success [DVal (VInt 0)], Success [DVal (VInt 1)]) -> (a, w2)
       _ -> error ("Registry: " <> show (o0, o1, o2))

registryTests :: [TestTree]
registryTests =
  [ testCase "add: push, ponteiro de storage e getter da struct" $ do
      q "count" [] w0 @?= Success [uint 2]
      q "nextId" [] w0 @?= Success [uint 2]
      q "ownedCount" [address alice] w0 @?= Success [uint 1]
      q "tasks" [uint 0] w0 @?= Success [uint 0, address alice, uint 0]
      q "tasks" [uint 1] w0 @?= Success [uint 1, address bob, uint 0]
  , testCase "getter fora do comprimento reverte sem dados" $ do
      q "tasks" [uint 2] w0 @?= Reverted RevertEmpty
      q "slots" [uint 4] w0 @?= Reverted RevertEmpty
  , testCase "finish: enum, require e escrita pelo ponteiro" $ do
      fst (call bob a "finish" [uint 0] w0) @?= Reverted (RevertError "not owner")
      let (o, w1) = call alice a "finish" [uint 0] w0
      o @?= Success []
      q "statusOf" [uint 0] w1 @?= Success [uint 1]
      fst (call alice a "finish" [uint 0] w1) @?= Reverted (RevertError "not open")
  , testCase "array fixo dentro da struct: Panic(0x32) fora da faixa" $ do
      let (o, w1) = call alice a "score" [uint 0, uint 2, uint 7] w0
      o @?= Success []
      q "scoreOf" [uint 0, uint 2] w1 @?= Success [uint 7]
      fst (call alice a "score" [uint 0, uint 3, uint 1] w0) @?= Reverted (RevertPanic 0x32)
      q "scoreOf" [uint 5, uint 0] w0 @?= Reverted (RevertPanic 0x32)
  , testCase "conversão para enum: Panic(0x21) fora da faixa" $ do
      let (o, w1) = call alice a "setStatus" [uint 1, uint 2] w0
      o @?= Success []
      q "statusOf" [uint 1] w1 @?= Success [uint 2]
      fst (call alice a "setStatus" [uint 1, uint 3] w0) @?= Reverted (RevertPanic 0x21)
  , testCase "cópia de storage para storage é profunda" $ do
      let (_, w1) = call alice a "score" [uint 0, uint 2, uint 7] w0
          (_, w2) = call alice a "finish" [uint 0] w1
          (o, w3) = call alice a "copy" [uint 0, uint 1] w2
          (_, w4) = call alice a "score" [uint 0, uint 2, uint 9] w3
      o @?= Success []
      q "tasks" [uint 1] w3 @?= Success [uint 0, address alice, uint 1]
      q "scoreOf" [uint 1, uint 2] w4 @?= Success [uint 7]
      q "scoreOf" [uint 0, uint 2] w4 @?= Success [uint 9]
  , testCase "delete zera a struct, inclusive o array fixo" $ do
      let (_, w1) = call alice a "score" [uint 1, uint 0, uint 4] w0
          (o, w2) = call alice a "clear" [uint 1] w1
      o @?= Success []
      q "tasks" [uint 1] w2 @?= Success [uint 0, address 0, uint 0]
      q "scoreOf" [uint 1, uint 0] w2 @?= Success [uint 0]
      q "count" [] w2 @?= Success [uint 2]
  , testCase "pop até esvaziar: Panic(0x31)" $ do
      let (o1, w1) = call alice a "removeLast" [] w0
          (o2, w2) = call alice a "removeLast" [] w1
      (o1, o2) @?= (Success [], Success [])
      q "count" [] w2 @?= Success [uint 0]
      fst (call alice a "removeLast" [] w2) @?= Reverted (RevertPanic 0x31)
      q "ownedCount" [address alice] w2 @?= Success [uint 1]
  , testCase "array fixo público" $ do
      let (o, w1) = call alice a "setSlot" [uint 3, uint 500] w0
      o @?= Success []
      q "slots" [uint 3] w1 @?= Success [uint 500]
      fst (call alice a "setSlot" [uint 4, uint 1] w0) @?= Reverted (RevertPanic 0x32)
  ]
  where
    (a, w0) = registryWorld
    q f args = query alice a f args

-- | Ledger implantado por alice, com três registros: alice (5, 1), bob (9, 2) e
-- alice (7, 3).
ledgerWorld :: (Address, World)
ledgerWorld =
  let (o0, a, w0) = deploy alice "Ledger" [] (world [ledger])
      step w (who, amt, tag) = case call who a "record" [uint amt, uint tag] w of
        (Success [], w') -> w'
        (o, _) -> error ("record falhou: " <> renderOutcome o)
  in case o0 of
       Success [] -> (a, foldl step w0 [(alice, 5, 1), (bob, 9, 2), (alice, 7, 3)])
       o -> error ("implantação falhou: " <> renderOutcome o)

ledgerTests :: [TestTree]
ledgerTests =
  [ testCase "record: retorno em memória, push e atribuição de memória para storage" $ do
      q "count" [] w0 @?= Success [uint 3]
      q "bestAmount" [] w0 @?= Success [uint 9]
      q "bestWho" [] w0 @?= Success [address bob]
      q "amountOf" [uint 2] w0 @?= Success [uint 7]
  , testCase "total: cópia de um array de structs de storage para memória" $
      q "total" [] w0 @?= Success [uint 21]
  , testCase "boosted: parâmetro em memória por referência; o storage não muda" $ do
      q "boosted" [uint 0, uint 10] w0 @?= Success [uint 15]
      q "amountOf" [uint 0] w0 @?= Success [uint 5]
      q "boosted" [uint 3, uint 1] w0 @?= Reverted (RevertPanic 0x32)
      q "boosted" [uint 1, uint (2 ^ (64 :: Int) - 1)] w0 @?= Reverted (RevertPanic 0x11)
  , testCase "tagSum: new com elementos zerados, Panic(0x41) a partir de 2^64" $ do
      q "tagSum" [uint 5] w0 @?= Success [uint 6]
      q "tagSum" [uint 2] w0 @?= Success [uint 3]
      q "tagSum" [uint 0] w0 @?= Success [uint 0]
      q "tagSum" [uint (2 ^ (64 :: Int))] w0 @?= Reverted (RevertPanic 0x41)
  , testCase "aliasing: construtor de struct, compartilhamento e delete em memória" $ do
      q "aliasing" [uint 4] w0 @?= Success [uint 14]
      q "aliasing" [uint (2 ^ (64 :: Int) - 1)] w0 @?= Reverted (RevertPanic 0x11)
  , testCase "resetBest: delete em storage" $ do
      let (o, w1) = call alice a "resetBest" [] w0
      o @?= Success []
      q "bestAmount" [] w1 @?= Success [uint 0]
      q "bestWho" [] w1 @?= Success [address 0]
      q "total" [] w1 @?= Success [uint 21]
  ]
  where
    (a, w0) = ledgerWorld
    q f args = query alice a f args

-- * Payroll (examples/Payroll.sol; confirmados em ExamplesF3bPayrollTest)

payment :: Address -> Integer -> Dval
payment who amt = structV [address who, uint amt]

payrollWorld :: (Address, World)
payrollWorld = case deploy alice "Payroll" [payment alice 5] (world [payroll]) of
  (Success [], a, w) -> (a, w)
  (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)

payrollTests :: [TestTree]
payrollTests =
  [ testCase "construtor com struct; getter devolve o campo struct e omite o array" $ do
      q "balanceOf" [address alice] w0 @?= Success [uint 5]
      q "stats" [] w0 @?= Success [uint 0, uint 5, payment alice 5]
      q "lastPayment" [] w0 @?= Success [payment alice 5]
      q "history" [] w0 @?= Success [arrayV [uint 5]]
  , testCase "payBatch: array de structs como argumento" $ do
      let (o, w1) = call alice a "payBatch" [arrayV [payment bob 3, payment alice 2]] w0
      o @?= Success [uint 5]
      q "balanceOf" [address alice] w1 @?= Success [uint 7]
      q "balanceOf" [address bob] w1 @?= Success [uint 3]
      q "stats" [] w1 @?= Success [uint 1, uint 10, payment alice 2]
      q "history" [] w1 @?= Success [arrayV [uint 5, uint 3, uint 2]]
      let (o2, w2) = call alice a "payBatch" [arrayV []] w1
      o2 @?= Success [uint 0]
      q "stats" [] w2 @?= Success [uint 2, uint 10, payment alice 2]
  , testCase "split: array de structs como retorno" $ do
      let (o, w1) = call alice a "split" [arrayV [address bob, address carol], uint 9] w0
      o @?= Success [arrayV [payment bob 4, payment carol 4]]
      q "balanceOf" [address carol] w1 @?= Success [uint 4]
      q "stats" [] w1 @?= Success [uint 0, uint 13, payment carol 4]
      q "history" [] w1 @?= Success [arrayV [uint 5, uint 4, uint 4]]
      q "split" [arrayV [], uint 9] w0 @?= Reverted (RevertPanic 0x12)
  , testCase "pick: arrays dinâmico e fixo como argumentos, array fixo como retorno" $ do
      let xs = arrayV [uint 10, uint 20, uint 30]
      q "pick" [xs, arrayV [uint 2, uint 0]] w0 @?= Success [arrayV [uint 30, uint 10]]
      q "pick" [xs, arrayV [uint 0, uint 3]] w0 @?= Reverted (RevertPanic 0x32)
  , testCase "overflow dentro do lote reverte a transação inteira" $ do
      let (o, w1) = call alice a "payBatch" [arrayV [payment bob (2 ^ (64 :: Int) - 1)]] w0
      o @?= Reverted (RevertPanic 0x11)
      q "balanceOf" [address bob] w1 @?= Success [uint 0]
  , testCase "argumentos profundos inválidos revertem sem dados" $ do
      q "payBatch" [arrayV [payment bob (2 ^ (64 :: Int))]] w0 @?= Reverted RevertEmpty
      q "pick" [arrayV [uint 10, uint 20], arrayV [uint 0, uint 256]] w0
        @?= Reverted RevertEmpty
      let (o, _, _) = deploy alice "Payroll" [payment alice (2 ^ (64 :: Int))] (world [payroll])
      o @?= Reverted RevertEmpty
  , testCase "forma errada: array fixo com outro comprimento, struct com outro número de campos" $ do
      q "pick" [arrayV [uint 10], arrayV [uint 0]] w0 @?= Reverted RevertEmpty
      q "payBatch" [arrayV [structV [address bob]]] w0 @?= Reverted RevertEmpty
      q "payBatch" [uint 1] w0 @?= Reverted RevertEmpty
  , testCase "o retorno custa fuel: um objeto compartilhado conta em cada posição" $ do
      let (o, f, wf) = deploy alice "Fanout" [] fanoutWorld
      o @?= Success []
      query alice f "fan" [uint 3] wf @?= Success [arrayV (replicate 3 (arrayV (replicate 3 (uint 0))))]
      -- 30 referências ao mesmo array de 30 elementos: o retorno tem 931 nós, e a execução
      -- cabe em 500 de fuel (fanLength faz o mesmo e devolve só o comprimento)
      query alice f "fanLength" [uint 30] (withFuel 500 wf) @?= Success [uint 30]
      query alice f "fan" [uint 30] (withFuel 500 wf) @?= OutOfFuel
      query alice f "fan" [uint 30] (withFuel 1000 wf) @?= Success [arrayV (replicate 30 (arrayV (replicate 30 (uint 0))))]
      -- 4 milhões de nós com o fuel padrão (10^6): a checagem para no orçamento, e o código
      -- extraído, preguiçoso, só constrói a parte percorrida
      query alice f "fan" [uint 2000] wf @?= OutOfFuel
  ]
  where
    (a, w0) = payrollWorld
    q f args = query alice a f args
    fanoutWorld = either (error . renderTypeError) id (fromSrc [fanout])

-- * Catalog (examples/Catalog.sol; confirmados em ExamplesF3bCatalogTest)

entryV :: Address -> Integer -> Dval
entryV who v = structV [address who, uint v]

catalogWorld :: (Address, World)
catalogWorld = case deploy alice "Catalog" [uint 100] (world [catalog]) of
  (Success [], a, w) -> (a, w)
  (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)

catalogTests :: [TestTree]
catalogTests =
  [ testCase "o construtor emite Created" $ do
      lastEvents w0 @?= [Event a "Created" [address alice, uint 100]]
      worldLog w0 @?= lastEvents w0
  , testCase "register: evento com struct e parâmetros indexed" $ do
      let (o, w1) = call alice a "register" [uint 5] w0
      o @?= Success [uint 1]
      lastEvents w1 @?= [Event a "Registered" [address alice, uint 1, entryV alice 5]]
      q "entries" [uint 1] w1 @?= Success [address alice, uint 5]
  , testCase "register acima do limite: erro customizado com struct, sem eventos" $ do
      let (o, w1) = call alice a "register" [uint 101] w0
      o @?= Reverted (RevertCustom "TooLarge((address,uint64),uint64)" [entryV alice 101, uint 100])
      lastEvents w1 @?= []
      q "count" [] w1 @?= Success [uint 0]
  , testCase "update: require com erro customizado" $ do
      let (_, w1) = call alice a "register" [uint 5] w0
      q "update" [uint 9, uint 7] w1 @?= Reverted (RevertCustom "Unknown(uint32)" [uint 9])
      query bob a "update" [uint 1, uint 7] w1
        @?= Reverted (RevertCustom "NotOwner(address,address)" [address bob, address alice])
      let (o, w2) = call alice a "update" [uint 1, uint 7] w1
      o @?= Success []
      lastEvents w2 @?= [Event a "Registered" [address alice, uint 1, entryV alice 7]]
  , testCase "registerMany: eventos em ordem de emissão, array indexed" $ do
      let (_, w1) = call alice a "register" [uint 5] w0
          (o, w2) = call bob a "registerMany" [arrayV [uint 1, uint 2, uint 3]] w1
      o @?= Success [uint 6]
      lastEvents w2 @?=
        [ Event a "Registered" [address bob, uint 2, entryV bob 1]
        , Event a "Registered" [address bob, uint 3, entryV bob 2]
        , Event a "Registered" [address bob, uint 4, entryV bob 3]
        , Event a "Batch" [arrayV [uint 2, uint 3, uint 4], uint 6] ]
      length (worldLog w2) @?= 6
  , testCase "registerMany com um valor grande demais reverte tudo, sem eventos" $ do
      let (o, w1) = call bob a "registerMany" [arrayV [uint 1, uint 200]] w0
      o @?= Reverted (RevertCustom "TooLarge((address,uint64),uint64)" [entryV bob 200, uint 100])
      lastEvents w1 @?= []
      worldLog w1 @?= worldLog w0
      q "count" [] w1 @?= Success [uint 0]
  , testCase "emitir custa fuel: um objeto compartilhado conta em cada posição" $ do
      let (o, f, wf) = deploy alice "FanoutEmit" [] fanoutEmitWorld
      o @?= Success []
      let (o1, w1) = call alice f "fan" [uint 3] wf
      o1 @?= Success []
      lastEvents w1 @?= [Event f "Fan" [arrayV (replicate 3 (arrayV (replicate 3 (uint 0))))]]
      fst (call alice f "fan" [uint 2000] wf) @?= OutOfFuel
  ]
  where
    (a, w0) = catalogWorld
    q f args = query alice a f args
    fanoutEmitWorld = either (error . renderTypeError) id (fromSrc [fanoutEmit])

-- | Emite um array de @n@ referências ao mesmo array de @n@ zeros.
fanoutEmit :: Scontract
fanoutEmit = withEvents [event "Fan" [(dynArray (dynArray uint256), False)]] []
  $ contract "FanoutEmit" []
  [ fun "fan" [("n", uint256)] [] Public Nonpayable
      [ decl (memory (dynArray uint256)) "x" (new uint256 (var "n"))
      , decl (memory (dynArray (dynArray uint256))) "r" (new (dynArray uint256) (var "n"))
      , decl uint256 "i" (lit 0)
      , while (lt (var "i") (var "n")) [ var "r" ! var "i" =: var "x", var "i" +=: lit 1 ]
      , emit "Fan" [var "r"]
      ] ]
  Nothing

-- | Um array de @n@ referências ao mesmo array de @n@ zeros.
fanout :: Scontract
fanout = contract "Fanout" [] [fan "fan" [] (var "r"), fan "fanLength" [("", uint256)] (lengthE (var "r"))]
  Nothing
  where
    fan name rets result = fun name [("n", uint256)] (rets' rets) Public Pure
      [ decl (memory (dynArray uint256)) "x" (new uint256 (var "n"))
      , decl (memory (dynArray (dynArray uint256))) "r" (new (dynArray uint256) (var "n"))
      , decl uint256 "i" (lit 0)
      , while (lt (var "i") (var "n")) [ var "r" ! var "i" =: var "x", var "i" +=: lit 1 ]
      , ret result
      ]
    rets' [] = [("", memory (dynArray (dynArray uint256)))]
    rets' rs = rs

-- * FeeVault (examples/FeeVault.sol; confirmados em ExamplesF3bFeeVaultTest)

feeVaultAt :: Integer -> Integer -> (Outcome, Address, World)
feeVaultAt fee cap = deploy alice "FeeVault" [uint fee, uint cap] (world [feeVault])

feeVaultTests :: [TestTree]
feeVaultTests =
  [ testCase "getters: constante pública (função) e imutáveis" $ do
      q "BPS" [] w0 @?= Success [uint 10000]
      q "owner" [] w0 @?= Success [address alice]
      q "fee" [] w0 @?= Success [uint 250]
      q "cap" [] w0 @?= Success [uint (2 ^ (40 :: Int))]
      q "deployedAt" [] w0 @?= Success [uint 1]
      readVar a "fee" [] w0 @?= Just (uint 250)
  , testCase "construtor: taxa acima de MAX_FEE = BPS / 20" $ do
      let (o, _, _) = feeVaultAt 600 0
      o @?= Reverted (RevertCustom "FeeTooHigh(uint16,uint16)" [uint 600, uint 500])
  , testCase "construtor: imutável atribuída de novo num desvio" $ do
      let (_, a1, w1) = feeVaultAt 100 5000
          (_, a2, w2) = feeVaultAt 100 (2 ^ (41 :: Int))
      query alice a1 "cap" [] w1 @?= Success [uint 5000]
      query alice a2 "cap" [] w2 @?= Success [uint (2 ^ (40 :: Int))]
  , testCase "deposit: mínimo CAP >> 30, taxa e evento" $ do
      q "deposit" [uint 1000] w0 @?= Reverted (RevertCustom "BelowMinimum(uint64)" [uint 1000])
      let (o, w1) = call bob a "deposit" [uint 4000] w0
      o @?= Success []
      lastEvents w1 @?= [Event a "Deposited" [address bob, uint 3900, uint 100]]
      q "balances" [address bob] w1 @?= Success [uint 3900]
      q "collected" [] w1 @?= Success [uint 100]
      q "total" [] w1 @?= Success [uint 4000]
  , testCase "deposit acima do teto" $ do
      let (_, a1, w1) = feeVaultAt 100 5000
          (_, w2) = call bob a1 "deposit" [uint 4000] w1
      query bob a1 "deposit" [uint 2000] w2
        @?= Reverted (RevertCustom "OverCap(uint64,uint64)" [uint 6000, uint 5000])
  , testCase "withdrawFees: só o dono" $ do
      let (_, w1) = call bob a "deposit" [uint 4000] w0
      query bob a "withdrawFees" [] w1 @?= Reverted (RevertError "not owner")
      let (o, w2) = call alice a "withdrawFees" [] w1
      o @?= Success [uint 100]
      q "collected" [] w2 @?= Success [uint 0]
  , testCase "constante num bloco unchecked trunca: BPS * 7" $
      q "wrapped" [] w0 @?= Success [uint 4464]
  ]
  where
    (a, w0) = case feeVaultAt 250 0 of
      (Success [], a', w') -> (a', w')
      (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)
    q f args = query alice a f args

-- * Constantes e imutáveis (corpus tests/minisol e tests/semantica/test/Constants.t.sol)

constTests :: [TestTree]
constTests =
  [ testCase "accept/32-constant-immutable" $ do
      let (o, a, w) = deploy alice "ConstImmut" [uint 5] (worldS [constImmut])
      o @?= Success []
      query alice a "values" [] w @?= Success [uint 1024]
      query alice a "wrapped" [] w @?= Success [uint 0]
      query alice a "stepCount" [] w @?= Success [uint 6]
      query alice a "seenBefore" [] w @?= Success [uint 0]
      query alice a "LIMIT" [] w @?= Success [uint 1000]
      query alice a "creator" [] w @?= Success [address alice]
  , testCase "Constants.t.sol: constantes avaliadas no uso" $ do
      let (o, a, w) = deploy alice "ConstTarget" [] (worldS [constTarget])
          q f = query alice a f [] w
      o @?= Success []
      q "overflowAtUse" @?= Reverted (RevertPanic 0x11)
      q "unused" @?= Success [uint 2]
      q "overflowInUnchecked" @?= Success [uint 0]
      q "divisionAtUse" @?= Reverted (RevertPanic 0x12)
      q "narrowOperands" @?= Reverted (RevertPanic 0x11)
      q "declaredLater" @?= Success [uint 3]
      q "PUB" @?= Success [uint 42]
      q "OVER" @?= Reverted (RevertPanic 0x11)
  , testCase "Constants.t.sol: imutáveis" $ do
      let (o, a, w) = deploy alice "ImmutTarget" [uint 7] (worldS [immutTarget])
          q f = query alice a f [] w
      o @?= Success []
      q "fromInit" @?= Success [uint 6]
      q "seesLater" @?= Success [uint 0]
      q "later" @?= Success [uint 9]
      q "assigned" @?= Success [uint 8]
      q "looped" @?= Success [uint 2]
      q "seenByCallBefore" @?= Success [uint 0]
      q "seenByCallAfter" @?= Success [uint 8]
  , testCase "type/constant-uninitialized, constant-call, constant-not-compile-time, constant-reference-type" $ do
      src [rawConst "A" u8 Nothing] [] `rejects` ElaborationFailed "C" ["A"]
      src [konst uint256 "A" (callE "g" [])]
          [fun "g" [] [("", uint256)] Internal Pure [ret (lit 3)]] `rejects` ElaborationFailed "C" ["A"]
      src [konst uint256 "A" blockNumber] [] `rejects` ElaborationFailed "C" ["A"]
      src [rawConst "A" (dynArray uint256) (Just (lit 0))] [] `rejects` ElaborationFailed "C" ["A"]
  , testCase "type/constant-assign e constant-cycle" $ do
      src [konst u8 "A" (lit 1)] [fun "f" [] [] Public Nonpayable [var "A" =: lit 2]]
        `rejects` IllTypedContract "C" ["f"]
      src [konst u8 "A" (add (var "B") (lit 1)), konst u8 "B" (var "A")] []
        `rejects` ElaborationFailed "C" ["A", "B"]
  , testCase "type/constant-division-by-zero, constant-modulo-zero" $ do
      src [konst uint256 "Z" (lit 0)] [pureF (divE (lit 7) (add (var "Z") (lit 0)))]
        `rejects` ElaborationFailed "C" ["f"]
      src [konst uint256 "TWO" (lit 2), konst uint256 "R" (modE (lit 5) (sub (var "TWO") (lit 2)))] []
        `rejects` ElaborationFailed "C" ["R"]
  , testCase "type/constant-arith-error, constant-shift-error, constant-bitnot-error" $ do
      src [konst u8 "A" (lit 255)] [pureFS [unchecked [ret (divE (lit 1) (add (var "A") (lit 1)))]]]
        `rejects` ElaborationFailed "C" ["f"]
      src [konst u8 "B" (lit 128)] [pureF (divE (lit 1) (shl (var "B") (lit 1)))]
        `rejects` ElaborationFailed "C" ["f"]
      src [konst uint256 "Z" (lit 0)] [pureF (divE (lit 1) (bitNot (var "Z")))]
        `rejects` ElaborationFailed "C" ["f"]
  , testCase "divisões que o solc não avalia: operando não constante ou com conversão explícita" $ do
      let ok fs = either (assertFailure . renderTypeError) (const (pure ()))
                    (fromSrc [contract "C" [konst uint256 "Z" (lit 0)] fs Nothing])
      ok [fun "f" [("x", uint256)] [("", uint256)] Public Pure [ret (divE (var "x") (var "Z"))]]
      ok [pureF (divE (lit 1) (conv uint256 (var "Z")))]
      ok [pureF (cond (litBool True) (lit 1) (divE (lit 1) (cond (litBool True) (var "Z") (lit 1))))]
  , testCase "restrict/constant-division-overflow e constant-conversion-divisor: R-CONST-EVAL" $ do
      src [konst (intN 8) "M" (neg (lit 128)), konst (intN 8) "N" (divE (var "M") (neg (lit 1)))] []
        `rejects` ElaborationFailed "C" ["N"]
      src [konst uint256 "Z" (conv uint256 (lit 0))] [pureF (divE (lit 1) (var "Z"))]
        `rejects` ElaborationFailed "C" ["f"]
  , testCase "restrict/shadow-constant: R-SHADOW" $
      src [konst uint256 "A" (lit 1)] [pureFS [decl uint256 "A" (lit 2), ret (var "A")]]
        `rejects` ElaborationFailed "C" ["tipos"]
  , testCase "type/immutable-read-pure e restrict/immutable-literal-pure (R-IMMUT-PURE)" $ do
      src [immutable Internal uint256 "x" Nothing] [pureF (var "x")]
        `rejects` IllTypedContract "C" ["f"]
      src [immutable Internal uint256 "x" (Just (lit 1))] [pureF (var "x")]
        `rejects` IllTypedContract "C" ["f"]
  , testCase "type/immutable-assigned-in-function e immutable-assigned-in-called-function" $ do
      src [immutable Internal uint256 "x" Nothing] [fun "f" [] [] Public Nonpayable [var "x" =: lit 1]]
        `rejects` IllTypedContract "C" ["f"]
      fromSrc [contract "C" [immutable Internal uint256 "x" Nothing]
          [fun "set" [] [] Internal Nonpayable [var "x" =: lit 1]]
          (Just (ctor [] [callS "set" []]))]
        `rejects` IllTypedContract "C" ["set"]
  , testCase "type/immutable-reference-type" $
      src [immutable Internal (dynArray uint256) "xs" Nothing] []
        `rejects` IllTypedContract "C" ["xs"]
  ]
  where
    u8 = uint8
    konst = constant Internal
    src vs fs = fromSrc [contract "C" vs fs Nothing]
    pureF e = pureFS [ret e]
    pureFS = fun "f" [] [("", uint256)] Public Pure
    rejects r err = case r of
      Left e -> e @?= err
      Right _ -> assertFailure "esperava erro"

-- | Uma declaração [constant] com inicializador opcional (o builder exige um).
rawConst :: String -> Sty -> Maybe Sexpr -> I.Svar_decl
rawConst x t i = I.MkSVar x t Internal i I.VkConst

-- * Timelock (examples/Timelock.sol; confirmados em ExamplesF3bTimelockTest)

timelockTests :: [TestTree]
timelockTests =
  [ testCase "construtor: inicializador, modificador e corpo" $ do
      q "owner" [] w0 @?= Success [address alice]
      q "delay" [] w0 @?= Success [uint 100]
      let (o, _, _) = deploy alice "Timelock" [uint 2000000] (world [timelock])
      o @?= Reverted (RevertError "delay")
  , testCase "skipZero: o return no modificador pula o corpo" $ do
      let (o, w1) = call bob a "deposit" [uint 0] w0
      o @?= Success [uint 0]
      lastEvents w1 @?= []
      q "ops" [] w1 @?= Success [uint 0]
      q "total" [] w1 @?= Success [uint 0]
  , testCase "deposit: a cadeia inteira" $ do
      let (o, w1) = call bob a "deposit" [uint 50] w0
      o @?= Success [uint 101]
      lastEvents w1 @?= [Event a "Deposited" [address bob, uint 50, uint 101]]
      q "balances" [address bob] w1 @?= Success [uint 50]
      q "total" [] w1 @?= Success [uint 50]
      q "ops" [] w1 @?= Success [uint 1]
      q "unlockAt" [address bob] w1 @?= Success [uint 101]
  , testCase "withdraw: counted roda depois do return do corpo" $ do
      let (o, w1) = call carol a "withdraw" [] w0
      o @?= Success [uint 0]
      q "ops" [] w1 @?= Success [uint 1]
  , testCase "withdraw: cedo demais, depois modificador numa função interna" $ do
      let (_, w1) = call bob a "deposit" [uint 50] w0
      query bob a "withdraw" [] w1
        @?= Reverted (RevertCustom "TooEarly(uint256,uint256)" [uint 1, uint 101])
      let (o, w2) = call bob a "withdraw" [] (warp 101 w1)
      o @?= Success [uint 50]
      lastEvents w2 @?= [Event a "Withdrawn" [address bob, uint 50]]
      q "balances" [address bob] w2 @?= Success [uint 0]
      q "total" [] w2 @?= Success [uint 0]
      q "ops" [] w2 @?= Success [uint 2]
      let (o3, w3) = call bob a "deposit" [uint 7] w2
      o3 @?= Success [uint 201]
      q "total" [] w3 @?= Success [uint 7]
  , testCase "guardas do dono" $ do
      query bob a "setPaused" [bool True] w0 @?= Reverted (RevertCustom "NotOwner(address)" [address bob])
      let (_, w1) = call alice a "setPaused" [bool True] w0
      query bob a "deposit" [uint 5] w1 @?= Reverted (RevertCustom "Paused()" [])
      query alice a "setDelay" [uint 2000000] w0 @?= Reverted (RevertError "delay")
      let (_, w2) = call alice a "setDelay" [uint 7] w0
      q "delay" [] w2 @?= Success [uint 7]
  ]
  where
    (a, w0) = case deploy alice "Timelock" [uint 100] (world [timelock]) of
      (Success [], a', w') -> (a', w')
      (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)
    q f args = query alice a f args

-- * Modificadores (tests/semantica/test/Modifiers.t.sol, Control.t.sol e corpus)

modTests :: [TestTree]
modTests =
  [ testCase "Control.t.sol: return no corpo e no modificador" $ do
      let (o, a, w) = deploy alice "ModifierTarget" [] (worldS [modifierTarget])
          run f args w' = call alice a f args w'
      o @?= Success []
      let (o1, w1) = run "earlyReturn" [] w
      o1 @?= Success [uint 5]
      query alice a "trace" [] w1 @?= Success [uint 1]
      let (o2, w2) = run "skipped" [] w
      o2 @?= Success [uint 0]
      query alice a "trace" [] w2 @?= Success [uint 1]
      let (o3, w3) = run "ordered" [uint 4] w
      o3 @?= Success [uint 459]
      query alice a "trace" [] w3 @?= Success [uint 4593]
  , testCase "Modifiers.t.sol: argumentos, memória, storage, chamadas internas" $ do
      let (o, a, w) = deploy alice "ModifierFacts" [] (worldS [modifierFacts])
          q f args w' = query alice a f args w'
          run f args w' = call alice a f args w'
      o @?= Success []
      q "seenByModifier" [] w @?= Success [uint 3]
      q "argsAtEntry" [] w @?= Success [uint 5]
      let (o1, w1) = run "argReadsReturn" [] w
      o1 @?= Success [uint 9]
      q "seenByModifier" [] w1 @?= Success [uint 1]
      let (o2, w2) = run "memoryArg" [arrayV [uint 0, uint 0]] w
      o2 @?= Success [uint 1122]
      q "seenByModifier" [] w2 @?= Success [uint 22]
      let (_, w3) = run "pushArr" [uint 1] w
      q "storageCopied" [] w3 @?= Success [uint 1]
      q "arr" [uint 0] w3 @?= Success [uint 1]
      q "storagePointer" [] w @?= Success [uint 42]
      q "callsInternal" [] w @?= Success [uint 12]
      let (o4, w4) = run "skippedBody" [bool False] w
      o4 @?= Success [uint 0]
      q "s" [] w4 @?= Success [uint 0]
      let (o5, w5) = run "skippedBody" [bool True] w
      o5 @?= Success [uint 5]
      q "s" [] w5 @?= Success [uint 8]
      q "revertAfterBody" [] w @?= Reverted (RevertError "after")
      let (o6, w6) = run "localSurvives" [] w
      o6 @?= Success [uint 1]
      q "seenByModifier" [] w6 @?= Success [uint 7]
      q "twice" [] w @?= Success [uint 2]
  , testCase "accept/33-modifiers" $
      either (assertFailure . renderTypeError) (const (pure ())) (fromSrc [modifiersAccept])
  , testCase "accept: argumento lê retorno; mesmos nomes no modificador e na função" $ do
      let ok c = either (assertFailure . renderTypeError) (const (pure ())) (fromSrc [c])
      ok $ withModifiers [modifier "m" [("a", uint256)] [decl uint256 "z" (var "a"), placeholder]]
         $ contract "C" []
           [ mods [("m", [var "r"]), ("m", [var "a"])]
             $ fun "f" [("a", uint256)] [("r", uint256)] Public Pure [decl uint256 "z" (lit 1), var "r" =: var "z"] ]
           Nothing
  , testCase "type/modifier-without-placeholder e restrict/placeholder-twice (R-PLACEHOLDER)" $ do
      src [modifier "m" [] [require (litBool True)]] [applied]
        `rejects` ElaborationFailed "C" ["tipos"]
      src [modifier "m" [] [placeholder, placeholder]] [applied]
        `rejects` ElaborationFailed "C" ["tipos"]
  , testCase "restrict/placeholder-in-loop e type/placeholder-unchecked" $ do
      src [modifier "m" [] [while (litBool False) [placeholder]]] [applied]
        `rejects` IllTypedContract "C" ["f", "modifier m"]
      src [modifier "m" [] [unchecked [placeholder]]] [applied]
        `rejects` IllTypedContract "C" ["f", "modifier m"]
  , testCase "type/modifier-return-value e modificador não usado" $ do
      src [modifier "m" [] [ret (lit 1), placeholder]] [applied]
        `rejects` ElaborationFailed "C" ["f", "modifier m"]
      src [modifier "m" [] [ret (lit 1), placeholder]] []
        `rejects` ElaborationFailed "C" ["modifier m"]
  , testCase "type/view-modifier-writes" $
      fromSrc [withModifiers [modifier "m" [] [var "x" =: lit 1, placeholder]]
          (contract "C" [stateVar Internal uint256 "x" Nothing]
             [mods [("m", [])] (fun "f" [] [] Public View [])] Nothing)]
        `rejects` IllTypedContract "C" ["f"]
  , testCase "type/immutable-in-modifier" $
      fromSrc [withModifiers [modifier "m" [] [var "x" =: lit 1, placeholder]]
          (contract "C" [immutable Internal uint256 "x" Nothing] []
             (Just (ctorMods [("m", [])] (ctor [] []))))]
        `rejects` IllTypedContract "C" ["modifier m", "constructor"]
  , testCase "type/placeholder-in-function, modifier-uses-function-param, aridade e nome desconhecido" $ do
      src [] [fun "f" [] [] Public Nonpayable [placeholder]] `rejects` ElaborationFailed "C" ["f"]
      fromSrc [withModifiers [modifier "m" [] [require (gt (var "x") (lit 0)), placeholder]]
          (contract "C" [] [mods [("m", [])] (fun "f" [("x", uint256)] [] Public Pure [])] Nothing)]
        `rejects` ElaborationFailed "C" ["modifier m"]
      src [modifier "m" [("a", uint256)] [placeholder]] [applied] `rejects` ElaborationFailed "C" ["f"]
      src [] [applied] `rejects` ElaborationFailed "C" ["constantes ou modificadores"]
  , testCase "type/modifier-function-same-name, restrict/shadow-modifier e shadow-modifier-param (R-SHADOW)" $ do
      src [modifier "m" [] [placeholder]] [fun "m" [] [] Public Pure []]
        `rejects` ElaborationFailed "C" ["tipos"]
      src [modifier "m" [] [placeholder]] [fun "f" [] [] Public Pure [decl uint256 "m" (lit 1)]]
        `rejects` ElaborationFailed "C" ["tipos"]
      fromSrc [withModifiers [modifier "m" [("s", uint256)] [placeholder]]
          (contract "C" [stateVar Internal uint256 "s" Nothing] [] Nothing)]
        `rejects` IllTypedContract "C" ["modifier m"]
  ]
  where
    applied = mods [("m", [])] (fun "f" [] [] Public Pure [])
    src ms fs = fromSrc [withModifiers ms (contract "C" [] fs Nothing)]
    rejects r err = case r of
      Left e -> e @?= err
      Right _ -> assertFailure "esperava erro"

-- * Crowdfund (examples/Crowdfund.sol; confirmados em ExamplesF3bCrowdfundTest)

crowdfundTests :: [TestTree]
crowdfundTests =
  [ testCase "implantação com valor: construtor payable e imutáveis" $ do
      q "seed" [] w0 @?= Success [uint 7]
      etherBalance a w0 @?= 7
      etherBalance alice w0 @?= 993
      q "beneficiary" [] w0 @?= Success [address carol]
      q "goal" [] w0 @?= Success [uint 100]
      q "deadline" [] w0 @?= Success [uint 51]
      q "held" [] w0 @?= Success [uint 7]
      q "status" [] w0 @?= Success [uint 1]
  , testCase "contribute: msg.value, evento e saldos" $ do
      let (o, w1) = callWith 30 bob a "contribute" [] w0
      o @?= Success [uint 30]
      lastEvents w1 @?= [Event a "Contributed" [address bob, uint 30, uint 30]]
      q "contributions" [address bob] w1 @?= Success [uint 30]
      q "raised" [] w1 @?= Success [uint 30]
      etherBalance a w1 @?= 37
      etherBalance bob w1 @?= 970
      q "balanceOf" [address bob] w1 @?= Success [uint 970]
      q "balanceOf" [address a] w1 @?= Success [uint 37]
  , testCase "TooSmall devolve o valor" $ do
      let (o, w1) = callWith 9 bob a "contribute" [] w0
      o @?= Reverted (RevertCustom "TooSmall(uint256,uint256)" [uint 9, uint 10])
      etherBalance bob w1 @?= 1000
      etherBalance a w1 @?= 7
  , testCase "contributeFor: a função interna lê msg.value" $ do
      let (o1, w1) = callWith 60 bob a "contributeFor" [address carol] w0
      o1 @?= Success []
      q "contributions" [address carol] w1 @?= Success [uint 60]
      q "contributions" [address bob] w1 @?= Success [uint 0]
      let (o2, w2) = callWith 40 alice a "contribute" [] w1
      o2 @?= Success [uint 100]
      q "reached" [] w2 @?= Success [bool True]
      q "status" [] w2 @?= Success [uint 2]
      etherBalance a w2 @?= 107
  , testCase "função view e getter não são payable" $ do
      let (o1, w1) = callWith 1 bob a "reached" [] w0
      o1 @?= Reverted RevertEmpty
      queryWith 1 bob a "goal" [] w0 @?= Reverted RevertEmpty
      etherBalance bob w1 @?= 1000
  , testCase "Closed depois do prazo" $ do
      queryWith 30 bob a "contribute" [] (warp 51 w0)
        @?= Reverted (RevertCustom "Closed(uint256,uint256)" [uint 51, uint 51])
      q "status" [] (warp 51 w0) @?= Success [uint 0]
  , testCase "address payable: comparação e payable(msg.sender)" $ do
      q "isBeneficiary" [address carol] w0 @?= Success [bool True]
      q "isBeneficiary" [address bob] w0 @?= Success [bool False]
      query bob a "payee" [] w0 @?= Success [address bob]
  ]
  where
    funded = deal bob 1000 (deal alice 1000 (world [crowdfund]))
    (a, w0) = case deployWith 7 alice "Crowdfund" [address carol, uint 100, uint 50] funded of
      (Success [], a', w') -> (a', w')
      (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)
    q f args = query alice a f args

-- * CoinFlip (examples/CoinFlip.sol; confirmados em ExamplesF11CoinFlipTest)

-- | Valores calculados com @cast keccak@ (Foundry), independentes do
-- interpretador: o domínio é @keccak256(abi.encode(uint256(1)))@, e o
-- compromisso, o hash do domínio, do segredo, do sal e do endereço.
coinFlipTests :: [TestTree]
coinFlipTests =
  [ testCase "constante keccak256(abi.encode(1))" $
      q "DOMAIN" [] w0 @?= Success [bytes domain]
  , testCase "commitmentOf: keccak256(abi.encodePacked(...))" $ do
      q "commitmentOf" [uint 7, bytes saltA, address alice] w0 @?= Success [bytes commitA]
      q "commitmentOf" [uint 11, bytes saltB, address bob] w0 @?= Success [bytes commitB]
      q "commitmentOf" [uint 12, bytes saltB, address bob] w0 @?= Success [bytes commitB12]
  , testCase "commit e reveal: eventos e estado" $ do
      let (o1, w1) = call alice a "commit" [bytes commitA] w0
      o1 @?= Success []
      lastEvents w1 @?= [Event a "Committed" [address alice, bytes commitA]]
      let (o2, w2) = call alice a "reveal" [uint 7, bytes saltA] w1
      o2 @?= Success []
      lastEvents w2 @?= [Event a "Revealed" [address alice, uint 7]]
      q "secrets" [address alice] w2 @?= Success [uint 7]
      q "revealed" [address alice] w2 @?= Success [bool True]
      query alice a "winner" [] w2 @?= Reverted (RevertCustom "Pending()" [])
  , testCase "reveal com o sal errado ou de outro endereço" $ do
      let (_, w1) = call alice a "commit" [bytes commitA] w0
      query alice a "reveal" [uint 7, bytes saltB] w1
        @?= Reverted (RevertCustom "BadReveal(address)" [address alice])
      query bob a "reveal" [uint 7, bytes saltA] w1
        @?= Reverted (RevertCustom "BadReveal(address)" [address bob])
      query alice a "commit" [bytes commitA] w1 @?= Reverted (RevertError "already committed")
      query carol a "commit" [bytes commitA] w0
        @?= Reverted (RevertCustom "NotPlayer(address)" [address carol])
  , testCase "vencedor pelo hash dos dois segredos" $ do
      query alice a "winner" [] (play 11 commitB) @?= Success [address alice]
      query alice a "winner" [] (play 12 commitB12) @?= Success [address bob]
  ]
  where
    domain = 0xb10e2d527612073b26eecdfd717e6a320cf44b4afac2b0732d9fcbe2b7fa0cf6
    saltA = 0x5a17a
    saltB = 0x5a17b
    commitA = 0x4760c31b285f2e7091d5e1b0464673d25ee380eeb71c8dbdd7a3f8540af983a7
    commitB = 0xc7319d566f23473af7265c1410843137dd0211f69bae18d3c395d1dc18e972c1
    commitB12 = 0x3f533d7c508d615deaaa485c4542acea7093270ac788b8747a6214bcb7451336
    (a, w0) = case deploy carol "CoinFlip" [address alice, address bob] (world [coinFlip]) of
      (Success [], a', w') -> (a', w')
      (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)
    q f args = query carol a f args
    step w (who, f, args) = case call who a f args w of
      (Success _, w') -> w'
      (o, _) -> error ("passo falhou: " <> renderOutcome o)
    play sb cb = foldl step w0
      [ (alice, "commit", [bytes commitA]), (bob, "commit", [bytes cb])
      , (alice, "reveal", [uint 7, bytes saltA]), (bob, "reveal", [uint sb, bytes saltB]) ]

-- * Profiles (examples/Profiles.sol; confirmados em ExamplesF13ProfilesTest)

profilesTests :: [TestTree]
profilesTests =
  [ testCase "constante, getters e valores iniciais" $ do
      q "VERSION" [] w0 @?= Success [stringV "profiles-1"]
      q "lastName" [] w0 @?= Success [stringV ""]
      q "count" [] w0 @?= Success [uint 0]
      q "ownerOf" [stringV ""] w0 @?= Success [address 0]
      q "profiles" [address alice] w0 @?= Success [stringV "", stringV "", uint 0]
  , testCase "register: estado, getters com chave string e o evento" $ do
      let (o1, w1) = call alice p "register" [stringV "alice", stringV "olá"] w0
      o1 @?= Success []
      lastEvents w1 @?= [Event p "Registered" [address alice, stringV "alice", stringV "olá"]]
      q "ownerOf" [stringV "alice"] w1 @?= Success [address alice]
      q "nameOf" [address alice] w1 @?= Success [stringV "alice"]
      q "profiles" [address alice] w1 @?= Success [stringV "alice", stringV "olá", uint 1]
      q "names" [uint 0] w1 @?= Success [stringV "alice"]
      q "lastName" [] w1 @?= Success [stringV "alice"]
  , testCase "nome tomado: erro customizado com string" $ do
      let w1 = step w0 (alice, "register", [stringV "alice", stringV ""])
      query bob p "register" [stringV "alice", stringV "x"] w1
        @?= Reverted (RevertCustom "NameTaken(string,address)" [stringV "alice", address alice])
  , testCase "trocar de nome libera o antigo; clear apaga o perfil" $ do
      let w2 = foldl step w0 [(alice, "register", [stringV "a", stringV "1"]), (alice, "register", [stringV "b", stringV "2"])]
      q "ownerOf" [stringV "a"] w2 @?= Success [address 0]
      q "ownerOf" [stringV "b"] w2 @?= Success [address alice]
      q "profiles" [address alice] w2 @?= Success [stringV "b", stringV "2", uint 2]
      q "count" [] w2 @?= Success [uint 2]
      let w3 = step w2 (alice, "clear", [])
      q "ownerOf" [stringV "b"] w3 @?= Success [address 0]
      q "profiles" [address alice] w3 @?= Success [stringV "", stringV "", uint 0]
      q "names" [uint 1] w3 @?= Success [stringV "b"]
  , testCase "mensagens de require e revert vindas de variáveis" $ do
      q "check" [address alice, stringV "sem perfil"] w0 @?= Reverted (RevertError "sem perfil")
      let w1 = step w0 (alice, "register", [stringV "alice", stringV ""])
      q "check" [address alice, stringV "sem perfil"] w1 @?= Success []
      q "fail" [stringV "erro é"] w0 @?= Reverted (RevertError "erro \xc3\xa9")
  , testCase "catch Error(string memory why) liga a mensagem" $ do
      q "lastError" [] wp @?= Success [stringV ""]
      let (o1, w1) = call alice pr "probe" [stringV "erro é"] wp
      o1 @?= Success []
      query alice pr "lastError" [] w1 @?= Success [stringV "erro é"]
  , testCase "strings com UTF-8 inválido atravessam a ABI" $ do
      let raw = DVal (VStr "\xff\x00a")
          w1 = step w0 (alice, "register", [raw, raw])
      q "ownerOf" [raw] w1 @?= Success [address alice]
      q "nameOf" [address alice] w1 @?= Success [raw]
  ]
  where
    src = either (error . renderTypeError) id (newWorldFromSource profilesSource)
    (p, w0) = case deploy carol "Profiles" [] src of
      (Success [], a', w') -> (a', w')
      (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)
    (pr, wp) = case deploy carol "Prober" [address p] w0 of
      (Success [], a', w') -> (a', w')
      (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)
    q f args w = query carol (if f == "lastError" then pr else p) f args w
    step w (who, f, args) = case call who p f args w of
      (Success _, w') -> w'
      (o, _) -> error ("passo falhou: " <> renderOutcome o)

-- | @examples/Pool.sol@; os mesmos valores em
-- @tests/semantica/test/ExamplesF13.t.sol@ (ExamplesF13PoolTest).
poolTests :: [TestTree]
poolTests =
  [ testCase "valores iniciais e reserva vazia" $ do
      q p "getReserves" [] w0 @?= Success [uint 0, uint 0, uint 0]
      q p "quote" [uint 100, bool True] w0 @?= Reverted (RevertCustom "Empty()" [])
      q p "swap" [uint 1, bool True] w0 @?= Reverted (RevertCustom "Empty()" [])
      q r "reservesSum" [] w0 @?= Success [uint 0]
      q r "sharesOf" [address alice] w0 @?= Success [uint 0]
  , testCase "deposit: reservas, posição e kLast" $ do
      let (o, w) = call alice p "deposit" [uint 1000, uint 2000] (warp 1000 w0)
      o @?= Success [uint 3000]
      q p "getReserves" [] w @?= Success [uint 1000, uint 2000, uint 1000]
      q p "kLast" [] w @?= Success [uint 2000000]
      q p "positions" [address alice] w @?= Success [uint 3000, uint 1000]
      q p "totalShares" [] w @?= Success [uint 3000]
      q r "sharesOf" [address alice] w @?= Success [uint 3000]
  , testCase "quote: dois retornos" $ do
      q p "quote" [uint 100, bool True] w1 @?= Success [uint 181, uint 0]
      q p "quote" [uint 1000, bool False] w1 @?= Success [uint 332, uint 3]
  , testCase "swap nos dois sentidos" $ do
      let (o2, w2) = call bob p "swap" [uint 100, bool True] (warp 2000 w1)
      o2 @?= Success [uint 181]
      lastEvents w2 @?= [Event p "Swapped" [address bob, uint 100, uint 181, bool True]]
      q p "getReserves" [] w2 @?= Success [uint 1100, uint 1819, uint 2000]
      let (o3, w3) = call bob p "swap" [uint 1000, bool False] w2
      o3 @?= Success [uint 389]
      q p "getReserves" [] w3 @?= Success [uint 711, uint 2819, uint 2000]
      q t "invariant_kNeverDecreases" [] w3 @?= Success [bool True]
  , testCase "Router: atribuição a variáveis de estado a partir de uma chamada externa" $ do
      let w2 = step (warp 2000 w1) (bob, p, "swap", [uint 100, bool True])
          (o, w3) = call alice r "preview" [uint 100, bool True] w2
      o @?= Success [uint 151]
      q r "lastOut" [] w3 @?= Success [uint 151]
      q r "lastFee" [] w3 @?= Success [uint 0]
      q r "reservesSum" [] w3 @?= Success [uint 2919]
  , testCase "TooLarge antes e depois da cotação" $ do
      q p "swap" [uint (2 ^ (112 :: Int)), bool True] w1
        @?= Reverted (RevertCustom "TooLarge(uint256)" [uint (2 ^ (112 :: Int))])
      q p "swap" [uint (2 ^ (112 :: Int) - 1), bool True] w1
        @?= Reverted (RevertCustom "TooLarge(uint256)" [uint (1000 + 2 ^ (112 :: Int) - 1)])
  ]
  where
    src = either (error . renderTypeError) id (newWorldFromSource poolSource)
    dep n args w = case deploy carol n args w of
      (Success [], a', w') -> (a', w')
      (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)
    (p, wa) = dep "Pool" [] src
    (r, wb) = dep "Router" [address p] wa
    (t, w0) = dep "PoolTest" [address p] wb
    w1 = step (warp 1000 w0) (alice, p, "deposit", [uint 1000, uint 2000])
    q a f args w = query carol a f args w
    step w (who, a, f, args) = case call who a f args w of
      (Success _, w') -> w'
      (o, _) -> error ("passo falhou: " <> renderOutcome o)

-- * Market: examples/Market.sol (F13c), confirmado em ExamplesF13.t.sol

marketTests :: [TestTree]
marketTests =
  [ testCase "valores iniciais" $ do
      q b "count" [] w0 @?= Success [uint 0]
      totals w0 @?= [uint 0, uint 0, uint 0, uint 0]
      q b "offerOf" [uint 0] w0 @?= Success [structV [address 0, uint 0, uint 0, uint 0]]
      q tr "sideOf" [uint 0] w0 @?= Success [uint 0]
      q t "invariant_conservation" [] w0 @?= Success [bool True]
  , testCase "post: evento, getter e erros de nível de arquivo" $ do
      let (o, w) = call alice b "post" [offer alice 1 5 100] w0
      o @?= Success [uint 0]
      lastEvents w @?= [Event b "Posted" [uint 0, address alice, uint 1, uint 5]]
      q b "count" [] w @?= Success [uint 1]
      totals w @?= [uint 0, uint 5, uint 5, uint 0]
      q b "offers" [uint 0] w @?= Success [address alice, uint 1, uint 5, uint 100]
      fst (call bob b "post" [offer alice 0 1 1] w)
        @?= Reverted (RevertCustom "NotMaker(uint256,address)" [uint 1, address bob])
      fst (call alice b "post" [offer alice 0 0 1] w) @?= Reverted (RevertError "empty offer")
  , testCase "Trader: a struct e o enum passam pela interface" $ do
      let w = steps w0 [(alice, tr, "buy", [uint 7, uint 30]), (alice, tr, "sell", [uint 3, uint 50])]
      fst (call alice tr "buy" [uint 7, uint 30] w0) @?= Success [uint 0]
      q tr "sideOf" [uint 0] w @?= Success [uint 0]
      q tr "sideOf" [uint 1] w @?= Success [uint 1]
      q tr "value" [uint 0] w @?= Success [uint 210]
      q tr "value" [uint 1] w @?= Success [uint 150]
      q tr "lastId" [] w @?= Success [uint 1]
      totals w @?= [uint 7, uint 3, uint 10, uint 0]
  , testCase "cancel: o erro do livro chega ao chamador" $ do
      let w = steps w0 [ (alice, tr, "buy", [uint 7, uint 30]), (alice, tr, "sell", [uint 3, uint 50])
                       , (alice, tr, "cancelLast", []) ]
      totals w @?= [uint 7, uint 0, uint 10, uint 3]
      fst (call alice tr "cancelLast" [] w)
        @?= Reverted (RevertCustom "NotMaker(uint256,address)" [uint 1, address tr])
      fst (call alice b "cancel" [uint 0] w)
        @?= Reverted (RevertCustom "NotMaker(uint256,address)" [uint 0, address alice])
      q t "invariant_conservation" [] w @?= Success [bool True]
  ]
  where
    src = either (error . renderTypeError) id (newWorldFromSource marketSource)
    dep n args w = case deploy carol n args w of
      (Success [], a', w') -> (a', w')
      (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)
    (b, wa) = dep "Book" [] src
    (tr, wb) = dep "Trader" [address b] wa
    (t, w0) = dep "BookTest" [address b] wb
    offer m side amount price = structV [address m, uint side, uint amount, uint price]
    q a f args w = query carol a f args w
    totals w = concat [ds | f <- ["openBuy", "openSell", "posted", "cancelled"], Success ds <- [q b f [] w]]
    steps = foldl (\w (who, a, f, args) -> case call who a f args w of
                                           (Success _, w') -> w'
                                           (o, _) -> error ("passo falhou: " <> renderOutcome o))

-- * Ring: examples/Ring.sol (F13d), confirmado em ExamplesF13.t.sol

ringTests :: [TestTree]
ringTests =
  [ testCase "valores iniciais" $ do
      q r "count" [] w0 @?= Success [uint 0]
      q r "pushes" [] w0 @?= Success [uint 0]
      q r "notified" [] w0 @?= Success [bool False]
      q r "average" [] w0 @?= Reverted (RevertCustom "Empty()" [])
      q r "snapshot" [] w0 @?= Success [arr [0, 0, 0, 0]]
      q r "tagWidth" [] w0 @?= Success [uint 4]
      q r "tag" [] w0 @?= Success [bytes 0x52494e47]
      q t "invariant_countFollowsPushes" [] w0 @?= Success [bool True]
  , testCase "push: janela, histórico e aviso" $ do
      let w = pushAll [10, 20, 30] w0
      q r "count" [] w @?= Success [uint 3]
      q r "sum" [] w @?= Success [uint 60]
      q r "average" [] w @?= Success [uint 20]
      q r "notified" [] w @?= Success [bool True]
      q wt "pings" [] w @?= Success [uint 3]
      q r "history" [uint 0] w @?= Success [uint 10]
      q r "history" [uint 2] w @?= Success [uint 30]
      q r "history" [uint 3] w @?= Success [uint 0]
      q r "snapshot" [] w @?= Success [arr [10, 20, 30, 0]]
  , testCase "a janela dá a volta" $ do
      let w = pushAll [1 .. 6] w0
      q r "count" [] w @?= Success [uint 4]
      q r "sum" [] w @?= Success [uint 18]
      q r "average" [] w @?= Success [uint 4]
      q r "history" [uint 5] w @?= Success [uint 6]
      q r "history" [uint 7] w @?= Success [uint 0]
      q r "snapshot" [] w @?= Success [arr [5, 6, 3, 4]]
      q t "invariant_countFollowsPushes" [] w @?= Success [bool True]
  , testCase "observador sem fallback: notified fica falso" $ do
      let (r2, w1) = dep "Ring" [address t] w0
          w2 = pushAll' r2 [1] w1
      q r2 "notified" [] w2 @?= Success [bool False]
      q r2 "count" [] w2 @?= Success [uint 1]
  ]
  where
    src = either (error . renderTypeError) id (newWorldFromSource ringSource)
    dep n args w = case deploy carol n args w of
      (Success [], a', w') -> (a', w')
      (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)
    (wt, wa) = dep "Watcher" [] src
    (r, wb) = dep "Ring" [address wt] wa
    (t, w0) = dep "RingTest" [address r] wb
    arr = DArr . map uint
    q a f args w = query carol a f args w
    pushAll = pushAll' r
    pushAll' a vs w = foldl (\wi v -> case call alice a "push" [uint v] wi of
                                       (Success _, w') -> w'
                                       (o, _) -> error ("push falhou: " <> renderOutcome o)) w vs

-- * Tuplas: o alvo de tests/semantica/test/Tuples.t.sol (TupleTarget)

tupleTarget :: Scontract
tupleTarget = contract "TupleTarget"
  [ stateVar Public uint256 "g1" (Just (lit 1))
  , stateVar Public uint256 "g2" (Just (lit 2))
  , stateVar Public uint256 "bumps" Nothing
  ]
  [ fun "two" [] [("", uint8), ("", uint8)] Internal Pure [retTup [lit 200, lit 100]]
  , fun "bump" [] [("", uint256)] External Nonpayable [st "bumps" +=: lit 1, ret (st "bumps")]
  , fun "swapValues" [("x", uint256), ("y", uint256)] [("", uint256), ("", uint256)] External Nonpayable
      [ assignTup [Just "g1", Just "g2"] (tupList [st "g2", st "g1"])
      , assignTup [Just "x", Just "y"] (tupList [var "y", var "x"])
      , retTup [add (mul (var "x") (lit 10)) (var "y"), add (mul (st "g1") (lit 10)) (st "g2")]
      ]
  , fun "orderAssign" [("z", uint256), ("x", uint256)] [("p", uint256), ("q", uint256)] External Pure
      [assignTup [Just "p", Just "q"] (tupList [divE (lit 1) (var "z"), add (var "x") (lit 1)])]
  , fun "orderDecl" [("z", uint256), ("x", uint256)] [("", uint256)] External Pure
      [ declTup [Just ("p", uint256), Just ("q", uint256)] (tupList [divE (lit 1) (var "z"), add (var "x") (lit 1)])
      , ret (add (var "p") (var "q"))
      ]
  , fun "orderReturn" [("z", uint256), ("x", uint256)] [("", uint256), ("", uint256)] External Pure
      [retTup [divE (lit 1) (var "z"), add (var "x") (lit 1)]]
  , fun "convert" [] [("", uint256)] External Pure
      [ declTup [Just ("p", uint256), Just ("q", uintN 16)] (tupCall (callE "two" []))
      , ret (add (var "p") (var "q"))
      ]
  , fun "omitted" [] [("a", uint256)] External Nonpayable
      [assignTup [Just "a", Nothing] (tupList [lit 1, extCall thisE "bump" []])]
  , fun "namedReturns" [] [("a", uint256), ("b", uint256)] External Pure
      [var "a" =: lit 1, var "b" =: lit 2, retTup [var "b", var "a"]]
  ]
  Nothing

tupleFactTests :: [TestTree]
tupleFactTests =
  [ testCase "Tuples.t.sol: test_tupleSwapValues" $
      fst (call alice t "swapValues" [uint 3, uint 4] w0) @?= Success [uint 43, uint 21]
  , testCase "Tuples.t.sol: test_tupleComponentsLeftToRight" $ do
      let mx = uint (2 ^ (256 :: Int) - 1)
      q "orderAssign" [uint 0, mx] @?= Reverted (RevertPanic 0x12)
      q "orderDecl" [uint 0, mx] @?= Reverted (RevertPanic 0x12)
      q "orderReturn" [uint 0, mx] @?= Reverted (RevertPanic 0x12)
  , testCase "Tuples.t.sol: test_tupleDeclConversion" $
      q "convert" [] @?= Success [uint 300]
  , testCase "Tuples.t.sol: test_tupleOmittedEvaluated" $ do
      let (o, w1) = call alice t "omitted" [] w0
      o @?= Success [uint 1]
      query alice t "bumps" [] w1 @?= Success [uint 1]
  , testCase "Tuples.t.sol: test_tupleReturnBeforeWrite" $
      q "namedReturns" [] @?= Success [uint 2, uint 1]
  ]
  where
    src = either (error . renderTypeError) id (fromSrc [tupleTarget])
    (t, w0) = case deploy alice "TupleTarget" [] src of
      (Success [], a', w') -> (a', w')
      (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)
    q f args = query alice t f args w0

-- * Nível de arquivo e nomes qualificados: tests/semantica/test/FileLevel.t.sol (F13c)

fileLevelFacts :: Sprogram
fileLevelFacts = fileProgram [] [] [] [customError "Denied" [uint256]]
  [ withEvents [event "Seen" [(uint256, True), (uint8, False)]] [customError "Missing" [uint256]]
      $ interfaceT "IFacts" [] [enum "Kind" ["A", "B"]]
          [extFun "kind" [] [("", named (qualified "IFacts" "Kind"))] View]
  , contract "WideKind" [stateVar Public uint8 "k" Nothing]
      [ fun "setK" [("v", uint8)] [] External Nonpayable [st "k" =: var "v"]
      , fun "kind" [] [("", uint8)] External View [ret (st "k")] ]
      Nothing
  , withEvents [] [customError "Missing" [addressT]]
      $ contract "FileLevelTarget" []
          [ fun "revertQualified" [("id", uint256)] [] External Pure
              [revertE (qualified "IFacts" "Missing") [var "id"]]
          , fun "requireQualified" [("id", uint256)] [] External Pure
              [requireE (eq (var "id") (lit 0)) (qualified "IFacts" "Missing") [var "id"]]
          , fun "revertFile" [("c", uint256)] [] External Pure [revertE "Denied" [var "c"]]
          , fun "revertOwn" [] [] External View [revertE "Missing" [sender]]
          , fun "emitQualified" [("id", uint256)] [] External Nonpayable
              [emit (qualified "IFacts" "Seen") [var "id", lit 7]]
          , fun "readKind" [("w", named "IFacts")] [("", uint256)] External View
              [ret (conv uint256 (extCall (var "w") "kind" []))] ]
          Nothing ]

fileLevelFactTests :: [TestTree]
fileLevelFactTests =
  [ testCase "FileLevel.t.sol: test_qualifiedErrorSelector" $ do
      q "revertQualified" [uint 5] @?= Reverted (RevertCustom "Missing(uint256)" [uint 5])
      q "requireQualified" [uint 6] @?= Reverted (RevertCustom "Missing(uint256)" [uint 6])
      q "revertFile" [uint 7] @?= Reverted (RevertCustom "Denied(uint256)" [uint 7])
      q "revertOwn" [] @?= Reverted (RevertCustom "Missing(address)" [address alice])
  , testCase "FileLevel.t.sol: test_qualifiedEventTopic" $ do
      let (o, w1) = call alice t "emitQualified" [uint 9] w0
      o @?= Success []
      lastEvents w1 @?= [Event t "IFacts.Seen" [uint 9, uint 7]]
      -- a assinatura do evento (primeiro tópico) usa o nome simples
      I.baseName "IFacts.Seen" @?= "Seen"
  , testCase "FileLevel.t.sol: test_enumReturnDecoding" $ do
      let (wk, w1) = dep "WideKind" w0
          (_, w2) = call alice wk "setK" [uint 1] w1
          (_, w3) = call alice wk "setK" [uint 2] w2
      query alice t "readKind" [address wk] w2 @?= Success [uint 1]
      query alice t "readKind" [address wk] w3 @?= Reverted RevertEmpty
  ]
  where
    src = either (error . renderTypeError) id (newWorldFromSource fileLevelFacts)
    dep n w = case deploy alice n [] w of
      (Success [], a', w') -> (a', w')
      (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)
    (t, w0) = dep "FileLevelTarget" src
    q f args = query alice t f args w0

-- * Chamada de baixo nível com o resultado numa variável de estado (F13d):
-- tests/semantica/test/Calls.t.sol, test_lowLevelStateTarget

lowStateTests :: [TestTree]
lowStateTests =
  [ testCase "Calls.t.sol: test_lowLevelStateTarget" $ do
      let (o1, w1) = call alice ls "ping" [address clearer] w0
      o1 @?= Success []
      query alice ls "flag" [] w1 @?= Success [bool True]
      let (_, w2) = call alice ls "ping" [address failing] w1
      query alice ls "flag" [] w2 @?= Success [bool False]
      let (_, w3) = call alice ls "ping" [address 0xE0A] w2
      query alice ls "flag" [] w3 @?= Success [bool True]
  ]
  where
    prog =
      [ contract "LowState" [stateVar Public boolT "flag" Nothing]
          [ fun "ping" [("a", addressT)] [] External Nonpayable [lowCall (LtSet "flag") (var "a") Nothing]
          , fun "setFlag" [("v", boolT)] [] External Nonpayable [st "flag" =: var "v"] ]
          Nothing
      , withFallback True [extS (conv (named "LowState") sender) "setFlag" [litBool False]]
          (contract "FlagClearer" [] [] Nothing)
      , withFallback True [revert0] (contract "FlagFailing" [] [] Nothing) ]
    src = either (error . renderTypeError) id (fromSrc prog)
    dep n w = case deploy alice n [] w of
      (Success [], a', w') -> (a', w')
      (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)
    (ls, wa) = dep "LowState" src
    (clearer, wb) = dep "FlagClearer" wa
    (failing, w0) = dep "FlagFailing" wb

-- * b.length de bytesM (F13d): tests/semantica/test/Arithmetic.t.sol,
-- test_bytesLengthEvaluatesOperand

bytesLengthTests :: [TestTree]
bytesLengthTests =
  [ testCase "Arithmetic.t.sol: test_bytesLengthEvaluatesOperand" $ do
      let (o, w1) = call alice t "lengthOfCall" [] w0
      o @?= Success [uint 2]
      query alice t "lengthCalls" [] w1 @?= Success [uint 1]
      query alice t "lengthOfQuotient" [uint 6, uint 3] w0 @?= Success [uint 2]
      query alice t "lengthOfQuotient" [uint 1, uint 0] w0 @?= Reverted (RevertPanic 0x12)
      -- dentro de unchecked e sobre um bytes32
      query alice t "lengthUnchecked" [bytes 7] w0 @?= Success [uint 32]
  ]
  where
    b2 = bytesN 2
    prog =
      [ contract "BytesLength" [stateVar Public uint256 "lengthCalls" Nothing]
          [ fun "bump" [] [("", b2)] Internal Nonpayable [st "lengthCalls" +=: lit 1, ret (hex 4 0x1234)]
          , fun "lengthOfCall" [] [("", uint8)] External Nonpayable [ret (lengthE (callE "bump" []))]
          , fun "lengthOfQuotient" [("x", uintN 16), ("y", uintN 16)] [("", uint8)] External Pure
              [ret (lengthE (conv b2 (divE (var "x") (var "y"))))]
          , fun "lengthUnchecked" [("b", bytesN 32)] [("", uint8)] External Pure
              [unchecked [ret (lengthE (var "b"))]] ]
          Nothing ]
    src = either (error . renderTypeError) id (fromSrc prog)
    (t, w0) = case deploy alice "BytesLength" [] src of
      (Success [], a', w') -> (a', w')
      (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)

-- * string: o alvo de tests/semantica/test/Strings.t.sol (StringTarget)

stringTarget :: Scontract
stringTarget = withEvents [event "Tagged" [(stringT, True), (stringT, False)]] []
  $ contractT "StringTarget" [struct "Item" [("label", stringT), ("qty", uint256)]] []
  [ stateVar Public stringT "g" (Just (litStr "x"))
  , stateVar Public stringT "h" Nothing
  , stateVar Public (named "Item") "item" Nothing
  , stateVar Public (dynArray stringT) "list" Nothing
  , stateVar Public (mapping stringT uint256) "byKey" Nothing
  ]
  [ fun "copyOnAssign" [] [("", str)] External Nonpayable
      [decl str "m" (st "g"), st "g" =: litStr "y", ret (var "m")]
  , fun "storageCopies" [] [("", str)] External Nonpayable
      [ st "h" =: st "g", st "g" =: litStr "z", field (st "item") "label" =: st "h"
      , decl (memory (named "Item")) "it" (st "item"), field (st "item") "label" =: litStr "w"
      , ret (field (var "it") "label") ]
  , fun "deleteString" [] [("", str)] External Nonpayable
      [ st "g" =: litStr "abc", delete (st "g"), field (st "item") "label" =: litStr "lbl"
      , delete (st "item"), ret (st "g") ]
  , fun "popClears" [] [("", str)] External Nonpayable
      [ push (st "list") (litStr "uma string longa, com mais de trinta e dois bytes")
      , pop (st "list"), push0 (st "list"), ret (st "list" ! lit 0) ]
  , fun "keys" [] [("", uint256)] External Nonpayable
      [ st "byKey" ! litStr "a" =: lit 1, st "byKey" ! litStr "a\x00" =: lit 2
      , st "byKey" ! litStr "" =: lit 3
      , ret (add (add (mul (st "byKey" ! litStr "a") (lit 100)) (mul (st "byKey" ! litStr "a\x00") (lit 10)))
                 (st "byKey" ! litStr "")) ]
  , fun "bytesFromLiteral" [] [("", bytesN 4)] External Pure
      [decl (bytesN 4) "b" (litStr "ab"), ret (var "b")]
  , fun "echo" [("s", str)] [("", str)] External Pure [ret (var "s")]
  , fun "fail" [("reason", str)] [] External Pure [revertMsgE (var "reason")]
  , fun "catchReason" [("reason", str)] [("", str)] External View
      [ tryCall thisE "fail" Nothing [var "reason"] [] [ret (litStr "")]
          noCatch {catchError = Just (Just "why", [ret (var "why")])} ]
  , fun "bad" [] [("", str)] Internal Pure [revertMsg "message evaluated"]
  , fun "requireEvaluatesMessage" [] [] External Pure [requireMsgE (litBool True) (callE "bad" [])]
  , fun "tag" [("t", str), ("note", str)] [] External Nonpayable [emit "Tagged" [var "t", var "note"]]
  ]
  Nothing
  where
    str = memory stringT

stringFactTests :: [TestTree]
stringFactTests =
  [ testCase "Strings.t.sol: test_stringCopyOnAssign" $ do
      let (o, w1) = call alice t "copyOnAssign" [] w0
      o @?= Success [stringV "x"]
      q "g" [] w1 @?= Success [stringV "y"]
  , testCase "Strings.t.sol: test_stringStorageCopies" $ do
      let (o, w1) = call alice t "storageCopies" [] w0
      o @?= Success [stringV "x"]
      q "h" [] w1 @?= Success [stringV "x"]
      q "g" [] w1 @?= Success [stringV "z"]
      q "item" [] w1 @?= Success [stringV "w", uint 0]
  , testCase "Strings.t.sol: test_deleteString" $ do
      let (o, w1) = call alice t "deleteString" [] w0
      o @?= Success [stringV ""]
      q "item" [] w1 @?= Success [stringV "", uint 0]
  , testCase "Strings.t.sol: test_popClearsString" $
      fst (call alice t "popClears" [] w0) @?= Success [stringV ""]
  , testCase "Strings.t.sol: test_stringKeys" $ do
      let (o, w1) = call alice t "keys" [] w0
      o @?= Success [uint 123]
      q "byKey" [stringV "a"] w1 @?= Success [uint 1]
      q "byKey" [DVal (VStr "a\x00")] w1 @?= Success [uint 2]
      q "byKey" [stringV ""] w1 @?= Success [uint 3]
  , testCase "Strings.t.sol: test_bytesFromStringLiteral" $
      q "bytesFromLiteral" [] w0 @?= Success [bytes 0x61620000]
  , testCase "Strings.t.sol: test_invalidUtf8Argument" $
      q "echo" [DVal (VStr "\xff\x00\xe0")] w0 @?= Success [DVal (VStr "\xff\x00\xe0")]
  , testCase "Strings.t.sol: test_revertReasonVariable" $
      q "fail" [stringV "motivo é"] w0 @?= Reverted (RevertError "motivo \xc3\xa9")
  , testCase "Strings.t.sol: test_catchErrorReason" $
      q "catchReason" [stringV "why"] w0 @?= Success [stringV "why"]
  , testCase "Strings.t.sol: test_requireEvaluatesMessage" $
      q "requireEvaluatesMessage" [] w0 @?= Reverted (RevertError "message evaluated")
  , testCase "Strings.t.sol: test_indexedStringTopic" $ do
      let (o, w1) = call alice t "tag" [stringV "abc", stringV "note"] w0
      o @?= Success []
      lastEvents w1 @?= [Event t "Tagged" [stringV "abc", stringV "note"]]
  , testCase "Strings.t.sol: test_stringGetterOutOfRange" $
      q "list" [uint 0] w0 @?= Reverted RevertEmpty
  ]
  where
    (t, w0) = case deploy alice "StringTarget" [] (either (error . renderTypeError) id (fromSrc [stringTarget])) of
      (Success [], a', w') -> (a', w')
      (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)
    q f args = query alice t f args

-- * Vault (examples/Vault.sol; confirmados em ExamplesF3bVaultTest)

vaultTests :: [TestTree]
vaultTests =
  [ testCase "tipos de contrato em imutáveis e parâmetros" $ do
      query alice s "vault" [] w0 @?= Success [address v]
      query alice t "vault" [] w0 @?= Success [address v]
  , testCase "depósito com valor por uma chamada externa" $ do
      query alice v "balances" [address s] w1 @?= Success [uint 100]
      query alice v "totalDeposits" [] w1 @?= Success [uint 100]
      etherBalance v w1 @?= 100
      etherBalance alice w1 @?= 900
      etherBalance s w1 @?= 0
  , testCase "saque: pagamento pelo gancho do chamador e evento" $ do
      let (o, w2) = call alice s "take" [uint 30] w1
      o @?= Success []
      lastEvents w2 @?= [Event v "Withdrawn" [address s, uint 30]]
      query alice s "received" [] w2 @?= Success [uint 30]
      query alice v "balances" [address s] w2 @?= Success [uint 70]
      etherBalance s w2 @?= 30
      etherBalance v w2 @?= 70
      query alice s "saved" [] w2 @?= Success [uint 70]
      query alice s "savedViaThis" [] w2 @?= Success [uint 70]
  , testCase "erro customizado do chamado propagado pelo chamador" $
      query alice s "take" [uint 101] w1
        @?= Reverted (RevertCustom "Insufficient(uint256,uint256)" [uint 100, uint 101])
  , testCase "saque de uma EOA: o gancho não tem código" $
      query alice v "withdraw" [uint 0] w1 @?= Reverted RevertEmpty
  , testCase "reentrância: a segunda retirada vê o saldo já debitado e tudo reverte" $ do
      let (o, w2) = callWith 10 bob t "attack" [] w1
      o @?= Reverted (RevertCustom "Insufficient(uint256,uint256)" [uint 0, uint 10])
      etherBalance bob w2 @?= 1000
      query alice t "stolen" [] w2 @?= Success [uint 0]
      etherBalance v w2 @?= 100
  , testCase "reentrância com valor 0: eventos na ordem de execução" $ do
      let (o, w2) = call bob t "attack" [] w1
      o @?= Success []
      lastEvents w2 @?= [Event v "Withdrawn" [address t, uint 0], Event v "Withdrawn" [address t, uint 0]]
      query alice t "reentries" [] w2 @?= Success [uint 1]
  ]
  where
    src = either (error . renderTypeError) id (newWorldFromSource vaultSource)
    funded = deal alice 1000 (deal bob 1000 src)
    (v, wv) = deployedAt alice "Vault" [] funded
    (s, ws) = deployedAt alice "Saver" [address v] wv
    (t, w0) = deployedAt alice "Attacker" [address v] ws
    w1 = case callWith 100 alice s "save" [] w0 of
      (Success [], w') -> w'
      (o, _) -> error ("save falhou: " <> renderOutcome o)

deployedAt :: Address -> String -> [Dval] -> World -> (Address, World)
deployedAt from n args w = case deploy from n args w of
  (Success [], a, w') -> (a, w')
  (o, _, _) -> error ("implantação de " <> n <> " falhou: " <> renderOutcome o)

-- * Chamadas externas (tests/semantica/test/ExternalCalls.t.sol)

extCallTests :: [TestTree]
extCallTests =
  [ testCase "ExternalCalls.t.sol: test_crossTypeDecoding" $ do
      let (w, wd) = deployedAt alice "Wide" [] w0
          q f = query alice ec f [address w] wd
      q "crossNeg" @?= Success [uint (2 ^ (256 :: Int) - 1)]
      q "crossYes" @?= Success [uint 1]
      q "crossBytes" @?= Success [uint (0xab * 2 ^ (248 :: Int))]
      q "crossBool" @?= Reverted RevertEmpty
      q "crossSigned" @?= Success [int (-1)]
      q "crossBytes2" @?= Success [bytes 0xab00]
      q "crossNarrow" @?= Reverted RevertEmpty
  , testCase "ExternalCalls.t.sol: test_staticWrites" $ do
      let (t, wt) = deployedAt alice "StaticTarget" [] w0
          q f = query alice ec f [address t] wt
      q "sPush" @?= Reverted RevertEmpty
      q "sPop" @?= Reverted RevertEmpty
      q "sDelete" @?= Reverted RevertEmpty
      q "sPopEmpty" @?= Reverted (RevertPanic 0x31)
  , testCase "ExternalCalls.t.sol: test_staticInherited" $ do
      let (t, w1) = deployedAt alice "StaticTarget" [] w0
          (wr, w2) = deployedAt alice "Writer" [] w1
          (p, w3) = deployedAt alice "Payee" [] w2
          w4 = deal t 100 w3
      query alice ec "sNested" [address t, address wr] w4 @?= Reverted RevertEmpty
      query alice t "nested" [address wr] w4 @?= Success [uint 1]
      query alice ec "sNestedPay" [address t, address p] w4 @?= Reverted RevertEmpty
      query alice t "nestedPay" [address p] w4 @?= Success [uint 1]
  , testCase "ExternalCalls.t.sol: test_reentrancyState" $ do
      let (r, w1) = deployedAt alice "Reentered" [] w0
          (p, w2) = deployedAt alice "Peeker" [] w1
      query alice r "outer" [address p] w2 @?= Success [uint 1111]
  , testCase "ExternalCalls.t.sol: test_externalMemoryCopy" $ do
      let (m, w1) = deployedAt alice "Mutator" [] w0
      query alice ec "copy" [address m] w1 @?= Success [uint 9]
  , testCase "ExternalCalls.t.sol: test_signatureMismatch" $ do
      let (sg, w1) = deployedAt alice "Sig" [] w0
      query alice ec "sigNarrow" [address sg] w1 @?= Reverted RevertEmpty
      query alice ec "sigContract" [address sg] w1 @?= Success [address sg]
  , testCase "corpus: accept/35-external-calls.sol" $
      assertRight (fromSrc corpusExt)
  , testCase "corpus: tipos de outro contrato, interface mal formada" $ do
      rejectsElab (fromSrc [otherStruct, useOther])
      errOf (fromSrc [interface "I" [fun "g" [] [] Public Nonpayable []]])
        @?= Just (InvalidInterfaces ["I"])
      errOf (fromSrc [interface "I" [extFun "g" [] [] Nonpayable], contract "I" [] [] Nothing])
        @?= Just (DuplicateContracts ["I"])
  , testCase "corpus: type/contract-*, pure-calls-external-view, external-unknown-function" $
      mapM_ (\(n, src) -> assertBool n (isLeft (fromSrc (iface2 : src))))
        [ ("contract-from-uint160", [g [("a", uintN 160)] (named "I") (conv (named "I") (var "a"))])
        , ("contract-to-uint160", [g [("a", named "I")] (uintN 160) (conv (uintN 160) (var "a"))])
        , ("contract-implicit-address", [g [("a", named "I")] addressT (var "a")])
        , ("contract-to-other-contract", [ifaceJ, g [("a", named "I")] (named "J") (conv (named "J") (var "a"))])
        , ("contract-compare-other", [ifaceJ, g [("a", named "I"), ("b", named "J")] boolT (eq (var "a") (var "b"))])
        , ("contract-compare-address", [g [("a", named "I"), ("b", addressT)] boolT (eq (var "a") (var "b"))])
        , ("contract-from-literal", [g [] (named "I") (conv (named "I") (lit 0))])
        , ("pure-calls-external-view", [g [("a", named "I")] uint256 (extCall (var "a") "v" [])])
        , ("external-unknown-function", [g [("a", named "I")] uint256 (extCall (var "a") "h" [])]) ]
  , testCase "type checker: valor exige payable, view não chama função que escreve" $ do
      rejectsTc (fromSrc [iface, caller [extS (conv (named "I") sender) "w" []] View])
      rejectsElab (fromSrc [iface, caller [extSV (conv (named "I") sender) "w" (lit 1) []]
                                                 Nonpayable])
      assertRight (fromSrc [iface, caller [extS (conv (named "I") sender) "w" []] Nonpayable])
  ]
  where
    src = either (error . renderTypeError) id (fromSrc extFacts)
    (ec, w0) = deployedAt alice "ExtCaller" [] (deal alice 1000 src)
    assertRight r = case r of
      Right _ -> pure ()
      Left e -> assertFailure (renderTypeError e)
    errOf = either Just (const Nothing)
    rejectsElab r = case r of
      Left (ElaborationFailed _ _) -> pure ()
      other -> assertFailure ("esperava erro de elaboração: " <> either renderTypeError (const "aceito") other)
    rejectsTc r = case r of
      Left (IllTypedContract _ _) -> pure ()
      other -> assertFailure ("esperava erro de tipo: " <> either renderTypeError (const "aceito") other)
    iface = interface "I" [extFun "w" [] [] Nonpayable]
    iface2 = interface "I" [extFun "v" [] [("", uint256)] View]
    ifaceJ = interface "J" [extFun "v" [] [("", uint256)] View]
    g ps rt e = contract "C" [] [fun "g" ps [("", rt)] Public Pure [ret e]] Nothing
    isLeft = either (const True) (const False)
    caller body m = contract "C" [] [fun "f" [] [] External m body] Nothing
    otherStruct = contractT "D" [struct "S" [("a", uint256)]] [] []
      [fun "g" [("s", memory (named "S"))] [] External Nonpayable []] Nothing
    useOther = contract "E" [] [fun "f" [("d", named "D")] [] External Nonpayable
      [extS (var "d") "g" [var "d"]]] Nothing

-- | Os contratos de tests/semantica/test/ExternalCalls.t.sol (sem a herança de interface,
-- que não está no MiniSol).
extFacts :: [Scontract]
extFacts =
  [ contract "Wide" []
      [ fun "neg" [] [("", intN 8)] External Pure [ret (neg (lit 1))]
      , fun "yes" [] [("", boolT)] External Pure [ret (litBool True)]
      , fun "b1" [] [("", bytesN 1)] External Pure [ret (hex 2 0xab)]
      , fun "two" [] [("", uint256)] External Pure [ret (lit 2)] ]
      Nothing
  , interface "IWide"
      [ extFun "neg" [] [("", uint256)] Nonpayable, extFun "yes" [] [("", uint256)] Nonpayable
      , extFun "b1" [] [("", uint256)] Nonpayable, extFun "two" [] [("", boolT)] Nonpayable ]
  , interface "IWideSigned"
      [ extFun "neg" [] [("", intN 16)] Nonpayable, extFun "b1" [] [("", bytesN 2)] Nonpayable ]
  , interface "IWideNarrow" [extFun "b1" [] [("", uint8)] Nonpayable]
  , contract "StaticTarget"
      [ stateVar Internal (dynArray uint256) "full" Nothing
      , stateVar Internal (dynArray uint256) "empty" Nothing
      , stateVar Internal uint256 "x" Nothing ]
      [ fun "doPush" [] [("", uint256)] External Nonpayable [push (st "full") (lit 2), ret (lit 1)]
      , fun "doPop" [] [("", uint256)] External Nonpayable [pop (st "full"), ret (lit 1)]
      , fun "popEmpty" [] [("", uint256)] External Nonpayable [pop (st "empty"), ret (lit 1)]
      , fun "doDelete" [] [("", uint256)] External Nonpayable [delete (st "x"), ret (lit 1)]
      , fun "nested" [("w", named "IWriter")] [("", uint256)] External Nonpayable
          [ret (extCall (var "w") "write" [])]
      , fun "nestedPay" [("p", named "IPayee")] [("", uint256)] External Nonpayable
          [ret (extCallV (var "p") "take" (lit 1) [])] ]
      (Just (ctor [] [push (st "full") (lit 1)]))
  , interface "IStaticTarget"
      [ extFun "doPush" [] [("", uint256)] View, extFun "doPop" [] [("", uint256)] View
      , extFun "popEmpty" [] [("", uint256)] View, extFun "doDelete" [] [("", uint256)] View
      , extFun "nested" [("w", named "IWriter")] [("", uint256)] View
      , extFun "nestedPay" [("p", named "IPayee")] [("", uint256)] View ]
  , interface "IWriter" [extFun "write" [] [("", uint256)] Nonpayable]
  , contract "Writer" [stateVar Public uint256 "n" Nothing]
      [fun "write" [] [("", uint256)] External Nonpayable [st "n" +=: lit 1, ret (st "n")]] Nothing
  , interface "IPayee" [extFun "take" [] [("", uint256)] Payable]
  , contract "Payee" [] [fun "take" [] [("", uint256)] External Payable [ret msgValue]] Nothing
  , contract "Reentered" [stateVar Public uint256 "n" Nothing]
      [ fun "outer" [("p", named "IPeeker")] [("", uint256)] External Nonpayable
          [ st "n" =: lit 1
          , decl uint256 "seen" (extCall (var "p") "peek" [thisE])
          , ret (add (mul (var "seen") (lit 100)) (st "n")) ]
      , fun "bump" [] [] External Nonpayable [st "n" +=: lit 10] ]
      Nothing
  , interface "IPeeker" [extFun "peek" [("r", named "Reentered")] [("", uint256)] Nonpayable]
  , contract "Peeker" []
      [ fun "peek" [("r", named "Reentered")] [("", uint256)] External Nonpayable
          [extS (var "r") "bump" [], ret (extCall (var "r") "n" [])] ]
      Nothing
  , contract "Mutator" []
      [ fun "mutate" [("xs", memory (dynArray uint256))] [("", uint256)] External Pure
          [var "xs" ! lit 0 =: lit 9, ret (var "xs" ! lit 0)] ]
      Nothing
  , contract "Sig" []
      [ fun "g" [("v", uint256)] [("", uint256)] External Pure [ret (var "v")]
      , fun "h" [("a", addressT)] [("", addressT)] External Pure [ret (var "a")] ]
      Nothing
  , interface "ISig"
      [ extFun "g" [("v", uint8)] [("", uint256)] Nonpayable
      , extFun "h" [("a", named "ISig")] [("", addressT)] Nonpayable ]
  , contract "ExtCaller" []
      ( [ through n "IWide" t | (n, f, t) <- [ ("crossNeg", "neg", uint256), ("crossYes", "yes", uint256)
                                             , ("crossBytes", "b1", uint256), ("crossBool", "two", boolT) ]
                              , let through nm i rt = fun nm [("w", named i)] [("", rt)] External Nonpayable
                                                        [ret (extCall (var "w") f [])] ]
        <> [ fun "crossSigned" [("w", named "IWideSigned")] [("", intN 16)] External Nonpayable
               [ret (extCall (var "w") "neg" [])]
           , fun "crossBytes2" [("w", named "IWideSigned")] [("", bytesN 2)] External Nonpayable
               [ret (extCall (var "w") "b1" [])]
           , fun "crossNarrow" [("w", named "IWideNarrow")] [("", uint8)] External Nonpayable
               [ret (extCall (var "w") "b1" [])] ]
        <> [ fun n [("t", named "IStaticTarget")] [("", uint256)] External View
               [ret (extCall (var "t") f [])]
           | (n, f) <- [("sPush", "doPush"), ("sPop", "doPop"), ("sPopEmpty", "popEmpty"), ("sDelete", "doDelete")] ]
        <> [ fun "sNested" [("t", named "IStaticTarget"), ("w", named "IWriter")] [("", uint256)] External View
               [ret (extCall (var "t") "nested" [var "w"])]
           , fun "sNestedPay" [("t", named "IStaticTarget"), ("p", named "IPayee")] [("", uint256)] External View
               [ret (extCall (var "t") "nestedPay" [var "p"])]
           , fun "copy" [("m", named "Mutator")] [("", uint256)] External Pure
               [ decl (memory (dynArray uint256)) "a" (new uint256 (lit 1))
               , decl uint256 "r" (extCall (var "m") "mutate" [var "a"])
               , ret (add (mul (var "a" ! lit 0) (lit 10)) (var "r")) ]
           , fun "sigNarrow" [("s", named "ISig")] [("", uint256)] External Nonpayable
               [ret (extCall (var "s") "g" [lit 7])]
           , fun "sigContract" [("s", named "ISig")] [("", addressT)] External Nonpayable
               [ret (extCall (var "s") "h" [var "s"])] ] )
      Nothing
  ]

-- | tests/minisol/accept/35-external-calls.sol.
corpusExt :: [Scontract]
corpusExt =
  [ interface "ICounter"
      [ extFun "increment" [] [] Nonpayable, extFun "deposit" [] [] Payable
      , extFun "count" [] [("", uint256)] View ]
  , contract "Counter"
      [stateVar Public uint256 "count" Nothing, stateVar Public uint256 "received" Nothing]
      [ fun "increment" [] [] External Nonpayable [st "count" +=: lit 1]
      , fun "deposit" [] [] External Payable [st "received" +=: msgValue]
      , fun "self" [] [("", named "Counter")] External View [ret thisE] ]
      Nothing
  , contract "Caller" [stateVar Public (named "ICounter") "target" Nothing]
      [ fun "bump" [] [("", uint256)] Public Nonpayable
          [extS (st "target") "increment" [], ret (extCall (st "target") "count" [])]
      , fun "fund" [] [] Public Payable [extSV (st "target") "deposit" msgValue []]
      , fun "asContract" [("a", addressT)] [("", uint256)] Public View
          [ret (extCall (conv (named "ICounter") (var "a")) "count" [])]
      , fun "asAddress" [] [("", addressT)] Public View [ret (conv addressT (st "target"))]
      , fun "same" [("a", named "ICounter")] [("", boolT)] Public View [ret (eq (var "a") (st "target"))] ]
      (Just (ctor [("t", named "ICounter")] [st "target" =: var "t"]))
  ]

-- * Bank (examples/Bank.sol; confirmados em Examples.t.sol, test_vulnerableBank e test_bank)

bankTests :: [TestTree]
bankTests =
  [ testCase "Examples.t.sol: test_vulnerableBank (5 reentradas drenam 6 ether)" $ do
      let (b, w1) = deployedAt alice "VulnerableBank" [] w0
          (k, w2) = deployedAt alice "Attacker" [address b] w1
          (o1, w3) = callWith (5 * eth) vic b "deposit" [] w2
          (o2, w4) = callWith eth mal k "attack" [] w3
      o1 @?= Success []
      o2 @?= Success []
      etherBalance b w4 @?= 0
      etherBalance k w4 @?= 6 * eth
      query alice k "reentries" [] w4 @?= Success [uint 5]
      query alice b "balances" [address vic] w4 @?= Success [uint (5 * eth)]
      query alice b "balances" [address k] w4 @?= Success [uint 0]
      length (lastEvents w4) @?= 7
  , testCase "Examples.t.sol: test_bank (o ataque reverte com TransferFailed)" $ do
      let (b, w1) = deployedAt alice "Bank" [] w0
          (k, w2) = deployedAt alice "Attacker" [address b] w1
          (_, w3) = callWith (5 * eth) vic b "deposit" [] w2
          (o, w4) = callWith eth mal k "attack" [] w3
      o @?= Reverted (RevertCustom "TransferFailed()" [])
      etherBalance b w4 @?= 5 * eth
      etherBalance k w4 @?= 0
      etherBalance mal w4 @?= 10 * eth
      query alice k "reentries" [] w4 @?= Success [uint 0]
  , testCase "saque comum pelo banco correto e transação com dados vazios para o atacante" $ do
      let (b, w1) = deployedAt alice "Bank" [] w0
          (k, w2) = deployedAt alice "Attacker" [address b] w1
          (_, w3) = callWith 50 vic b "deposit" [] w2
          (o1, w4) = call vic b "withdraw" [] w3
      o1 @?= Success []
      etherBalance vic w4 @?= 10 * eth
      query alice b "balances" [address vic] w4 @?= Success [uint 0]
      let (o2, w5) = send 7 vic k w4
      o2 @?= Success []
      etherBalance k w5 @?= 7
      query alice k "reentries" [] w5 @?= Success [uint 0]
  ]
  where
    eth = 10 ^ (18 :: Int)
    vic = bob
    mal = carol
    src = either (error . renderTypeError) id (newWorldFromSource bankSource)
    w0 = deal vic (10 * eth) (deal mal (10 * eth) src)

-- * try, chamada de baixo nível, receive e fallback (tests/semantica/test/Calls.t.sol)

lowTryTests :: [TestTree]
lowTryTests =
  [ testCase "Calls.t.sol: test_tryCatch" $ do
      let q f = query alice c f [] w0
      q "tryError" @?= Success [uint 1]
      q "tryPanic" @?= Success [uint 2]
      query alice c "code" [] (snd (call alice c "tryPanic" [] w0)) @?= Success [uint 0x12]
      q "tryCustomAll" @?= Success [uint 3]
      q "tryCustomRethrow" @?= Reverted (RevertCustom "Custom(uint256)" [uint 7])
      q "tryEmpty" @?= Success [uint 4]
      q "trySuccessBlockReverts" @?= Reverted (RevertError "in success block")
      let (o, w1) = call alice c "tryError" [] w0
      o @?= Success [uint 1]
      query alice t "stored" [] w1 @?= Success [uint 0]
  , testCase "Calls.t.sol: test_value e test_staticCall (falhas capturáveis)" $ do
      query alice c "tryPayTarget" [uint 100] w0 @?= Success [uint 77]
      query alice c "tryPayTarget" [uint 3] w0 @?= Success [uint 3]
      query alice c "tryStaticViolation" [] w0 @?= Success [uint 55]
  , testCase "Calls.t.sol: test_returnDecoding e test_noCode (falhas não capturadas)" $ do
      query alice c "tryDecodeTooWide" [] w0 @?= Reverted RevertEmpty
      query alice c "tryNoCode" [address 0xBEEF] w0 @?= Reverted RevertEmpty
  , testCase "Calls.t.sol: test_fallbackDispatch" $ do
      query alice c "missingFunction" [] w0 @?= Reverted RevertEmpty
      let (o, w1) = call alice c "missingNoReturn" [] w0
      o @?= Success []
      query alice t "fallbackHits" [] w1 @?= Success [uint 1]
  , testCase "Calls.t.sol: test_lowLevel" $ do
      let (o1, w1) = call alice c "lowLevel" [address t, uint 1] w0
      o1 @?= Success [bool True]
      query alice t "receiveHits" [] w1 @?= Success [uint 1]
      query alice t "fallbackHits" [] w1 @?= Success [uint 0]
      let (np, w2) = deployedAt alice "NonPayableFallback" [] w1
      query alice c "lowLevel" [address np, uint 0] w2 @?= Success [bool True]
      query alice c "lowLevel" [address np, uint 1] w2 @?= Success [bool False]
      let (nr, w3) = deployedAt alice "NoReceive" [] w2
      query alice c "lowLevel" [address nr, uint 0] w3 @?= Success [bool False]
      let (o4, w4) = call alice c "lowLevel" [address 0xBEEF, uint 2] w3
      o4 @?= Success [bool True]
      etherBalance 0xBEEF w4 @?= 2
      query alice c "lowLevel" [address 0xBEEF, uint (100 * 10 ^ (18 :: Int))] w4
        @?= Success [bool False]
  , testCase "Calls.t.sol: test_constructorCalls" $ do
      let (o1, cc, w1) = deploy alice "ConstructorCalls" [] w0
      o1 @?= Success []
      query alice cc "lowLevelOk" [] w1 @?= Success [bool True]
      let (o2, _, _) = deploy alice "ConstructorTry" [] w0
      o2 @?= Reverted RevertEmpty
  , testCase "corpus: accept/36-receive-low-level-try.sol" $ do
      let w = either (error . renderTypeError) id (fromSrc walletProg)
          (wl, w1) = deployedAt alice "Wallet" [] (deal alice 100 w)
          (o1, w2) = send 5 alice wl w1
      o1 @?= Success []
      query alice wl "received" [] w2 @?= Success [uint 1]
      etherBalance wl w2 @?= 5
      let (o2, w3) = call alice wl "nope" [uint 1] w2
      o2 @?= Success []
      query alice wl "pings" [] w3 @?= Success [uint 1]
  , testCase "corpus: type/msg-value-fallback-nonpayable, view-low-level-call, try-returns-count;\
             \ restrict/shadow-try-return" $
      mapM_ (\(n, p) -> assertBool n (either (const True) (const False) (fromSrc p)))
        [ ("msg-value-fallback-nonpayable",
            [withFallback False [st "x" =: msgValue] $ contract "C" [stateVar Internal uint256 "x" Nothing] [] Nothing])
        , ("view-low-level-call",
            [contract "C" [] [fun "f" [("a", addressT)] [("ok", boolT)] Public View
               [lowCall (LtSet "ok") (var "a") Nothing]] Nothing])
        , ("try-returns-count",
            [ interface "I" [extFun "f" [] [("", uint256)] Nonpayable]
            , contract "C" [] [fun "g" [("i", named "I")] [] Public Nonpayable
                [tryCall (var "i") "f" Nothing [] [(Just "a", uint256), (Just "b", uint256)] []
                   noCatch {catchAll = Just []}]] Nothing ])
        , ("shadow-try-return",
            [ interface "I" [extFun "f" [] [("", uint256)] Nonpayable]
            , contract "C" [] [fun "g" [("i", named "I")] [] Public Nonpayable
                [ decl0 uint256 "x"
                , tryCall (var "i") "f" Nothing [] [(Just "x", uint256)] [] noCatch {catchAll = Just []}]]
                Nothing ]) ]
  , testCase "Calls.t.sol: test_eventsRolledBack" $ do
      let (e, w1) = deployedAt alice "Emitter" [] w0
          (ec, w2) = deployedAt alice "EmitCaller" [address e] w1
          (o, w3) = call alice ec "run" [] w2
      o @?= Success []
      lastEvents w3 @?= [Event e "Ping" [uint 2]]
  ]
  where
    src = either (error . renderTypeError) id (fromSrc callFacts)
    (t, w1') = deployedAt alice "Callee" [] (deal alice (100 * 10 ^ (18 :: Int)) src)
    (c, w2') = deployedAt alice "Caller" [address t] w1'
    w0 = deal c 10 w2'

-- | tests/minisol/accept/36-receive-low-level-try.sol.
walletProg :: [Scontract]
walletProg =
  [ interface "IRisky" [extFun "run" [("v", uint256)] [("", uint256)] Nonpayable]
  , withRecv
    $ withFallback True [st "pings" +=: lit 1]
    $ withModifiers [modifier "counted" [] [st "received" +=: lit 1, placeholder]]
    $ contract "Wallet"
      [stateVar Public uint256 "received" Nothing, stateVar Public uint256 "pings" Nothing]
      [ fun "forward" [("to", addressT), ("amount", uint256)] [("", boolT)] Public Nonpayable
          [ lowCall (LtDecl "ok") (var "to") (Just (var "amount"))
          , decl0 boolT "again"
          , lowCall (LtSet "again") (var "to") Nothing
          , lowCall LtNone (var "to") Nothing
          , ret (andE (var "ok") (var "again")) ]
      , fun "attempt" [("r", named "IRisky"), ("v", uint256)] [("", uint256)] Public Nonpayable
          [tryCall (var "r") "run" Nothing [var "v"] [(Just "out", uint256)] [ret (var "out")]
             (Catch (Just (Nothing, [ret (lit 1)])) (Just (Just "code", [ret (var "code")])) (Just [ret (lit 0)]))] ]
      Nothing
  ]
  where
    withRecv (MkSContract n ss es vs fs k evs ers ms i _ fb) =
      MkSContract n ss es vs fs k evs ers ms i
        (Just (mods [("counted", [])] (fun "receive" [] [] External Payable []))) fb

-- | Os contratos de tests/semantica/test/Calls.t.sol usados por 'lowTryTests', no
-- fragmento formalizado (as mensagens de revert são literais: strings ainda não
-- estão no fragmento).
callFacts :: [Scontract]
callFacts =
  [ withReceive [st "receiveHits" +=: lit 1]
    $ withFallback True [st "fallbackHits" +=: lit 1]
    $ withEvents [] [customError "Custom" [uint256]]
    $ contract "Callee"
      [ stateVar Public uint256 "stored" Nothing
      , stateVar Public uint256 "lastValue" Nothing
      , stateVar Public uint256 "fallbackHits" Nothing
      , stateVar Public uint256 "receiveHits" Nothing ]
      [ fun "ok" [("x", uint256)] [("", uint256)] External Nonpayable
          [st "stored" =: var "x", ret (add (var "x") (lit 1))]
      , fun "failDeep" [] [] External Nonpayable [st "stored" =: lit 123, revertMsg "deep"]
      , fun "failPanic" [] [("", uint256)] External Pure
          [decl uint256 "zero" (lit 0), ret (divE (lit 1) (var "zero"))]
      , fun "failCustom" [] [] External Pure [revertE "Custom" [lit 7]]
      , fun "failEmpty" [] [] External Pure [revert0]
      , fun "pay" [] [("", uint256)] External Payable
          [st "lastValue" =: msgValue, ret (balanceE self)]
      , fun "sneakyWrite" [] [("", uint256)] External Nonpayable [st "stored" =: lit 1, ret (lit 1)]
      , fun "wide" [] [("", uint256)] External Pure [ret (lit 300)] ]
      Nothing
  , interface "ICallee"
      [ extFun "ok" [("x", uint256)] [("", uint256)] Nonpayable
      , extFun "failDeep" [] [] Nonpayable
      , extFun "failPanic" [] [("", uint256)] Nonpayable
      , extFun "failCustom" [] [] Nonpayable
      , extFun "failEmpty" [] [] Nonpayable
      , extFun "pay" [] [("", uint256)] Payable
      , extFun "sneakyWrite" [] [("", uint256)] View
      , extFun "wide" [] [("", uint8)] Nonpayable
      , extFun "missing" [] [("", uint256)] Nonpayable
      , extFun "missingNoReturn" [] [] Nonpayable ]
  , contract "NoReceive" [] [fun "f" [] [] External Pure []] Nothing
  , withFallback False [] $ contract "NonPayableFallback" [] [] Nothing
  , contract "Caller"
      [ immutable Public (named "ICallee") "target" Nothing
      , stateVar Public uint256 "code" Nothing ]
      [ fun "tryError" [] [("", uint256)] External Nonpayable
          [tryCall tgt "failDeep" Nothing [] [] [ret (lit 0)] noCatch {catchError = Just (Nothing, [ret (lit 1)])}]
      , fun "tryPanic" [] [("", uint256)] External Nonpayable
          [tryCall tgt "failPanic" Nothing [] [(Nothing, uint256)] [ret (lit 0)]
             noCatch {catchPanic = Just (Just "c", [st "code" =: var "c", ret (lit 2)])}]
      , fun "tryCustomAll" [] [("", uint256)] External Nonpayable
          [tryCall tgt "failCustom" Nothing [] [] [ret (lit 0)]
             noCatch {catchError = Just (Nothing, [ret (lit 1)]), catchAll = Just [ret (lit 3)]}]
      , fun "tryCustomRethrow" [] [("", uint256)] External Nonpayable
          [tryCall tgt "failCustom" Nothing [] [] [ret (lit 0)] noCatch {catchError = Just (Nothing, [ret (lit 1)])}]
      , fun "tryEmpty" [] [("", uint256)] External Nonpayable
          [tryCall tgt "failEmpty" Nothing [] [] [ret (lit 0)]
             noCatch {catchError = Just (Nothing, [ret (lit 1)]), catchAll = Just [ret (lit 4)]}]
      , fun "trySuccessBlockReverts" [] [("", uint256)] External Nonpayable
          [tryCall tgt "ok" Nothing [lit 1] [(Nothing, uint256)] [revertMsg "in success block"]
             noCatch {catchAll = Just [ret (lit 9)]}]
      , fun "tryPayTarget" [("amount", uint256)] [("", uint256)] External Nonpayable
          [tryCall tgt "pay" (Just (var "amount")) [] [(Just "b", uint256)] [ret (var "b")]
             noCatch {catchAll = Just [ret (lit 77)]}]
      , fun "tryStaticViolation" [] [("", uint256)] External View
          [tryCall tgt "sneakyWrite" Nothing [] [(Just "v", uint256)] [ret (var "v")]
             noCatch {catchAll = Just [ret (lit 55)]}]
      , fun "tryDecodeTooWide" [] [("", uint8)] External Nonpayable
          [tryCall tgt "wide" Nothing [] [(Just "v", uint8)] [ret (var "v")]
             noCatch {catchAll = Just [ret (lit 66)]}]
      , fun "tryNoCode" [("eoa", addressT)] [("", uint256)] External Nonpayable
          [tryCall (conv (named "ICallee") (var "eoa")) "missingNoReturn" Nothing [] [] [ret (lit 0)]
             noCatch {catchAll = Just [ret (lit 88)]}]
      , fun "missingFunction" [] [("", uint256)] External Nonpayable
          [ret (extCall tgt "missing" [])]
      , fun "missingNoReturn" [] [] External Nonpayable [extS tgt "missingNoReturn" []]
      , fun "lowLevel" [("to", addressT), ("amount", uint256)] [("", boolT)] External Nonpayable
          [lowCall (LtDecl "ok") (var "to") (Just (var "amount")), ret (var "ok")] ]
      (Just (ctor [("t", named "ICallee")] [st "target" =: var "t"]))
  , payableCtor $ ctorOnly "ConstructorCalls" [stateVar Public boolT "lowLevelOk" Nothing]
      [ lowCall (LtDecl "ok") self (Just (lit 0)), st "lowLevelOk" =: var "ok" ]
  , contract "ConstructorTry" []
      [fun "ping" [] [] External Pure []]
      (Just (ctor [] [tryCall thisE "ping" Nothing [] [] [] noCatch {catchAll = Just []}]))
  , withEvents [event "Ping" [(uint256, False)]] []
    $ contract "Emitter" []
      [ fun "emitThenRevert" [] [] External Nonpayable [emit "Ping" [lit 1], revertMsg "x"]
      , fun "emitOk" [] [] External Nonpayable [emit "Ping" [lit 2]] ]
      Nothing
  , contract "EmitCaller" [immutable Internal (named "Emitter") "e" Nothing]
      [ fun "run" [] [] External Nonpayable
          [ tryCall (st "e") "emitThenRevert" Nothing [] [] [] noCatch {catchAll = Just []}
          , extS (st "e") "emitOk" [] ] ]
      (Just (ctor [("target", named "Emitter")] [st "e" =: var "target"]))
  ]
  where
    tgt = st "target"
    payableCtor (MkSContract n ss es vs fs (Just k) evs ers ms i rv fb) =
      MkSContract n ss es vs fs (Just (B.payableCtor k)) evs ers ms i rv fb
    payableCtor c = c
    ctorOnly n vs body = contract n vs [] (Just (ctor [] body))

-- * Ether e payable (tests/semantica/test/Ether.t.sol e corpus)

etherTests :: [TestTree]
etherTests =
  [ testCase "Ether.t.sol: construtor payable, msg.value, saldo durante a chamada" $ do
      let (o, a, w) = deployWith 3 alice "EtherFacts" [] w0
          q f = query alice a f [] w
      o @?= Success []
      etherBalance a w @?= 3
      q "ctorBalance" @?= Success [uint 3]
      q "fromInit" @?= Success [uint 3]
      let (o1, w1) = callWith 5 alice a "pay" [] w
      o1 @?= Success [uint 5]
      query alice a "seenValue" [] w1 @?= Success [uint 5]
      query alice a "seenBalance" [] w1 @?= Success [uint 8]
      etherBalance alice w1 @?= 92
      etherBalance a w1 @?= 8
  , testCase "Ether.t.sol: valor rejeitado e devolvido" $ do
      let (_, a, w) = deployWith 3 alice "EtherFacts" [] w0
      let (o1, w1) = callWith 1 alice a "nonPayable" [] w
      o1 @?= Reverted RevertEmpty
      etherBalance alice w1 @?= 97
      etherBalance a w1 @?= 3
      let (o2, w2) = callWith 7 alice a "payThenRevert" [] w
      o2 @?= Reverted (RevertError "no")
      etherBalance alice w2 @?= 97
      query alice a "seenValue" [] w2 @?= Success [uint 0]
      queryWith 9 alice a "payViaInternal" [] w @?= Success [uint 9]
  , testCase "Ether.t.sol: saldos de contas e address(this)" $ do
      let (_, a, w) = deployWith 3 alice "EtherFacts" [] (deal carol 42 w0)
          q f args = query alice a f args w
      q "balanceOf" [address carol] @?= Success [uint 42]
      q "balanceOf" [address 0xDEAD] @?= Success [uint 0]
      q "balanceOf" [address a] @?= Success [uint 3]
      q "self" [] @?= Success [address a]
  , testCase "Ether.t.sol: construtor que não é payable rejeita valor" $ do
      let (o1, _, w1) = deployWith 1 alice "NonPayableCtor" [] w0
          (o2, _, _) = deployWith 1 alice "NoCtor" [] w0
          (o3, _, _) = deploy alice "NoCtor" [] w0
      o1 @?= Reverted RevertEmpty
      o2 @?= Reverted RevertEmpty
      o3 @?= Success []
      etherBalance alice w1 @?= 100
  , testCase "transação inválida: valor acima do saldo do remetente" $ do
      let (_, a, w) = deployWith 3 alice "EtherFacts" [] w0
          (o, w1) = callWith 101 alice a "pay" [] w
      o @?= Invalid
      etherBalance alice w1 @?= 97
  , testCase "accept/34-ether" $
      either (assertFailure . renderTypeError) (const (pure ())) (fromSrc [etherAccept])
  , testCase "type/msg-value-nonpayable, msg-value-view, msg-value-modifier-arg e internal-payable" $ do
      src [] [fun "f" [] [("", uint256)] Public Nonpayable [ret msgValue]]
        `rejects` IllTypedContract "C" ["f"]
      src [] [fun "f" [] [("", uint256)] External View [ret msgValue]]
        `rejects` IllTypedContract "C" ["f"]
      fromSrc [withModifiers [modifier "m" [("v", uint256)] [placeholder]]
          (contract "C" [] [mods [("m", [msgValue])] (fun "f" [] [] Public Nonpayable [])] Nothing)]
        `rejects` IllTypedContract "C" ["f"]
      src [] [fun "g" [] [] Internal Payable []] `rejects` IllTypedContract "C" ["g"]
  , testCase "type/msg-value-ctor-nonpayable e msg-value-modifier-ctor" $ do
      fromSrc [contract "C" [stateVar Internal uint256 "x" Nothing] []
          (Just (ctor [] [var "x" =: msgValue]))]
        `rejects` IllTypedContract "C" ["constructor"]
      fromSrc [withModifiers [modifier "m" [] [require (gt msgValue (lit 0)), placeholder]]
          (contract "C" [] [] (Just (ctorMods [("m", [])] (ctor [] []))))]
        `rejects` IllTypedContract "C" ["constructor"]
  , testCase "type/payable-from-uint160, payable-literal, address-to-payable e payable-to-uint160" $ do
      src [] [fun "f" [("x", uintN 160)] [("", addressPayable)] Public Pure [ret (payableE (var "x"))]]
        `rejects` ElaborationFailed "C" ["f"]
      src [] [fun "f" [] [("", addressPayable)] Public Pure [ret (payableE (lit 1))]]
        `rejects` ElaborationFailed "C" ["f"]
      src [] [fun "f" [("a", addressT)] [("", addressPayable)] Public Pure [ret (var "a")]]
        `rejects` ElaborationFailed "C" ["f"]
      src [] [fun "f" [("a", addressPayable)] [("", uintN 160)] Public Pure [ret (conv (uintN 160) (var "a"))]]
        `rejects` ElaborationFailed "C" ["f"]
  , testCase "type/balance-pure, this-pure e payable-mapping-key" $ do
      src [] [fun "f" [("a", addressT)] [("", uint256)] Public Pure [ret (balanceE (var "a"))]]
        `rejects` IllTypedContract "C" ["f"]
      src [] [fun "f" [] [("", addressT)] Public Pure [ret self]]
        `rejects` IllTypedContract "C" ["f"]
      fromSrc [contract "C" [stateVar Internal (mapping addressPayable uint256) "m" Nothing] [] Nothing]
        `rejects` ElaborationFailed "C" ["tipos"]
  ]
  where
    w0 = deal alice 100 (worldS [etherFacts, nonPayableCtor, noCtor])
    src vs fs = fromSrc [contract "C" vs fs Nothing]
    rejects r err = case r of
      Left e -> e @?= err
      Right _ -> assertFailure "esperava erro"

-- | @tests/semantica/test/Ether.t.sol@, contratos @EtherFacts@, @NonPayableCtor@ e @NoCtor@.
etherFacts, nonPayableCtor, noCtor :: Scontract
etherFacts = contract "EtherFacts"
  [ stateVar Public uint256 "seenValue" Nothing
  , stateVar Public uint256 "seenBalance" Nothing
  , stateVar Public uint256 "fromInit" (Just msgValue)
  , stateVar Public uint256 "ctorBalance" Nothing
  ]
  [ fun "pay" [] [("", uint256)] External Payable
      [ st "seenValue" =: msgValue, st "seenBalance" =: balanceE self, ret msgValue ]
  , fun "nonPayable" [] [("", uint256)] External Nonpayable [ret (lit 1)]
  , fun "payThenRevert" [] [] External Payable [st "seenValue" =: msgValue, revertMsg "no"]
  , fun "readValue" [] [("", uint256)] Internal View [ret msgValue]
  , fun "payViaInternal" [] [("", uint256)] External Payable [ret (callE "readValue" [])]
  , fun "balanceOf" [("a", addressT)] [("", uint256)] External View [ret (balanceE (var "a"))]
  , fun "self" [] [("", addressT)] External View [ret self]
  ]
  (Just (payableCtor (ctor [] [st "ctorBalance" =: balanceE self])))
nonPayableCtor = contract "NonPayableCtor" [stateVar Public uint256 "x" Nothing] []
  (Just (ctor [] [st "x" =: lit 1]))
noCtor = contract "NoCtor" [stateVar Public uint256 "x" Nothing] [] Nothing

-- | @tests/minisol/accept/34-ether.sol@.
etherAccept :: Scontract
etherAccept = withModifiers [modifier "paid" [] [require (gt msgValue (lit 0)), placeholder]]
  $ contract "Ether"
  [ stateVar Public addressPayable "owner" (Just (payableE sender))
  , stateVar Public (dynArray addressPayable) "payees" Nothing
  , stateVar Public uint256 "total" Nothing
  ]
  [ mods [("paid", [])] $ fun "deposit" [] [] External Payable
      [ st "total" +=: msgValue, push (st "payees") (payableE sender) ]
  , fun "seen" [] [("", uint256)] Internal View [ret msgValue]
  , fun "both" [("a", addressPayable), ("b", addressT)] [("", boolT)] Public Pure
      [ ret (orE (eq (var "a") (var "b")) (eq (conv addressT (var "a")) (payableE (var "b")))) ]
  , fun "zero" [] [("", addressPayable)] Public Pure [ret (payableE (lit 0))]
  , fun "funds" [] [("", uint256)] External View
      [ ret (add (balanceE self) (balanceE (st "owner"))) ]
  , fun "pick" [("c", boolT), ("b", addressT)] [("", addressT)] External View
      [ ret (cond (var "c") (st "owner") (var "b")) ]
  ]
  (Just (payableCtor (ctor [] [st "total" =: msgValue])))

-- | @tests/minisol/accept/33-modifiers.sol@.
modifiersAccept :: Scontract
modifiersAccept = withModifiers
  [ modifier "bump" [("by", uint256)]
      [decl uint256 "before" (st "count"), st "count" =: add (var "before") (var "by"), placeholder]
  , modifier "onlyIf" [("c", boolT)] [ifThen (var "c") [placeholder]]
  , modifier "skipZero" [("a", uint256)] [ifThen (eq (var "a") (lit 0)) [ret0], placeholder]
  , modifier "touch" [("p", named "S"), ("xs", memory (dynArray uint256))]
      [field (var "p") "x" =: lengthE (var "xs"), placeholder]
  , modifier "unused" [("a", uint256)] [requireMsg (gt (var "a") (st "count")) "unused", placeholder]
  ]
  $ contractT "Modifiers" [struct "S" [("x", uint256)]] []
  [ stateVar Internal (named "S") "rec" Nothing
  , stateVar Public uint256 "count" Nothing
  ]
  [ mods [("bump", [var "a"]), ("bump", [var "r"]), ("skipZero", [var "a"])]
    $ fun "f" [("a", uint256)] [("r", uint256)] Public Nonpayable
        [decl uint256 "before" (var "a"), var "r" =: add (var "before") (st "count")]
  , mods [("touch", [st "rec", var "xs"]), ("onlyIf", [gt (lengthE (var "xs")) (lit 1)])]
    $ fun "g" [("xs", memory (dynArray uint256))] [("", uint256)] Public Nonpayable
        [ret (callE "helper" [lengthE (var "xs")])]
  , mods [("bump", [var "n"])]
    $ fun "helper" [("n", uint256)] [("", uint256)] Internal Nonpayable [ret (st "count")]
  ]
  (Just (ctorMods [("bump", [lit 2])] (ctor [] [])))

-- | @tests/semantica/test/Control.t.sol@, contrato @ModifierTarget@.
modifierTarget :: Scontract
modifierTarget = withModifiers
  [ modifier "after_" [("tag", uint256)] [placeholder, st "trace" =: add (mul (st "trace") (lit 10)) (var "tag")]
  , modifier "skip" [] [ifThen (litBool True) [ret0], placeholder]
  , modifier "before_" [("tag", uint256)] [st "trace" =: add (mul (st "trace") (lit 10)) (var "tag"), placeholder]
  ]
  $ contract "ModifierTarget" [stateVar Public uint256 "trace" Nothing]
  [ mods [("after_", [lit 1])] $ fun "earlyReturn" [] [("", uint256)] External Nonpayable [ret (lit 5)]
  , mods [("after_", [lit 1]), ("skip", [])]
    $ fun "skipped" [] [("r", uint256)] External Nonpayable [var "r" =: lit 7, st "trace" =: lit 99]
  , mods [("before_", [var "x"]), ("before_", [add (var "x") (lit 1)]), ("after_", [lit 3])]
    $ fun "ordered" [("x", uint256)] [("", uint256)] External Nonpayable
        [st "trace" =: add (mul (st "trace") (lit 10)) (lit 9), ret (st "trace")]
  , fun "reset" [] [] External Nonpayable [st "trace" =: lit 0]
  ]
  Nothing

-- | @tests/semantica/test/Modifiers.t.sol@, contrato @ModifierFacts@.
modifierFacts :: Scontract
modifierFacts = withModifiers
  [ modifier "setS" [("v", uint256)] [st "s" =: var "v", placeholder]
  , modifier "record" [("v", uint256)] [st "seenByModifier" =: var "v", placeholder]
  , modifier "writeMem" [("p", memory (dynArray uint256))]
      [var "p" ! lit 0 =: lit 11, placeholder, st "seenByModifier" =: (var "p" ! lit 1)]
  , modifier "touchCopy" [("p", memory (dynArray uint256))] [var "p" ! lit 0 =: lit 99, placeholder]
  , modifier "touchStorage" [("p", named "S")] [field (var "p") "x" =: lit 42, placeholder]
  , modifier "onlyIf" [("c", boolT)] [ifThen (var "c") [placeholder]]
  , modifier "failAfter" [] [placeholder, requireMsg (eq (st "s") (lit 0)) "after"]
  , modifier "keepLocal" [] [decl uint256 "z" (lit 7), placeholder, st "seenByModifier" =: var "z"]
  , modifier "bump" [] [st "count" +=: lit 1, placeholder]
  ]
  $ contractT "ModifierFacts" [struct "S" [("x", uint256)]] []
  [ stateVar Public uint256 "s" Nothing
  , stateVar Public (dynArray uint256) "arr" Nothing
  , stateVar Internal (named "S") "rec" Nothing
  , stateVar Public uint256 "seenInit" (Just (lit 3))
  , stateVar Public uint256 "seenByModifier" Nothing
  , stateVar Public uint256 "count" Nothing
  ]
  [ mods [("setS", [lit 5]), ("record", [st "s"])]
    $ fun "argsAtEntry" [] [("", uint256)] External Nonpayable [ret (st "seenByModifier")]
  , mods [("record", [add (var "r") (lit 1)])]
    $ fun "argReadsReturn" [] [("r", uint256)] External Nonpayable [var "r" =: lit 9]
  , mods [("writeMem", [var "p"])]
    $ fun "memoryArg" [("p", memory (dynArray uint256))] [("", uint256)] External Nonpayable
        [var "p" ! lit 1 =: lit 22, ret (add (mul (var "p" ! lit 0) (lit 100)) (var "p" ! lit 1))]
  , mods [("touchCopy", [st "arr"])]
    $ fun "storageCopied" [] [("", uint256)] External Nonpayable [ret (st "arr" ! lit 0)]
  , fun "pushArr" [("v", uint256)] [] External Nonpayable [push (st "arr") (var "v")]
  , mods [("touchStorage", [st "rec"])]
    $ fun "storagePointer" [] [("", uint256)] External Nonpayable [ret (field (st "rec") "x")]
  , mods [("bump", [])]
    $ fun "internalTarget" [] [("", uint256)] Internal Nonpayable [ret (st "count")]
  , fun "callsInternal" [] [("", uint256)] External Nonpayable
      [ decl uint256 "first" (callE "internalTarget" [])
      , decl uint256 "second" (callE "internalTarget" [])
      , ret (add (mul (var "first") (lit 10)) (var "second"))
      ]
  , mods [("onlyIf", [var "c"])]
    $ fun "skippedBody" [("c", boolT)] [("r", uint256)] External Nonpayable
        [var "r" =: lit 5, st "s" =: lit 8]
  , mods [("failAfter", [])] $ fun "revertAfterBody" [] [] External Nonpayable [st "s" =: lit 1]
  , mods [("keepLocal", [])]
    $ fun "localSurvives" [] [("", uint256)] External Nonpayable [decl uint256 "z" (lit 1), ret (var "z")]
  , mods [("bump", []), ("bump", [])] $ fun "twice" [] [("", uint256)] External Nonpayable [ret (st "count")]
  ]
  (Just (ctorMods [("record", [st "seenInit"])] (ctor [] [])))

worldS :: [Scontract] -> World
worldS p = either (error . renderTypeError) id (fromSrc p)

-- | @tests/minisol/accept/32-constant-immutable.sol@.
constImmut :: Scontract
constImmut = contractT "ConstImmut" [] [enum "Kind" ["A", "B", "C"]]
  [ konst u8 "LATER" (add (var "EARLY") (lit 1))
  , konst u8 "EARLY" (lit 2)
  , constant Public uint256 "LIMIT" (pow (lit 10) (lit 3))
  , konst (uintN 16) "WIDE" (var "EARLY")
  , konst i8 "NEG" (neg (var "EARLY_INT"))
  , konst i8 "EARLY_INT" (lit 5)
  , konst boolT "FLAG" (andE (gt (var "LIMIT") (lit 5)) (notE (litBool False)))
  , konst u8 "PICK" (cond (var "FLAG") (lit 1) (lit 2))
  , konst (named "Kind") "K" (enumVal "Kind" "B")
  , konst u8 "TOP" (typeMax u8)
  , konst (bytesN 4) "TAG" (hex 8 0x01020304)
  , konst (bytesN 1) "FIRST" (var "TAG" ! lit 0)
  , konst uint256 "HALF" (divE (var "LIMIT") (lit 2))
  , konst uint256 "CONVERTED" (add (conv uint256 (var "TOP")) (lit 1))
  , immutable Public addressT "creator" Nothing
  , immutable Public uint256 "start" (Just blockNumber)
  , immutable Internal u64 "steps" Nothing
  , stateVar Public uint256 "seenBefore" Nothing
  ]
  [ fun "values" [] [("", uint256)] Public Pure
      [ ret (foldl1 add
          [ var "LATER", var "WIDE", conv u8 (add (var "NEG") (lit 10)), var "PICK"
          , conv u8 (var "K"), var "TOP", var "HALF", var "CONVERTED", conv u8 (var "FIRST") ]) ]
  , fun "wrapped" [] [("", u8)] Public Pure [unchecked [ret (add (var "TOP") (lit 1))]]
  , fun "stepCount" [] [("", u64)] Public View [ret (st "steps")]
  ]
  (Just (ctor [("n", u64)]
    [ st "seenBefore" =: st "steps"
    , st "creator" =: sender
    , st "steps" =: lit 1
    , decl u64 "i" (lit 0)
    , while (lt (var "i") (var "n")) [ st "steps" +=: lit 1, var "i" +=: lit 1 ]
    , ifThen (gt (var "n") (lit 100)) [ st "steps" =: lit 100 ]
    , unchecked [ st "steps" =: mul (st "steps") (lit 1) ]
    ]))
  where
    konst = constant Internal
    u8 = uint8
    i8 = intN 8
    u64 = uintN 64

-- | @ConstTarget@ de @tests/semantica/test/Constants.t.sol@.
constTarget :: Scontract
constTarget = contract "ConstTarget"
  [ konst u8 "A" (lit 255)
  , konst u8 "B" (add (var "A") (lit 1))
  , constant Public u8 "OVER" (add (var "A") (lit 1))
  , konst u8 "LATER" (add (var "EARLY") (lit 1))
  , konst u8 "EARLY" (lit 2)
  , konst u8 "W" (lit 0)
  , konst uint256 "D" (divE (lit 1) (conv uint256 (var "W")))
  , konst u8 "H" (lit 200)
  , konst (uintN 16) "WIDE" (add (var "H") (var "H"))
  , constant Public u8 "PUB" (lit 42)
  ]
  [ pf "overflowAtUse" u8 [ret (var "B")]
  , pf "overflowInUnchecked" u8 [unchecked [ret (var "B")]]
  , pf "divisionAtUse" uint256 [ret (var "D")]
  , pf "narrowOperands" (uintN 16) [ret (var "WIDE")]
  , pf "declaredLater" u8 [ret (var "LATER")]
  , pf "unused" u8 [ret (var "EARLY")]
  ]
  Nothing
  where
    konst = constant Internal
    u8 = uint8
    pf n t = fun n [] [("", t)] External Pure

-- | @ImmutTarget@ de @tests/semantica/test/Constants.t.sol@ (o laço [for] como [while]).
immutTarget :: Scontract
immutTarget = contract "ImmutTarget"
  [ stateVar Public uint256 "x" (Just (lit 5))
  , immutable Public uint256 "fromInit" (Just (add (st "x") (lit 1)))
  , stateVar Public uint256 "seesLater" (Just (st "later"))
  , immutable Public uint256 "later" (Just (lit 9))
  , immutable Public uint256 "assigned" Nothing
  , immutable Public uint256 "looped" Nothing
  , stateVar Public uint256 "seenByCallBefore" Nothing
  , stateVar Public uint256 "seenByCallAfter" Nothing
  ]
  [ fun "readAssigned" [] [("", uint256)] Internal View [ret (st "assigned")] ]
  (Just (ctor [("n", uint256)]
    [ st "seenByCallBefore" =: callE "readAssigned" []
    , st "assigned" =: var "n"
    , st "assigned" +=: lit 1
    , st "seenByCallAfter" =: callE "readAssigned" []
    , decl uint256 "i" (lit 0)
    , while (lt (var "i") (lit 3)) [ st "looped" =: var "i", var "i" +=: lit 1 ]
    ]))

-- * Elaboração

-- | A expressão anotada de @return e@ numa função pura com os parâmetros e o
-- tipo de retorno dados ('Nothing' se não se elabora).
elabRet :: [(String, Sty)] -> Sty -> Sexpr -> Maybe Expr
elabRet ps t e = case elabContract (contract "T" [] [fun "f" ps [("", t)] Public Pure [ret e]] Nothing) of
  Just (I.MkContract _ _ [MkFun _ _ _ _ _ [SReturn (Just e')]] _ _ _ _ _) -> Just e'
  _ -> Nothing

-- | Elabora e cria o mundo para um contrato com uma única função.
oneFun :: [(String, Sty)] -> [(String, Sty)] -> [Sstmt] -> Either TypeError World
oneFun ps rs body = fromSrc [contract "T" [] [fun "f" ps rs Public Pure body] Nothing]

-- | Um contrato com a struct @P { uint8 x; bool ok; }@, o enum @S { A, B, C }@ e um
-- array dinâmico de @P@ em storage, mais a função dada.
withTypes :: [Sfun_decl] -> Scontract
withTypes fs = contractT "T"
  [struct "P" [("x", uint8), ("ok", boolT)]]
  [enum "S" ["A", "B", "C"]]
  [ stateVar Public (dynArray (named "P")) "ps" Nothing
  , stateVar Public (named "S") "s" Nothing
  , stateVar Public (arrayOf uint8 3) "fixed" Nothing
  ]
  fs Nothing

elabTests :: [TestTree]
elabTests =
  [ testCase "tipo comum com literal: x + 300 com x : uint8 tem tipo uint16" $
      elabRet [("x", uint8)] (uintN 16) (add (var "x") (lit 300))
        @?= Just (EBin BAdd a16 Chk (EConv a8 a16 (EVar "x")) (ELit a16 (VInt 300)))
  , testCase "x += 300 com x : uint8 é rejeitado" $
      isElabError (oneFun [] [] [decl0 uint8 "x", var "x" +=: lit 300]) @?= True
  , testCase "expressões literais são calculadas: 2**256 - 1" $
      elabRet [] uint256 (sub (pow (lit 2) (lit 256)) (lit 1))
        @?= Just (ELit a256 (VInt uintMax))
  , testCase "R-LITERAL: divisão não exata e intermediário com 512 bits" $ do
      elabRet [] uint256 (divE (lit 5) (lit 2)) @?= Nothing
      elabRet [] uint256 (add (sub (pow (lit 2) (lit 512)) (pow (lit 2) (lit 512))) (lit 1))
        @?= Nothing
  , testCase "comparação entre literais usa o tipo comum: 1 == 1, mas não -1 < 300" $ do
      elabRet [] boolT (eq (lit 1) (lit 1))
        @?= Just (EBin BEq a8 Chk (ELit a8 (VInt 1)) (ELit a8 (VInt 1)))
      elabRet [] boolT (lt (neg (lit 1)) (lit 300)) @?= Nothing
  , testCase "literal deslocado por não literal tem tipo uint256" $
      elabRet [("n", uint8)] uint256 (shl (lit 1) (var "n"))
        @?= Just (EBin BShl a256 Chk (ELit a256 (VInt 1)) (EVar "n"))
  , testCase "base e expoente literais grandes demais" $ do
      elabRet [("n", uint256)] uint256 (shl (pow (lit 2) (lit 300)) (var "n")) @?= Nothing
      elabRet [("x", uint256)] uint256 (pow (var "x") (pow (lit 2) (lit 300))) @?= Nothing
  , testCase "expoente literal recebe o tipo móvel" $
      elabRet [("x", uint256)] uint256 (pow (var "x") (lit 2))
        @?= Just (EBin BExp a256 Chk (EVar "x") (ELit a8 (VInt 2)))
  , testCase "condicional: c ? 1 : 300 tem tipo uint16" $
      elabRet [("c", boolT)] (uintN 16) (cond (var "c") (lit 1) (lit 300))
        @?= Just (ECond (EVar "c") (ELit a16 (VInt 1)) (ELit a16 (VInt 300)))
  , testCase "conversões de literais" $ do
      elabRet [] addressT addressZero @?= Just (ELit TAddress (VInt 0))
      elabRet [] (bytesN 2) (conv (bytesN 2) (hex 4 0x1234)) @?= Just (ELit (TBytes 2) (VInt 0x1234))
      elabRet [] (bytesN 2) (conv (bytesN 2) (hex 2 0x12)) @?= Nothing
      elabRet [] uint8 (conv uint8 (lit 256)) @?= Nothing
      elabRet [] (intN 8) (neg (lit 128)) @?= Just (ELit (TInt 8) (VInt (-128)))
  , testCase "hexadecimais de 39 a 41 dígitos são literais de endereço (type/hex-address-like, type/bytes20-hex-literal)" $ do
      elabRet [] (bytesN 20) (hex 40 1) @?= Nothing
      elabRet [] uint256 (hex 39 1) @?= Nothing
      elabRet [] uint256 (hex 41 1) @?= Nothing
      elabRet [] (bytesN 19) (hex 38 1) @?= Just (ELit (TBytes 19) (VInt 1))
      elabRet [] (bytesN 21) (hex 42 1) @?= Just (ELit (TBytes 21) (VInt 1))
      elabRet [] (bytesN 20) (conv (bytesN 20) (conv (uintN 160) (lit 1)))
        @?= Just (EConv (TUint 160) (TBytes 20) (ELit (TUint 160) (VInt 1)))
  , testCase "literal à esquerda de bytesM (type/literal-left-bytes, type/literal-left-bytes-compare)" $ do
      elabRet [("b", bytesN 1)] (bytesN 1) (bitOr (hex 2 1) (var "b")) @?= Nothing
      elabRet [("b", bytesN 4)] boolT (eq (lit 0) (var "b")) @?= Nothing
      elabRet [("b", bytesN 1)] (bytesN 1) (bitOr (var "b") (hex 2 1))
        @?= Just (EBin BBitOr (TBytes 1) Chk (EVar "b") (ELit (TBytes 1) (VInt 1)))
      elabRet [("b", bytesN 4)] boolT (eq (var "b") (lit 0))
        @?= Just (EBin BEq (TBytes 4) Chk (EVar "b") (ELit (TBytes 4) (VInt 0)))
  , testCase "type(T).min e type(T).max" $ do
      elabRet [] uint8 (typeMax uint8) @?= Just (ELit a8 (VInt 255))
      elabRet [] (intN 8) (typeMin (intN 8)) @?= Just (ELit (TInt 8) (VInt (-128)))
  , testCase "sem tipo comum: int8 + 200" $
      elabRet [("a", intN 8)] (intN 16) (add (var "a") (lit 200)) @?= Nothing
  , testCase "unchecked dá modo Wrap" $
      case fromSrc [contract "T" []
             [fun "f" [("a", uint8)] [("r", uint8)] Public Pure
               [unchecked [var "r" =: add (var "a") (lit 1)]]] Nothing] of
        Right w -> case worldProgram w of
          [I.MkContract _ _ [MkFun _ _ _ _ _ [SUnchecked [SAssign _ e]]] _ _ _ _ _] ->
            e @?= EBin BAdd a8 Wrap (EVar "a") (ELit a8 (VInt 1))
          _ -> assertFailure "forma inesperada"
        Left e -> assertFailure (renderTypeError e)
  , testCase "índice literal fora de bytes2 é rejeitado na elaboração" $
      oneFun [("b", bytesN 2)] [("r", bytesN 1)] [var "r" =: var "b" ! lit 2]
        `rejectsWith` ElaborationFailed "T" ["f"]
  , testCase "a elaboração aceita, o type checker rejeita: função pure que lê o estado" $
      fromSrc [contract "T" [stateVar Public uint256 "x" Nothing]
        [fun "f" [] [("r", uint256)] Public Pure [ret (st "x")]] Nothing]
        `rejectsWith` IllTypedContract "T" ["f"]
  , testCase "a elaboração rejeita e aponta a função" $
      oneFun [("x", uint8)] [("r", uint8)] [var "r" =: add (var "x") (lit 300)]
        `rejectsWith` ElaborationFailed "T" ["f"]
    -- incremento 3a: structs, arrays e enums em storage
  , testCase "campo pelo nome, enum pelo membro e comprimento" $ do
      let pT = TStruct "T.P" [a8, TBool]
          sT = TEnum "T.S" 3
      case elabContract (withTypes
             [ fun "f" [("i", uint256)] [("", uint8)] Public View
                 [ret (field (st "ps" ! var "i") "x")]
             , fun "g" [] [("", named "S")] Public Pure [ret (enumVal "S" "C")]
             , fun "h" [] [("", uint256)] Public View [ret (lengthE (st "ps"))] ]) of
        Just (I.MkContract _ _ [ MkFun _ _ _ _ _ [SReturn (Just e1)]
                               , MkFun _ _ _ _ _ [SReturn (Just e2)]
                               , MkFun _ _ _ _ _ [SReturn (Just e3)] ] _ _ _ _ _) -> do
          e1 @?= EField (EArrIdx (EState "ps") (EVar "i")) 0
          e2 @?= ELit sT (VInt 2)
          e3 @?= ELength (EState "ps")
          _ <- pure pT
          pure ()
        other -> assertFailure ("forma inesperada: " <> show other)
  , testCase "o contrato com tipos é bem tipado" $
      assertRightW (fromSrc [withTypes []])
  , testCase "índice literal fora de um array fixo é rejeitado" $
      fromSrc [withTypes [fun "f" [] [("", uint8)] Public View
        [ret (st "fixed" ! lit 3)]]]
        `rejectsWith` ElaborationFailed "T" ["f"]
  , testCase "push com o tipo do elemento" $ do
      assertRightW (fromSrc [withTypes [fun "f" [] [] Public Nonpayable
        [push0 (st "ps")]]])
      fromSrc [withTypes [fun "f" [] [] Public Nonpayable [push (st "ps") (lit 1)]]]
        `rejectsWith` ElaborationFailed "T" ["f"]
  , testCase "literal converte para enum só dentro da faixa" $ do
      assertRightW (fromSrc [withTypes [fun "f" [] [("", named "S")] Public Pure
        [ret (conv (named "S") (lit 2))]]])
      fromSrc [withTypes [fun "f" [] [("", named "S")] Public Pure
        [ret (conv (named "S") (lit 3))]]]
        `rejectsWith` ElaborationFailed "T" ["f"]
  , testCase "struct recursiva e nomes de tipos repetidos são rejeitados" $ do
      fromSrc [contractT "T" [struct "R" [("next", named "R")]] []
        [stateVar Internal (named "R") "r" Nothing] [] Nothing]
        `rejectsWith` ElaborationFailed "T" ["tipos"]
      fromSrc [contractT "T" [struct "X" [("a", uint8)]] [enum "X" ["A"]] [] [] Nothing]
        `rejectsWith` ElaborationFailed "T" ["tipos"]
  , testCase "R-SHADOW: local com o nome de um tipo" $
      fromSrc [withTypes [fun "f" [("P", uint8)] [] Public Pure []]]
        `rejectsWith` ElaborationFailed "T" ["tipos"]
    -- Memória (incremento 3b): os casos do corpus tests/minisol.
  , testCase "accept/29-memory: memória em função pure e cópia de ponteiro de storage" $
      assertRightW (fromSrc [memCase
        [ fun "sum" [("xs", memory (dynArray uint256))] [("s", uint256)] Internal Pure
            [ decl uint256 "i" (lit 0)
            , while (lt (var "i") (lengthE (var "xs")))
                [var "s" +=: var "xs" ! var "i", var "i" +=: lit 1]
            ]
        , fun "copied" [("p", outer)] [("", uint256)] Internal Pure
            [ decl (memory outer) "m" (var "p")
            , field (field (var "m") "inner") "a" +=: lit 1
            , ret (add (field (var "m") "a") (field (field (var "m") "inner") "a"))
            ]
        , fun "built" [("n", uint256)] [("", uint256)] Public Pure
            [ decl (memory (dynArray uint256)) "xs" (new uint256 (var "n"))
            , var "xs" ! lit 0 =: lit 1
            , decl (memory outer) "o" (structE "Outer" [lit 2, structE "Inner" [lit 3]])
            , decl uint256 "s" (callE "sum" [var "xs"])
            , ret (add (var "s") (field (field (var "o") "inner") "a"))
            ]
        , fun "aliased" [("p", outer)] [("", uint256)] Internal Pure
            [decl outer "q" (var "p"), ret (callE "copied" [var "q"])]
        , fun "fromStorage" [] [("", uint256)] Public View [ret (callE "aliased" [st "stored"])]
        ]])
  , testCase "type/pure-storage-pointer: membro pelo ponteiro exige view" $
      fromSrc [memCase [fun "g" [("p", outer)] [("", uint256)] Internal Pure
        [decl (memory inner) "m" (field (var "p") "inner"), ret (field (var "m") "a")]]]
        `rejectsWith` IllTypedContract "C" ["g"]
  , testCase "restrict/effects-memory-alias: parâmetro em memory tem efeito" $
      fromSrc [memCase
        [ fun "bump" [("p", memory inner)] [("", uint256)] Internal Pure
            [field (var "p") "a" +=: lit 1, ret (field (var "p") "a")]
        , fun "h" [] [("", uint256)] Public Pure
            [ decl (memory inner) "p" (structE "Inner" [lit 1])
            , ret (add (callE "bump" [var "p"]) (field (var "p") "a"))
            ]
        ]]
        `rejectsWith` IllTypedContract "C" ["h"]
  , testCase "restrict/struct-array-copy: array de structs de memória para storage" $ do
      fromSrc [memCase [fun "g" [("m", memory (dynArray inner))] [] Internal Nonpayable
        [st "items" =: var "m"]]]
        `rejectsWith` IllTypedContract "C" ["g"]
      assertRightW (fromSrc [memCase [fun "g" [] [] Internal Nonpayable
        [decl (memory outer) "o" (st "stored"), st "stored" =: var "o"]]])
  , testCase "type/memory-push: push em array de memória" $
      fromSrc [memCase [fun "f" [] [] Public Pure
        [decl (memory (dynArray uint256)) "a" (new uint256 (lit 2)), push (var "a") (lit 1)]]]
        `rejectsWith` IllTypedContract "C" ["f"]
  , testCase "type/memory-to-storage-pointer: memória atribuída a ponteiro de storage" $
      fromSrc [memCase [fun "f" [] [] Public Nonpayable
        [decl0 (memory inner) "m", decl inner "s" (var "m")]]]
        `rejectsWith` ElaborationFailed "C" ["f"]
  , testCase "type/struct-with-mapping-in-memory" $
      fromSrc [contractT "C" [struct "S" [("m", mapping uint256 uint256), ("a", uint256)]]
        [] [] [fun "f" [] [] Public Pure [decl0 (memory (named "S")) "s"]] Nothing]
        `rejectsWith` IllTypedContract "C" ["f"]
  , testCase "type/delete-storage-pointer" $
      fromSrc [memCase [fun "f" [] [] Public Nonpayable
        [decl outer "p" (st "stored"), delete (var "p")]]]
        `rejectsWith` IllTypedContract "C" ["f"]
  , testCase "a cópia de storage para memória é explícita na forma anotada" $
      case elabContract (memCase [fun "f" [] [("", uint256)] Public View
             [decl (memory outer) "m" (st "stored"), ret (field (var "m") "a")]]) of
        Just (I.MkContract _ _ [MkFun _ _ _ _ _ [SDecl _ "m" (Just e), _]] _ _ _ _ _) ->
          e @?= EToMem outerT (EState "stored")
        r -> assertFailure (show r)
    -- Valores profundos na fronteira ABI (incremento 3c).
  , testCase "accept/30-abi: memory em funções public/external, construtor e getters" $
      assertRightW (fromSrc [contractT "Abi"
        [ struct "Inner" [("w", uint256), ("list", dynArray uint256)]
        , struct "Outer" [("v", uint256), ("inner", named "Inner"), ("skipped", dynArray uint256)]
        ] []
        [ stateVar Public (named "Outer") "outer" Nothing
        , stateVar Public (dynArray (named "Outer")) "outers" Nothing
        , stateVar Public (dynArray (dynArray uint8)) "grid" Nothing
        ]
        [ fun "set" [("o", memory (named "Outer"))] [] Public Nonpayable [st "outer" =: var "o"]
        , fun "inner" [] [("", memory (named "Inner"))] External View
            [ret (field (st "outer") "inner")]
        , fun "pair" [("xs", memory (arrayOf uint256 2)), ("yss", memory (dynArray (dynArray uint256)))]
            [("", memory (arrayOf uint256 2))] Public Pure [ret (var "xs")]
        ]
        (Just (ctor [("i", memory (named "Inner")), ("row", memory (dynArray uint8))]
          [field (st "outer") "inner" =: var "i", push (st "grid") (var "row")]))])
  , testCase "type/storage-param-public: parâmetro storage em função pública" $
      fromSrc [memCase [fun "g" [("p", inner)] [] Public Nonpayable
        [field (var "p") "a" =: lit 1]]]
        `rejectsWith` IllTypedContract "C" ["g"]
  , testCase "type/getter-nested-mapping: o getter devolveria um mapeamento" $
      fromSrc [contractT "C"
        [ struct "In" [("a", uint256), ("m", mapping uint256 uint256)]
        , struct "Out" [("b", uint256), ("inner", named "In")] ] []
        [stateVar Public (named "Out") "o" Nothing] [] Nothing]
        `rejectsWith` IllTypedContract "C" ["o"]
  , testCase "type/getter-all-members-omitted: o getter não devolveria nada" $
      fromSrc [contractT "C"
        [struct "S" [("xs", dynArray uint256), ("m", mapping uint256 uint256)]] []
        [stateVar Public (named "S") "s" Nothing] [] Nothing]
        `rejectsWith` IllTypedContract "C" ["s"]
    -- Eventos e erros customizados (incremento 4): os casos do corpus tests/minisol.
  , testCase "accept/31-events-errors: structs e arrays, indexed, construtor, storage copiado" $
      assertRightW (fromSrc [withEvents
        [ event "Created" [(addressT, True)]
        , event "Stored" [(uint256, True), (named "Item", False), (arrayOf uint8 2, False)]
        , event "Keys" [(dynArray uint256, True)]
        , event "Nothing" [] ]
        [ customError "Missing" [uint256], customError "Invalid" [named "Item", uint8] ]
        $ contractT "EventsErrors"
        [struct "Item" [("owner", addressT), ("tags", dynArray (uintN 64))]] []
        [stateVar Internal (mapping uint256 (named "Item")) "items" Nothing]
        [ fun "store" [("key", uint256), ("tags", memory (dynArray (uintN 64)))] [] Public Nonpayable
            [ decl (memory (named "Item")) "it" (structE "Item" [sender, var "tags"])
            , ifThen (eq (lengthE (var "tags")) (lit 0)) [revertE "Invalid" [var "it", lit 1]]
            , st "items" ! var "key" =: var "it"
            , decl0 (memory (arrayOf uint8 2)) "pair"
            , emit "Stored" [var "key", st "items" ! var "key", var "pair"] ]
        , fun "check" [("key", uint256)] [("", addressT)] Public View
            [ requireE (ne (field (st "items" ! var "key") "owner") addressZero) "Missing" [var "key"]
            , ret (field (st "items" ! var "key") "owner") ]
        , fun "keys" [("ks", memory (dynArray uint256))] [] Public Nonpayable
            [ emit "Keys" [var "ks"], emit "Nothing" [] ] ]
        (Just (ctor [] [emit "Created" [sender]]))])
  , testCase "type/four-indexed: no máximo três parâmetros indexed" $
      fromSrc [evCase [event "E" (replicate 4 (uint256, True))] [] []]
        `rejectsWith` IllTypedContract "C" ["E"]
  , testCase "type/event-param-mapping e type/error-param-mapping" $ do
      let s = [struct "S" [("m", mapping uint256 uint256)]]
      fromSrc [withEvents [event "E" [(named "S", False)]] [] (contractT "C" s [] [] [] Nothing)]
        `rejectsWith` IllTypedContract "C" ["E"]
      fromSrc [withEvents [] [customError "Er" [named "S"]] (contractT "C" s [] [] [] Nothing)]
        `rejectsWith` IllTypedContract "C" ["Er"]
  , testCase "type/event-function-same-name e type/event-error-same-name" $ do
      fromSrc [evCase [event "f" []] [] [fun "f" [] [] Public Nonpayable []]]
        `rejectsWith` ElaborationFailed "C" ["tipos"]
      fromSrc [evCase [event "E" []] [customError "E" []] []]
        `rejectsWith` ElaborationFailed "C" ["tipos"]
  , testCase "type/emit-error e type/view-emits" $ do
      fromSrc [evCase [] [customError "Er" []] [fun "f" [] [] Public Nonpayable [emit "Er" []]]]
        `rejectsWith` ElaborationFailed "C" ["f"]
      fromSrc [evCase [event "E" []] [] [fun "f" [] [] Public View [emit "E" []]]]
        `rejectsWith` IllTypedContract "C" ["f"]
  , testCase "restrict/indexed-reference-effect: R-INDEXED-REF" $ do
      let bumpF = fun "bump" [("a", memory (dynArray (uintN 64)))] [("", uint256)] Internal Pure
            [var "a" ! lit 0 =: lit 9, ret (lit 1)]
          body args = [ decl (memory (dynArray (uintN 64))) "a" (new (uintN 64) (lit 1))
                      , emit "E" args ]
          withIdx ix = evCase [event "E" [(dynArray (uintN 64), ix), (uint256, False)]] []
      fromSrc [withIdx True [bumpF, fun "f" [] [] Public Nonpayable
          (body [var "a", callE "bump" [var "a"]])]]
        `rejectsWith` IllTypedContract "C" ["f"]
      -- sem indexed, ou sem efeito no irmão, o programa é aceito
      assertRightW (fromSrc [withIdx False [bumpF, fun "f" [] [] Public Nonpayable
          (body [var "a", callE "bump" [var "a"]])]])
      assertRightW (fromSrc [withIdx True [bumpF, fun "f" [] [] Public Nonpayable
          (body [var "a", lit 1])]])
  , testCase "restrict/shadow-event: local com o nome de um evento" $
      fromSrc [evCase [event "E" []] []
          [fun "f" [] [("", uint256)] Public Pure [decl uint256 "E" (lit 1), ret (var "E")]]]
        `rejectsWith` IllTypedContract "C" ["f"]
  ]
  where
    evCase evs ers fs = withEvents evs ers (contract "C" [] fs Nothing)
    inner = named "Inner"
    outer = named "Outer"
    innerT = TStruct "C.Inner" [TUint 256]
    outerT = TStruct "C.Outer" [TUint 256, innerT]
    -- O contrato de accept/29-memory e restrict/struct-array-copy, com as funções dadas.
    memCase fs = contractT "C"
      [struct "Inner" [("a", uint256)], struct "Outer" [("a", uint256), ("inner", inner)]] []
      [stateVar Internal outer "stored" Nothing, stateVar Internal (dynArray inner) "items" Nothing]
      fs Nothing
    a8 = TUint 8
    a16 = TUint 16
    a256 = TUint 256
    isElabError (Left (ElaborationFailed _ _)) = True
    isElabError _ = False
    rejectsWith r err = case r of
      Left e -> e @?= err
      Right _ -> assertFailure "esperava erro"
    assertRightW (Right _) = pure ()
    assertRightW (Left e) = assertFailure (renderTypeError e)

-- * Realizadores

-- | Referência para [Z.quot]/[Z.rem] do Stdlib, escrita a partir da
-- especificação (truncamento em direção a zero; divisor zero dá 0 e x).
refQuot, refRem :: Integer -> Integer -> Integer
refQuot _ 0 = 0
refQuot a b = signum a * signum b * (abs a `div` abs b)
refRem a 0 = a
refRem a b = a - b * refQuot a b

-- | Operação bit a bit em complemento de dois de precisão infinita, bit a bit,
-- independente de 'Data.Bits'.
refBits :: (Bool -> Bool -> Bool) -> Integer -> Integer -> Integer
refBits f a b
  | a `elem` [0, -1] && b `elem` [0, -1] = if f (a == -1) (b == -1) then -1 else 0
  | otherwise = (if f (odd a) (odd b) then 1 else 0) + 2 * refBits f (a `div` 2) (b `div` 2)

realizerTests :: [TestTree]
realizerTests =
  [ testProperty "Z.quot" $ \a b -> zQuot a b === refQuot a b
  , testProperty "Z.rem" $ \a b -> zRem a b === refRem a b
  , testProperty "Z.land" $ \a b -> zLand a b === refBits (&&) a b
  , testProperty "Z.lor" $ \a b -> zLor a b === refBits (||) a b
  , testProperty "Z.lxor" $ \a b -> zLxor a b === refBits (/=) a b
  , testProperty "Z.land com inteiros grandes" $
      forAll (choose (-(2 ^ (300 :: Int)), 2 ^ (300 :: Int))) $ \a ->
      forAll (choose (-(2 ^ (300 :: Int)), 2 ^ (300 :: Int))) $ \b ->
        zLand a b === refBits (&&) a b .&&. zLxor a b === refBits (/=) a b
  , testProperty "Data.Map: get após set (mesma chave)" $
      \(m :: [(Integer, Int)]) k v -> Map.lookup k (Map.insert k v (Map.fromList m)) === Just v
  , testProperty "Data.Map: get após set (outra chave)" $
      \(m :: [(Integer, Int)]) k k' v -> k /= k' ==>
        Map.lookup k' (Map.insert k v (Map.fromList m)) === Map.lookup k' (Map.fromList m)
  , testProperty "Data.Map: mapMaybeWithKey realiza ZMap.mapi (ZMap.get_mapi)" $
      \(m :: [(Integer, Int)]) k (d :: Int) ->
        let mm = Map.fromList m
            f key v = if even (key + fromIntegral v) then Just (v + d) else Nothing
        in Map.lookup k (Map.mapMaybeWithKey f mm) === (Map.lookup k mm >>= f k)
  , testProperty "Data.Map: union realiza ZMap.union (ZMap.get_union)" $
      \(m1 :: [(Integer, Int)]) (m2 :: [(Integer, Int)]) k ->
        let a = Map.fromList m1; b = Map.fromList m2
        in Map.lookup k (Map.union a b)
             === maybe (Map.lookup k b) Just (Map.lookup k a)
  , testProperty "Z.of_nat e Z.to_nat (nat e Z são Integer)" $
      \(n :: Integer) -> zOfNat (abs n) === abs n .&&. zToNat n === max 0 n
  , testProperty "Data.Map: foldrWithKey realiza ZMap.sum" $
      \(m :: [(Integer, Int)]) ->
        let f k v = k * fromIntegral v
        in zmapSum f (Map.fromList m) === sum [f k v | (k, v) <- Map.toList (Map.fromList m)]
  , testProperty "Data.Map: intersection realiza SMap.restrict" $
      \(m :: [(String, Int)]) (d :: [(String, Bool)]) k ->
        let mm = Map.fromList m; dd = Map.fromList d
        in Map.lookup k (Map.intersection mm dd)
             === (if Map.member k dd then Map.lookup k mm else Nothing)
  , testProperty "divisão checked em uint8 (Values.eval_binop)" $
      forAll (choose (0, 255)) $ \a -> forAll (choose (0, 255)) $ \b ->
        evalBinop BDiv (TUint 8) Chk (VInt a) (VInt b)
          === Just (if b == 0 then XRev (RPanic 0x12) else XOk (VInt (a `quot` b)))
  , testProperty "soma checked e unchecked em uint8" $
      forAll (choose (0, 255)) $ \a -> forAll (choose (0, 255)) $ \b ->
        evalBinop BAdd (TUint 8) Chk (VInt a) (VInt b)
          === Just (if a + b <= 255 then XOk (VInt (a + b)) else XRev (RPanic 0x11))
        .&&. evalBinop BAdd (TUint 8) Wrap (VInt a) (VInt b)
          === Just (XOk (VInt ((a + b) `mod` 256)))
  ]

-- * Atribuição composta (tests/semantica/test/Compound.t.sol, ADR 0027). O
-- test_placeOnce usa um índice com efeito, que R-EFFECTS exclui do MiniSol.

compoundTarget :: Scontract
compoundTarget = contract "CompoundTarget"
  [stateVar Public (mapping uint256 uint256) "m" Nothing]
  [ fun "failKey" [] [("", uint256)] External Pure [revertMsg "key"]
  , fun "rhsAndPlaceFail" [("p", uint256)] [] External Nonpayable
      [var "m" ! extCall thisE "failKey" [] +=: pow (lit 30) (var "p")]
  , fun "placeBeforeOp" [("d", uint256)] [] External Nonpayable
      [opAssign BDiv (var "m" ! extCall thisE "failKey" []) (var "d")]
  ]
  Nothing

compoundTests :: [TestTree]
compoundTests =
  [ testCase "Compound.t.sol: test_rhsBeforePlace" $ do
      fst (call alice a "rhsAndPlaceFail" [uint 113] w0) @?= Reverted (RevertPanic 0x11)
      fst (call alice a "rhsAndPlaceFail" [uint 1] w0) @?= Reverted (RevertError "key")
      fst (call alice a "placeBeforeOp" [uint 0] w0) @?= Reverted (RevertError "key")
  ]
  where
    (a, w0) = deployedAt alice "CompoundTarget" []
      (either (error . renderTypeError) id (fromSrc [compoundTarget]))

-- | Um programa sem declarações de nível de arquivo.
fromSrc :: [Scontract] -> Either TypeError World
fromSrc = newWorldFromSource . I.programOf
