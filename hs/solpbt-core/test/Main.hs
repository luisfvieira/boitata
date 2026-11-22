module Main (main) where

import qualified Data.Map.Strict as Map
import SolPbt.Core.Build
import SolPbt.Core.Examples
import SolPbt.Core.Interp (Binop (..), Contract (..), Mode (..), Mutability (..),
                           Revdata (..), Stmt (..), Ty (..), Value (..), Visibility (..),
                           Xres (..), evalBinop, zQuot, zRem)
import SolPbt.Core.World
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.QuickCheck hiding (Success)

main :: IO ()
main = defaultMain $ testGroup "solpbt-core (F4: API de execução)"
  [ testGroup "type checker" typecheckTests
  , testGroup "MyTokenM1" tokenTests
  , testGroup "AdoptionM1" adoptionTests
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

balance :: Address -> World -> Maybe Value
balance a = getter token "balanceOf" [address a]

supply :: World -> Maybe Value
supply = getter token "totalSupply" []

-- | Estados comparados pelo que os getters observam.
observe :: World -> [Maybe Value]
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
            held = sum [n | Just (VInt n) <- map (`balance` final) holders]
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
        @?= Just ([TAddress, TAddress], [uint256])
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
          (_, a, w) = deploy alice "Loop" [] (withFuel 5000 (world [loopC]))
          (o, w') = call alice a "spin" [] w
      o @?= OutOfFuel
      getter a "n" [] w' @?= Just (uint 0)
  , testCase "block.timestamp vem do mundo (warp)" $ do
      let clock = contract "Clock" []
            [fun "now" [] [("t", uint256)] Public View [ret timestamp]] Nothing
          (_, a, w) = deploy alice "Clock" [] (world [clock])
      query alice a "now" [] (warp 1234 w) @?= Success [uint 1234]
  , testCase "renderOutcome" $ do
      renderOutcome (Reverted (RevertPanic 0x11)) @?= "revert Panic(0x11): estouro aritmético"
      renderOutcome (Success [bool True, uint 7]) @?= "ok (true, 7)"
  ]

-- * Type checker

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
  , testCase "return sem valor numa função com retorno" $
      rejects [withFun (fun "f" [] [("r", uint256)] Public Nonpayable [ret0])]
        (IllTypedContract "MyTokenM1" ["f"])
  , testCase "R-SIMPLE-TARGET: m[k] = g() com g mutável" $
      rejects [withFuns
        [ fun "f" [] [] Public Nonpayable [st "balanceOf" ! litAddr 1 =: callE "g" []]
        , fun "g" [] [("r", uint256)] Internal Nonpayable [] ]]
        (IllTypedContract "MyTokenM1" ["f"])
  , testCase "declaração como corpo de if" $
      rejects [withFun (fun "f" [] [] Public Pure
        [SIf (litBool True) (decl0 uint256 "x") (SBlock [])])]
        (IllTypedContract "MyTokenM1" ["f"])
  , testCase "literal fora da faixa" $
      rejects [withFun (fun "f" [] [("r", uint256)] Public Pure [ret (lit (uintMax + 1))])]
        (IllTypedContract "MyTokenM1" ["f"])
  , testCase "membro com o nome de um contrato" $
      rejects [withFun (fun "MyTokenM1" [] [] Public Pure [])]
        (IllTypedContract "MyTokenM1" [])
  ]
  where
    withFuns fds = case myTokenM1 of MkContract n vs fs c -> MkContract n vs (fs ++ fds) c
    withFun fd = withFuns [fd]
    assertRight (Right _) = pure ()
    assertRight (Left e) = assertFailure (renderTypeError e)
    rejects p err = case newWorld p of
      Left e -> e @?= err
      Right _ -> assertFailure "esperava erro de tipo"

-- * Realizadores

-- | Referência para [Z.quot]/[Z.rem] do Stdlib, escrita a partir da
-- especificação (truncamento em direção a zero; divisor zero dá 0 e x).
refQuot, refRem :: Integer -> Integer -> Integer
refQuot _ 0 = 0
refQuot a b = signum a * signum b * (abs a `div` abs b)
refRem a 0 = a
refRem a b = a - b * refQuot a b

realizerTests :: [TestTree]
realizerTests =
  [ testProperty "Z.quot" $ \a b -> zQuot a b === refQuot a b
  , testProperty "Z.rem" $ \a b -> zRem a b === refRem a b
  , testProperty "Data.Map: get após set (mesma chave)" $
      \(m :: [(Integer, Int)]) k v -> Map.lookup k (Map.insert k v (Map.fromList m)) === Just v
  , testProperty "Data.Map: get após set (outra chave)" $
      \(m :: [(Integer, Int)]) k k' v -> k /= k' ==>
        Map.lookup k' (Map.insert k v (Map.fromList m)) === Map.lookup k' (Map.fromList m)
  , testProperty "Data.Map: intersection realiza SMap.restrict" $
      \(m :: [(String, Int)]) (d :: [(String, Bool)]) k ->
        let mm = Map.fromList m; dd = Map.fromList d
        in Map.lookup k (Map.intersection mm dd)
             === (if Map.member k dd then Map.lookup k mm else Nothing)
  , testProperty "divisão checked em uint8 (Values.eval_binop)" $
      forAll (choose (0, 255)) $ \a -> forAll (choose (0, 255)) $ \b ->
        evalBinop BDiv uint8 Chk (VInt a) (VInt b)
          === Just (if b == 0 then XRev (RPanic 0x12) else XOk (VInt (a `quot` b)))
  , testProperty "soma checked e unchecked em uint8" $
      forAll (choose (0, 255)) $ \a -> forAll (choose (0, 255)) $ \b ->
        evalBinop BAdd uint8 Chk (VInt a) (VInt b)
          === Just (if a + b <= 255 then XOk (VInt (a + b)) else XRev (RPanic 0x11))
        .&&. evalBinop BAdd uint8 Wrap (VInt a) (VInt b)
          === Just (XOk (VInt ((a + b) `mod` 256)))
  ]
