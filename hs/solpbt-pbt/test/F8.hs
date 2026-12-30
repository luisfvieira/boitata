{-# LANGUAGE LambdaCase #-}

-- | A F8 completa (ADR 0023): propriedades em Solidity, o atacante gerado,
-- envios de ether e mudanças do bloco nas sequências, a codificação ABI e os
-- testes Foundry exportados (golden em @tests/pbt/export@; com
-- @SOLPBT_ACCEPT=1@, são reescritos). Os testes exportados são executados no
-- EVM, nos dois geradores, por @scripts/check-pbt-export.py@.
module F8 (f8Tests) where

import Control.Monad (forM_, unless)
import Data.List (isInfixOf, sort)
import Fixtures
import SolPbt.Core.Build
import SolPbt.Core.Examples (myTokenM1SelfTransferSource, myTokenM1UncheckedSource)
import SolPbt.Core.Interp (Scontract (..), Sprogram, addContracts, contractsOf, programOf)
import SolPbt.Core.World
import SolPbt.EDSL.Gen (genProgram)
import SolPbt.PBT
import SolPbt.PBT.Abi
import SolPbt.PBT.Attacker (attackerFor, attackerName)
import SolPbt.PBT.Foundry
import qualified Data.Text as T
import SolPbt.Syntax (renderProgram)
import System.Directory (doesFileExist)
import System.Environment (lookupEnv)
import Test.QuickCheck (counterexample, forAllBlind, property, withNumTests)
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.QuickCheck (testProperty)

f8Tests :: TestTree
f8Tests = testGroup "F8 completa (ADR 0023)"
  [ testGroup "propriedades em Solidity" solidityTests
  , testGroup "atacante gerado" attackerTests
  , testGroup "envios e bloco" stepTests
  , testGroup "codificação ABI" abiTests
  , testGroup "testes Foundry exportados" exportTests
  ]

a1 :: Address
a1 = 0x10000

seeds :: [Int]
seeds = [1 .. 10]

cxOf :: Report -> IO Counterexample
cxOf (Failed _ cx _) = pure cx
cxOf r = assertFailure ("esperava uma falha: " <> renderReport r)

-- | Remetente, função, argumentos e valor de um passo de chamada.
callShape :: Step -> Maybe (Address, String, [Dval], Integer)
callShape (StepCall c) = Just (callSender c, callEntryName c, callArgs c, callValue c)
callShape _ = Nothing

forSeeds :: IO Campaign -> (Int -> Counterexample -> Assertion) -> Assertion
forSeeds mk k = do
  c <- mk
  forM_ seeds $ \s -> cxOf (checkWithSeed s defaultConfig c) >>= k s

-- * Propriedades em Solidity

solidityTests :: [TestTree]
solidityTests =
  [ testCase "invariant_* de um contrato de teste: a transferência para si mesmo" $
      forSeeds tokenSupplyCampaign $ \_ cx -> do
        c <- tokenSupplyCampaign
        let t = campaignTargets c !! 1
        cxFailure cx @?= SolidityInvariantBroken t "TokenSupplyTest" "invariant_actorsWithinSupply"
        map (callShape . fst) (cxSteps cx) @?= [Just (a1, "transfer", [address a1, uint 1], 0)]
  , testCase "property_* com argumentos: a média de 1 e 1" $
      forSeeds averageCampaign $ \_ cx -> do
        cxFailure cx @?= PropertyFalsified "Average" "property_averageBetween"
        map (callShape . fst) (cxSteps cx) @?= [Just (a1, "property_averageBetween", [uint 1, uint 1], 0)]
  , testCase "property_* que reverte descarta o caso" $ do
      let src = contract "Pre" []
            [ fun "property_nonzero" [("x", uint256)] [("", boolT)] Public Pure
                [require (ne (var "x") (lit 0)), ret (litBool True)] ]
            Nothing
      (a, s) <- either fail pure $ runSetup (programOf [src]) (deployContract a1 "Pre" [])
      let r = checkWithSeed 1 defaultConfig (fromSetup s [a] defaultActors [])
      assertBool (renderReport r) (isPassed r)
  , testCase "invariant_* e property_* mal declaradas são rejeitadas" $ do
      let bad1 = contract "Bad1" []
            [ fun "invariant_x" [("y", uint256)] [("", boolT)] Public View [ret (litBool True)]
            , fun "f" [] [] Public Nonpayable [] ] Nothing
          bad2 = contract "Bad2" [stateVar Public uint256 "n" Nothing]
            [ fun "property_y" [] [("", boolT)] Public Nonpayable [st "n" +=: lit 1, ret (litBool True)] ]
            Nothing
      forM_ [(bad1, "Bad1"), (bad2, "Bad2")] $ \(src, n) -> do
        (a, s) <- either fail pure $ runSetup (programOf [src]) (deployContract a1 n [])
        case checkWithSeed 1 defaultConfig (fromSetup s [a] defaultActors []) of
          SetupError e -> assertBool e (n `isInfixOf` e)
          r -> assertFailure ("esperava SetupError: " <> renderReport r)
  , testCase "invariant_* que reverte conta como quebrado" $ do
      let src = contract "Rev" [stateVar Public uint256 "n" Nothing]
            [ fun "bump" [] [] Public Nonpayable [st "n" +=: lit 1]
            , fun "invariant_small" [] [("", boolT)] Public View
                [require (lt (st "n") (lit 2)), ret (litBool True)] ]
            Nothing
      (a, s) <- either fail pure $ runSetup (programOf [src]) (deployContract a1 "Rev" [])
      cx <- cxOf (checkWithSeed 1 defaultConfig (fromSetup s [a] defaultActors []))
      cxFailure cx @?= SolidityInvariantBroken a "Rev" "invariant_small"
      map (fmap (\(_, f, _, _) -> f) . callShape . fst) (cxSteps cx) @?= [Just "bump", Just "bump"]
  , testCase "invariant_* sem retorno (como no Foundry) só quebra revertendo (ADR 0025)" $ do
      let src = contract "Void" [stateVar Public uint256 "n" Nothing]
            [ fun "bump" [] [] Public Nonpayable [st "n" +=: lit 1]
            , fun "invariant_small" [] [] Public View [require (lt (st "n") (lit 3))] ]
            Nothing
      (a, s) <- either fail pure $ runSetup (programOf [src]) (deployContract a1 "Void" [])
      let c = fromSetup s [a] defaultActors []
      cx <- cxOf (checkWithSeed 1 defaultConfig c)
      cxFailure cx @?= SolidityInvariantBroken a "Void" "invariant_small"
      length (cxSteps cx) @?= 3
      -- o teste Foundry exportado chama a função e devolve true se ela não reverte
      out <- either assertFailure pure (exportFoundry defaultExport c (checkWithSeed 1 defaultConfig c))
      assertBool out (")).invariant_small();" `isInfixOf` out && "return true;" `isInfixOf` out)
  ]

-- * Atacante gerado

attackerTests :: [TestTree]
attackerTests =
  [ testCase "o Bank correto satisfaz o invariante, com o atacante gerado" $ do
      c <- bankSolvencyCampaign "Bank"
      let r = checkWithSeed 5 defaultConfig c
      assertBool (renderReport r) (isPassed r)
  , testCase "a reentrância no VulnerableBank: depósito, depósito do atacante, arm e saque" $
      forSeeds (bankSolvencyCampaign "VulnerableBank") $ \s cx -> do
        c <- bankSolvencyCampaign "VulnerableBank"
        let t = campaignTargets c !! 2
            shapes = map (callShape . fst) (cxSteps cx)
            names = [f | Just (_, f, _, _) <- shapes]
        cxFailure cx @?= SolidityInvariantBroken t "BankSolvencyTest" "invariant_solvent"
        assertEqual ("semente " <> show s <> ": " <> show shapes) 4 (length shapes)
        sort names @?= sort ["deposit", "call_deposit", "arm_withdraw", "call_withdraw"]
        last names @?= "call_withdraw"
        [v | Just (_, f, _, v) <- shapes, f `elem` ["deposit", "call_deposit"]] @?= [1, 1]
  , testCase "o atacante envolve só funções que mudam o estado, com parâmetros de tipo valor" $ do
      let sp = bankLike
      atk <- either fail pure (attackerFor sp ["Target"])
      case newWorldFromSource (addContracts sp [atk]) of
        Left e -> assertFailure (renderTypeError e)
        Right w -> case findContract (attackerName sp) w of
          Nothing -> assertFailure "sem atacante"
          Just ct -> sort [entryName e | e <- externalInterface ct, entryKind e == FunctionEntry]
            @?= sort ["call_put", "arm_put", "call_take", "arm_take"]
  , testProperty "o atacante de contratos aleatórios da EDSL passa no type checker" $
      withNumTests 200 $ forAllBlind genProgram $ \case
        Left err -> counterexample ("montagem: " <> err) False
        Right p ->
          let names = [n | MkSContract n _ _ _ _ _ _ _ _ False _ _ <- contractsOf p]
          in case attackerFor p names of
               Left e -> counterexample e False
               Right atk -> case newWorldFromSource (addContracts p [atk]) of
                 Left e -> counterexample (renderTypeError e <> "\n" <> T.unpack (renderProgram (addContracts p [atk]))) False
                 Right _ -> property True
  ]
  where
    bankLike :: Sprogram
    bankLike = programOf
      [ contractT "Target" [struct "P" [("x", uint256)]] []
          [stateVar Public uint256 "n" Nothing]
          [ fun "put" [("x", uint256), ("who", addressT)] [] Public Payable [st "n" +=: var "x"]
          , fun "take" [] [] Public Nonpayable [st "n" =: lit 0]
          , fun "peek" [] [("", uint256)] Public View [ret (st "n")]
          , fun "many" [("xs", memory (dynArray uint256))] [] Public Nonpayable []
          , fun "invariant_ok" [] [("", boolT)] Public View [ret (litBool True)]
          ]
          Nothing ]

-- * Envios e bloco

stepTests :: [TestTree]
stepTests =
  [ testCase "um bug que depende do tempo: warp até o fim, settle e bid" $
      forSeeds auctionCampaign $ \_ cx -> do
        cxFailure cx @?= PanicRaised 0x01
        case map fst (cxSteps cx) of
          [StepWarp d, s1, s2] -> do
            d @?= 1000
            callShape s1 @?= Just (a1, "settle", [], 0)
            callShape s2 @?= Just (a1, "bid", [uint 0], 0)
          other -> assertFailure (show other)
  , testCase "envios de ether executam receive: um envio de 1001 wei" $
      forSeeds piggyCampaign $ \_ cx -> do
        cxFailure cx @?= PanicRaised 0x01
        case map fst (cxSteps cx) of
          [StepSend from t v] -> do
            from @?= a1
            sendContract t @?= "Piggy"
            v @?= 1001
          other -> assertFailure (show other)
  , testCase "sem mudanças do bloco (cfgBlockSteps = False), o leilão passa" $ do
      c <- auctionCampaign
      let r = checkWithSeed 1 defaultConfig {cfgBlockSteps = False} c
      assertBool (renderReport r) (isPassed r)
  , testCase "o relatório mostra o warp e o envio" $ do
      c <- auctionCampaign
      let txt = renderReport (checkWithSeed 1 defaultConfig c)
      assertBool txt ("1. warp +1000 s" `isInfixOf` txt)
      p <- piggyCampaign
      let txt' = renderReport (checkWithSeed 1 defaultConfig p)
      assertBool txt' ("actor1 → Piggy(piggy) transfer of 1001 wei" `isInfixOf` txt')
  , testCase "o roteiro refaz o mundo: mesmos passos, mesmo estado" $ do
      c <- tokenSupplyCampaign
      case campaignSetup c of
        Nothing -> assertFailure "sem roteiro"
        Just s -> do
          length [() | SetupDeploy {} <- setupSteps s] @?= 2
          take 1 (setupSteps s) @?= [SetupBlock 1 1 0]
          setupLabels s @?= zip (reverse (campaignTargets c)) ["supplyTest", "token"]
  ]

-- * ABI

abiTests :: [TestTree]
abiTests =
  [ testCase "escalares" $ do
      fmap hexBytes (abiEncode [TUint 256, TBool] [uint 1, bool True]) @?=
        Just (pad "1" <> pad "1")
      fmap hexBytes (abiEncode [TInt 8] [int (-1)]) @?= Just (replicate 64 'f')
      fmap hexBytes (abiEncode [TBytes 2] [bytes 0x1234]) @?= Just ("1234" <> replicate 60 '0')
  , testCase "array dinâmico e struct com array (cabeça e cauda)" $ do
      fmap hexBytes (abiEncode [TDArray (TUint 8)] [arrayV [uint 1, uint 2]]) @?=
        Just (pad "20" <> pad "2" <> pad "1" <> pad "2")
      fmap hexBytes (abiEncode [TUint 256, TStruct "S" [TUint 256, TDArray (TUint 256)]]
                       [uint 7, structV [uint 5, arrayV [uint 9]]]) @?=
        Just (pad "7" <> pad "40" <> pad "5" <> pad "40" <> pad "1" <> pad "9")
      fmap hexBytes (abiEncode [TArray (TUint 8) 2, TUint 8] [arrayV [uint 1, uint 2], uint 3]) @?=
        Just (pad "1" <> pad "2" <> pad "3")
  , testCase "Error(string) e Panic(uint256)" $ do
      revertData (RevertPanic 0x11) @?= Just (RawData ([0x4e, 0x48, 0x7b, 0x71] <> word 0x11))
      revertData (RevertError "ab") @?= Just (RawData (fromHex
        ( "08c379a0" <> pad "20" <> pad "2" <> "6162" <> replicate 60 '0')))
  , testCase "assinaturas canônicas" $ do
      parseSignature "Bad(uint256,(address,uint64)[],bytes4[2])" @?=
        Just ("Bad", [TUint 256, TDArray (TStruct "" [TAddress, TUint 64]), TArray (TBytes 4) 2])
      parseSignature "NothingToWithdraw()" @?= Just ("NothingToWithdraw", [])
  ]
  where
    pad x = replicate (64 - length x) '0' <> x
    fromHex (x : y : rest) = fromInteger (read ['0', 'x', x, y]) : fromHex rest
    fromHex _ = []

-- * Exportação

data ExportCase = ExportCase
  { ecName :: String
  , ecCampaign :: IO Campaign
  , ecSource :: ExportSource
  , ecStrict :: Bool
  }

exportCases :: [ExportCase]
exportCases =
  [ ExportCase "TokenSupplyCounterexample" tokenSupplyCampaign (ImportFiles ["../TokenSupply.sol"]) True
  , ExportCase "BankReentrancyCounterexample" (bankSolvencyCampaign "VulnerableBank")
      (ImportFiles ["../BankSolvency.sol"]) True
  , ExportCase "BankReentrancyReadable" (bankSolvencyCampaign "VulnerableBank")
      (ImportFiles ["../BankSolvency.sol"]) False
  , ExportCase "AverageCounterexample" averageCampaign (ImportFiles ["../Average.sol"]) True
  , ExportCase "AuctionCounterexample" auctionCampaign (ImportFiles ["../Auction.sol"]) True
  , ExportCase "MyTokenSelfTransferCounterexample" (tokenCampaignS myTokenM1SelfTransferSource) InlineProgram True
  , ExportCase "MyTokenUncheckedCounterexample" (tokenCampaignS myTokenM1UncheckedSource) InlineProgram True
  , ExportCase "CounterCounterexample" counterCampaignS InlineProgram True
  , ExportCase "BatchCounterexample" batchCampaignS InlineProgram True
  , ExportCase "CrowdfundCounterexample" (crowdfundCampaignS crowdfundSilent) InlineProgram True
  , ExportCase "PiggyCounterexample" piggyCampaign InlineProgram True
  ]

exportTests :: [TestTree]
exportTests =
  [ testCase (ecName ec) (golden ec) | ec <- exportCases ]
  <> [ testCase "exportar exige uma falha e um roteiro" $ do
         c <- averageCampaign
         assertBool "Passed" (either (const True) (const False) (exportFoundry defaultExport c (Passed 1 1 1 0)))
         let r = checkWithSeed 1 defaultConfig c
         assertBool "sem roteiro" (either (const True) (const False)
           (exportFoundry defaultExport c {campaignSetup = Nothing} r)) ]

golden :: ExportCase -> Assertion
golden ec = do
  c <- ecCampaign ec
  let r = checkWithSeed 1 defaultConfig c
      cfg = ExportConfig (ecSource ec) (ecName ec) (ecStrict ec)
  out <- either assertFailure pure (exportFoundry cfg c r)
  let path = exportDir <> "/" <> ecName ec <> ".t.sol"
  accept <- maybe False (/= "") <$> lookupEnv "SOLPBT_ACCEPT"
  if accept
    then writeFile path out
    else do
      ok <- doesFileExist path
      unless ok (assertFailure (path <> " não existe (rode com SOLPBT_ACCEPT=1)"))
      old <- readFile path
      assertBool (path <> " difere da exportação (rode com SOLPBT_ACCEPT=1)") (length old == length out && old == out)
