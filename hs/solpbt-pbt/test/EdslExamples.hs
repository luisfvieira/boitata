-- | Os exemplos na EDSL (F5, ADR 0020): todos se elaboram, têm a mesma
-- interface externa que as versões escritas com "SolPbt.Core.Build" (cujos
-- resultados são confirmados no EVM) e o mesmo comportamento em sequências
-- aleatórias de transações do gerador do motor, inclusive getters. (Fica nos
-- testes do motor porque usa o gerador de chamadas: os testes da EDSL não
-- dependem de solpbt-pbt, que depende de solpbt-syntax, cujos testes usam a
-- EDSL.)
module EdslExamples (exampleTests) where

import Data.List (sortOn)
import qualified SolPbt.Core.Examples as B
import SolPbt.Core.Interp (Scontract, Sprogram, programOf)
import SolPbt.Core.World
import SolPbt.EDSL (AnyContract, anyContract, elaborateProgram, newWorldEdsl)
import SolPbt.EDSL.Examples.Adoption (adoptionM1)
import qualified SolPbt.EDSL.Examples.Bank as Bank
import SolPbt.EDSL.Examples.Catalog (catalog)
import SolPbt.EDSL.Examples.CoinFlip (coinFlip)
import SolPbt.EDSL.Examples.Crowdfund (crowdfund)
import SolPbt.EDSL.Examples.FeeVault (feeVault)
import SolPbt.EDSL.Examples.Ledger (ledger)
import SolPbt.EDSL.Examples.MyToken (myTokenM1, myTokenM1SelfTransfer, myTokenM1Unchecked)
import SolPbt.EDSL.Examples.Payroll (payroll)
import qualified SolPbt.EDSL.Examples.Market as Market
import qualified SolPbt.EDSL.Examples.Ring as Ring
import qualified SolPbt.EDSL.Examples.Pool as Pool
import qualified SolPbt.EDSL.Examples.Profiles as Profiles
import SolPbt.EDSL.Examples.Registry (registry)
import SolPbt.EDSL.Examples.Timelock (timelock)
import SolPbt.EDSL.Examples.ValueTypes (valueTypes)
import qualified SolPbt.EDSL.Examples.Vault as Vault
import SolPbt.PBT.Call (Call (..), Entry (..), Step (..), callTx, renderCall)
import SolPbt.PBT.Gen (GenEnv (..), genCall, remember)
import Test.QuickCheck hiding (Success)
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.QuickCheck (testProperty)

alice, bob, carol :: Address
alice = 0xA11CE
bob = 0xB0B
carol = 0xCA201

actors :: [Address]
actors = [alice, bob, carol]

-- | Um exemplo: a versão de "SolPbt.Core.Examples", a da EDSL e a implantação
-- dos contratos que as sequências chamam.
data Example = Example
  { exName :: String
  , exBuild :: Sprogram
  , exEdsl :: [AnyContract]
  , exSetup :: World -> Either String ([Address], World)
  }

dep :: Address -> String -> [Dval] -> World -> Either String (Address, World)
dep from n args w = case deploy from n args w of
  (Success [], a, w') -> Right (a, w')
  (o, _, _) -> Left ("implantação de " <> n <> ": " <> renderOutcome o)

single :: String -> [Scontract] -> AnyContract -> [Dval] -> Example
single n b e args = Example n (programOf b) [e] (\w -> (\(a, w') -> ([a], w')) <$> dep alice n args w)

examples :: [Example]
examples =
  [ single "MyTokenM1" [B.myTokenM1Source] (anyContract myTokenM1) [uint 100]
  , single "MyTokenM1SelfTransfer" [B.myTokenM1SelfTransferSource] (anyContract myTokenM1SelfTransfer)
      [uint 100]
  , single "MyTokenM1Unchecked" [B.myTokenM1UncheckedSource] (anyContract myTokenM1Unchecked) [uint 100]
  , single "AdoptionM1" [B.adoptionM1Source] (anyContract adoptionM1) []
  , single "ValueTypes" [B.valueTypesSource] (anyContract valueTypes) []
  , single "Registry" [B.registrySource] (anyContract registry) []
  , single "Ledger" [B.ledgerSource] (anyContract ledger) []
  , single "Payroll" [B.payrollSource] (anyContract payroll) [structV [address alice, uint 5]]
  , single "Catalog" [B.catalogSource] (anyContract catalog) [uint 100]
  , single "FeeVault" [B.feeVaultSource] (anyContract feeVault) [uint 300, uint 0]
  , single "Timelock" [B.timelockSource] (anyContract timelock) [uint 10]
  , single "Crowdfund" [B.crowdfundSource] (anyContract crowdfund) [address carol, uint 50, uint 100]
  , Example "Vault" B.vaultSource Vault.vaultProgram $ \w0 -> do
      (v, w1) <- dep alice "Vault" [] w0
      (s, w2) <- dep alice "Saver" [address v] w1
      (a, w3) <- dep bob "Attacker" [address v] w2
      pure ([v, s, a], w3)
  , Example "Bank" B.bankSource Bank.bankProgram $ \w0 -> do
      (b, w1) <- dep alice "Bank" [] w0
      (vb, w2) <- dep alice "VulnerableBank" [] w1
      (a, w3) <- dep bob "Attacker" [address vb] w2
      pure ([b, vb, a], w3)
  , single "CoinFlip" [B.coinFlipSource] (anyContract coinFlip) [address alice, address bob]
  , Example "Profiles" B.profilesSource Profiles.profilesProgram $ \w0 -> do
      (p, w1) <- dep alice "Profiles" [] w0
      (pr, w2) <- dep alice "Prober" [address p] w1
      pure ([p, pr], w2)
  , Example "Pool" B.poolSource Pool.poolProgram $ \w0 -> do
      (p, w1) <- dep alice "Pool" [] w0
      (r, w2) <- dep alice "Router" [address p] w1
      (t, w3) <- dep alice "PoolTest" [address p] w2
      pure ([p, r, t], w3)
  , Example "Market" B.marketSource Market.marketProgram $ \w0 -> do
      (b, w1) <- dep alice "Book" [] w0
      (tr, w2) <- dep alice "Trader" [address b] w1
      (t, w3) <- dep alice "BookTest" [address b] w2
      pure ([b, tr, t], w3)
  , Example "Ring" B.ringSource Ring.ringProgram $ \w0 -> do
      (wt, w1) <- dep alice "Watcher" [] w0
      (r, w2) <- dep alice "Ring" [address wt] w1
      (t, w3) <- dep alice "RingTest" [address r] w2
      pure ([wt, r, t], w3)
  ]

-- | O mundo inicial: os atores com ether e os contratos implantados.
setup :: Example -> Either String World -> Either String ([Address], World)
setup ex ew = do
  w <- ew
  exSetup ex (foldr (\a -> deal a (10 ^ (20 :: Int))) w actors)

exampleTests :: TestTree
exampleTests = testGroup "exemplos na EDSL"
  [ testGroup "elaboram e passam no type checker extraído"
      [ testCase (exName ex) (either assertFailure (const (pure ())) (elaborateProgram (exEdsl ex)))
      | ex <- examples ]
  , testGroup "mesma interface externa que a versão Build"
      [ testCase (exName ex) (sameInterface ex) | ex <- examples ]
  , testGroup "mesmo comportamento que a versão Build (sequências aleatórias)"
      [ testProperty (exName ex) (withNumTests 150 (sameBehavior ex)) | ex <- examples ]
  ]

worlds :: Example -> Either String (([Address], World), ([Address], World))
worlds ex = do
  b <- setup ex (either (Left . renderTypeError) Right (newWorldFromSource (exBuild ex)))
  e <- setup ex (newWorldEdsl (exEdsl ex))
  pure (b, e)

interfaceOf :: World -> Address -> Maybe [EntrySig]
interfaceOf w a = do
  n <- codeAt a w
  c <- findContract n w
  pure (sortOn entryName (externalInterface c))

sameInterface :: Example -> Assertion
sameInterface ex = case worlds ex of
  Left err -> assertFailure err
  Right ((ts, wb), (ts', we)) -> do
    ts' @?= ts
    mapM_ (\a -> interfaceOf we a @?= interfaceOf wb a) ts

-- | Todas as entradas externas dos alvos, inclusive getters.
entriesOf :: World -> [Address] -> [Entry]
entriesOf w ts =
  [ Entry a n s
  | a <- ts, Just n <- [codeAt a w], Just c <- [findContract n w], s <- externalInterface c ]

genCalls :: GenEnv -> [Entry] -> Int -> Gen [Call]
genCalls _ _ 0 = pure []
genCalls env es n = do
  c <- genCall env es
  (c :) <$> genCalls (remember (StepCall c) env) es (n - 1)

sameBehavior :: Example -> Property
sameBehavior ex = case worlds ex of
  Left err -> counterexample err False
  Right ((ts, wb), (_, we)) ->
    let es = entriesOf wb ts
        env = GenEnv actors ts [0, 1, 5, 10, 100] [] False 0 []
    in forAllShrinkShow (choose (1, 25) >>= genCalls env es) shrinkList' (unlines . map (renderCall [])) $
         \calls -> go calls wb we
  where
    shrinkList' = shrinkList (const [])
    go [] _ _ = property True
    go (c : cs) wb we =
      let (ob, wb') = runTx (callTx c) wb
          (oe, we') = runTx (callTx c) we
      in counterexample (renderCall [] c) $
           (ob, lastEvents wb') === (oe, lastEvents we') .&&. go cs wb' we'
