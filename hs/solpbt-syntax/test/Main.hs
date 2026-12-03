-- | Testes do pretty-printer (F6, ADR 0021) e do parser (F7, ADR 0022).
--
-- Golden tests: os exemplos da EDSL impressos em @test/golden/<Exemplo>.sol@
-- (com @SOLPBT_ACCEPT=1@, os arquivos são reescritos), e lidos de volta pelo
-- parser. O CI compila os arquivos golden com o solc (legado e via-IR) e roda
-- contra eles os testes dos exemplos no EVM (@scripts/check-pretty.py@). O
-- parser também é conferido no corpus do MiniSol e na propriedade
-- @parse ∘ pretty = canonical@ (módulo "RoundTrip").
module Main (main) where

import qualified Data.Text as T
import qualified Data.Text.IO as T
import SolPbt.EDSL (AnyContract, anyContract, compileProgram)
import qualified SolPbt.EDSL.Examples.Adoption as Adoption
import qualified SolPbt.EDSL.Examples.Bank as Bank
import qualified SolPbt.EDSL.Examples.Catalog as Catalog
import qualified SolPbt.EDSL.Examples.CoinFlip as CoinFlip
import qualified SolPbt.EDSL.Examples.Crowdfund as Crowdfund
import qualified SolPbt.EDSL.Examples.FeeVault as FeeVault
import qualified SolPbt.EDSL.Examples.Ledger as Ledger
import qualified SolPbt.EDSL.Examples.MyToken as MyToken
import qualified SolPbt.EDSL.Examples.Payroll as Payroll
import qualified SolPbt.EDSL.Examples.Registry as Registry
import qualified SolPbt.EDSL.Examples.Timelock as Timelock
import qualified SolPbt.EDSL.Examples.Market as Market
import qualified SolPbt.EDSL.Examples.Ring as Ring
import qualified SolPbt.EDSL.Examples.Pool as Pool
import qualified SolPbt.EDSL.Examples.Profiles as Profiles
import qualified SolPbt.EDSL.Examples.ValueTypes as ValueTypes
import qualified SolPbt.EDSL.Examples.Vault as Vault
import Corpus (corpusTests)
import Loops (loopTests)
import ParseUnit (parseUnitTests)
import RoundTrip (roundTripTests)
import SolPbt.Core.Interp (Sprogram, elaborate)
import SolPbt.Syntax (canonical, parseProgram, renderDiagnostic)
import SolPbt.Syntax.Pretty (renderProgram)
import Showcase (showcase)
import Unit (unitTests)
import System.Directory (doesFileExist)
import System.Environment (lookupEnv)
import System.FilePath ((</>), (<.>))
import Test.Tasty
import Test.Tasty.HUnit

-- | Os exemplos, com o nome do arquivo de @examples/@ que eles substituem.
examples :: [(String, [AnyContract])]
examples =
  [ ("MyTokenM1", [anyContract MyToken.myTokenM1])
  , ("MyTokenM1SelfTransfer", [anyContract MyToken.myTokenM1SelfTransfer])
  , ("MyTokenM1Unchecked", [anyContract MyToken.myTokenM1Unchecked])
  , ("AdoptionM1", [anyContract Adoption.adoptionM1])
  , ("ValueTypes", [anyContract ValueTypes.valueTypes])
  , ("Registry", [anyContract Registry.registry])
  , ("Ledger", [anyContract Ledger.ledger])
  , ("Payroll", [anyContract Payroll.payroll])
  , ("Catalog", [anyContract Catalog.catalog])
  , ("FeeVault", [anyContract FeeVault.feeVault])
  , ("Timelock", [anyContract Timelock.timelock])
  , ("Crowdfund", [anyContract Crowdfund.crowdfund])
  , ("Vault", Vault.vaultProgram)
  , ("Bank", Bank.bankProgram)
  , ("CoinFlip", [anyContract CoinFlip.coinFlip])
  , ("Profiles", Profiles.profilesProgram)
  , ("Pool", Pool.poolProgram)
  , ("Market", Market.marketProgram)
  , ("Ring", Ring.ringProgram)
  ]

goldenDir :: FilePath
goldenDir = "test/golden"

golden :: Bool -> (String, Either String Sprogram) -> TestTree
golden accept (n, ep) = testCase n $ do
  p <- either assertFailure pure ep
  case elaborate p of
    Nothing -> assertFailure "o programa não passa na elaboração"
    Just _ -> pure ()
  let out = renderProgram p
      file = goldenDir </> n <.> "sol"
  if accept
    then T.writeFile file out
    else do
      ok <- doesFileExist file
      if not ok
        then assertFailure (file <> " não existe (rode com SOLPBT_ACCEPT=1)")
        else do
          expected <- T.readFile file
          if expected == out
            then pure ()
            else assertFailure (file <> " difere da saída do pretty-printer:\n" <> firstDiff expected out)

firstDiff :: T.Text -> T.Text -> String
firstDiff a b = case [ (i, x, y) | (i, x, y) <- zip3 [1 :: Int ..] (ls a <> repeat (T.pack "<fim>")) (ls b), x /= y ] of
  (i, x, y) : _ -> "linha " <> show i <> ":\n  golden: " <> T.unpack x <> "\n  saída:  " <> T.unpack y
  [] -> "a saída é mais curta"
  where ls = T.lines

-- | O arquivo golden lido pelo parser é o programa (na forma canônica).
readBack :: (String, Either String Sprogram) -> TestTree
readBack (n, ep) = testCase n $ do
  p <- either assertFailure pure ep
  let file = goldenDir </> n <.> "sol"
  src <- T.readFile file
  case parseProgram file src of
    Left d -> assertFailure (T.unpack (renderDiagnostic file d))
    Right q -> assertBool (file <> ": a leitura difere do programa") (q == canonical p)

main :: IO ()
main = do
  accept <- maybe False (== "1") <$> lookupEnv "SOLPBT_ACCEPT"
  corpus <- corpusTests
  let programs = [(n, compileProgram cs) | (n, cs) <- examples] <> [("Showcase", Right showcase)]
  defaultMain $ testGroup "solpbt-syntax"
    [ testGroup "pretty-printer"
        [ testGroup "golden: exemplos da EDSL"
            [golden accept (n, compileProgram cs) | (n, cs) <- examples]
        , testGroup "golden: forma concreta" [golden accept ("Showcase", Right showcase)]
        , unitTests
        ]
    , testGroup "parser"
        [ testGroup "golden lidos de volta" (map readBack programs)
        , parseUnitTests
        , roundTripTests
        , corpus
        , loopTests accept
        ]
    ]
