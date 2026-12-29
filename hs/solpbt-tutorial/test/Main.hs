-- | Testes do tutorial (F12, ADR 0030): o exemplo Haskell funciona como o texto
-- diz, a saída da CLI no exemplo Solidity é a do golden, e os trechos de
-- código dos textos são cópias dos arquivos.
module Main (main) where

import Control.Monad (forM_, unless)
import Data.Char (isSpace)
import Data.IORef
import Data.List (isInfixOf, isPrefixOf)
import qualified Data.Text as T
import SolPbt.CLI (Out (..), runCli)
import SolPbt.EDSL (anyContract, elaborateProgram)
import SolPbt.PBT hiding (replay)
import System.Directory (withCurrentDirectory)
import System.Environment (lookupEnv)
import System.Exit (ExitCode (..))
import System.FilePath ((</>))
import Test.QuickCheck (Args (..), Result, isSuccess, quickCheckWithResult, stdArgs)
import Test.QuickCheck.Random (mkQCGen)
import Test.Tasty
import Test.Tasty.HUnit
import Tutorial.Savings

main :: IO ()
main = defaultMain $ testGroup "solpbt-tutorial"
  [ haskellTests
  , cliTests
  , snippetTests
  ]

root :: FilePath
root = "../.."

tutorial :: FilePath
tutorial = root </> "docs/tutorial"

-- * O exemplo Haskell

config :: Config
config = defaultConfig {cfgRuns = 2000}

campaignReport :: Variant -> IO Report
campaignReport v = either (assertFailure . ("campanha: " <>)) (pure . checkWithSeed 1 config) (savingsCampaign v)

feeProperty :: Variant -> IO Result
feeProperty v = case savingsSetup v of
  Left e -> assertFailure e
  Right ((s, _), setup) ->
    quickCheckWithResult stdArgs {chatty = False, replay = Just (mkQCGen 1, 0), maxSuccess = 500}
      (prop_feeMonotonic s (setupWorld setup))

haskellTests :: TestTree
haskellTests = testGroup "exemplo Haskell (02-haskell.md)"
  [ testCase "as três variantes passam na elaboração e no type checker" $
      forM_ [minBound .. maxBound] $ \v ->
        either (assertFailure . ((show v <> ": ") <>)) (const (pure ())) (elaborateProgram [anyContract (savings v)])
  , testCase "o Solidity impresso tem unchecked só na variante UncheckedFee" $
      forM_ [minBound .. maxBound] $ \v -> case savingsSolidity v of
        Left e -> assertFailure e
        Right src -> (T.pack "unchecked" `T.isInfixOf` src) @?= (v == UncheckedFee)
  , testCase "a campanha da versão correta passa" $ do
      r <- campaignReport Correct
      assertBool (renderReport r) (isPassed r)
  , testCase "o atacante gerado quebra o invariante Haskell na variante Reentrant" $ do
      r <- campaignReport Reentrant
      case r of
        Failed {reportCounterexample = cx} ->
          cxFailure cx @?= InvariantBroken "o cofre cobre todos os saldos"
        _ -> assertFailure (renderReport r)
  , testCase "a campanha não acha a taxa em unchecked" $ do
      r <- campaignReport UncheckedFee
      assertBool (renderReport r) (isPassed r)
  , testCase "o contraexemplo da reentrância vira um teste Foundry com a forma Solidity do invariante" $ do
      src <- either assertFailure pure (savingsExport Reentrant)
      assertBool src ("<= address(savings).balance" `isInfixOf` src)
      either (const (pure ())) (const (assertFailure "a versão correta não tem contraexemplo")) (savingsExport Correct)
  , testCase "a propriedade QuickCheck da taxa passa na versão correta" $ do
      r <- feeProperty Correct
      assertBool (show r) (isSuccess r)
  , testCase "a propriedade QuickCheck da taxa falha na variante UncheckedFee" $ do
      r <- feeProperty UncheckedFee
      assertBool (show r) (not (isSuccess r))
  ]

-- * A CLI no exemplo Solidity

cliIn :: FilePath -> [String] -> IO (ExitCode, [String])
cliIn dir args = withCurrentDirectory dir $ do
  ref <- newIORef []
  let add l = modifyIORef' ref (l :)
  code <- runCli (Out add (add . ("[stderr] " <>))) args
  ls <- reverse <$> readIORef ref
  pure (code, ls)

cliTests :: TestTree
cliTests = testGroup "exemplo Solidity (01-solidity.md)"
  [ testCase "boitata test em docs/tutorial/solidity --seed 1 (expected.txt)" $ do
      (code, ls) <- cliIn (tutorial </> "solidity") ["test", "--seed", "1"]
      let out = unlines ls
          path = tutorial </> "solidity/expected.txt"
      accept <- maybe False (not . null) <$> lookupEnv "SOLPBT_ACCEPT"
      if accept then writeFile path out else do
        expected <- readFile path
        length expected `seq` unless (expected == out) $
          assertFailure ("a saída mudou (SOLPBT_ACCEPT=1 reescreve o golden):\n" <> out)
      code @?= ExitFailure 1
      let has l = assertBool ("falta a linha: " <> l) (any (l `isInfixOf`) ls)
      mapM_ has
        [ "OK      SavingsTest[ISavings=Savings]"
        , "FALHOU  SavingsTest[ISavings=SavingsReentrant]"
        , "invariante quebrado: SavingsTest.invariant_solvent()"
        , "FALHOU  SavingsTest[ISavings=SavingsUncheckedFee]"
        , "propriedade falsa: SavingsTest.property_feeMonotonic"
        , "resumo: 1 passaram, 2 falharam, 0 com erro (1 arquivo)" ]
  ]

-- * Trechos de código dos textos

-- | Os blocos cercados por crases de uma linguagem, com o conteúdo.
fencedBlocks :: String -> String -> [String]
fencedBlocks lang = go . lines
  where
    go [] = []
    go (l : ls)
      | trim l == "```" <> lang =
          let (body, rest) = break ((== "```") . trim) ls
          in unlines body : go (drop 1 rest)
      | otherwise = go ls

trim :: String -> String
trim = dropWhile isSpace . reverse . dropWhile isSpace . reverse

-- | Uma linha que só tem reticências (com ou sem marca de comentário) separa
-- partes de um trecho; as partes precisam aparecer no arquivo, nessa ordem.
isElision :: String -> Bool
isElision l = trim l `elem` ["...", "// ...", "-- ..."]

chunks :: String -> [String]
chunks = filter (not . all isSpace) . map unlines . splitOn . lines
  where
    splitOn ls = case break isElision ls of
      (a, []) -> [a]
      (a, _ : rest) -> a : splitOn rest

inOrder :: [String] -> String -> Bool
inOrder [] _ = True
inOrder (c : cs) src = case breakOn c src of
  Just rest -> inOrder cs rest
  Nothing -> False
  where
    breakOn needle hay
      | needle `isPrefixOf` hay = Just (drop (length needle) hay)
      | null hay = Nothing
      | otherwise = breakOn needle (drop 1 hay)

-- | Cada bloco da linguagem no texto é uma cópia (com reticências) do arquivo.
snippetsOf :: FilePath -> String -> String -> IO Int
snippetsOf doc lang src = do
  text <- readFile doc
  let blocks = fencedBlocks lang text
  forM_ blocks $ \b ->
    unless (inOrder (chunks b) src) $
      assertFailure (doc <> ": o trecho " <> lang <> " não é uma cópia do arquivo:\n" <> b)
  pure (length blocks)

snippetTests :: TestTree
snippetTests = testGroup "trechos dos textos"
  [ testCase "01-solidity.md: Solidity, TOML e saída da CLI" $ do
      let dir = tutorial </> "solidity"
      sol <- readFile (dir </> "Savings.sol")
      toml <- readFile (dir </> "boitata.toml")
      out <- readFile (dir </> "expected.txt")
      n1 <- snippetsOf doc "solidity" sol
      n2 <- snippetsOf doc "toml" toml
      n3 <- snippetsOf doc "text" out
      assertBool "o texto tem trechos de cada tipo" (n1 > 0 && n2 > 0 && n3 > 0)
  , testCase "02-haskell.md: Haskell, o Solidity impresso e os relatórios" $ do
      hs <- readFile "src/Tutorial/Savings.hs"
      printed <- either assertFailure (pure . T.unpack) (savingsSolidity Correct)
      reports <- mapM (fmap renderReport . campaignReport) [Reentrant, Correct]
      n1 <- snippetsOf doc2 "haskell" hs
      n2 <- snippetsOf doc2 "solidity" printed
      n3 <- snippetsOf doc2 "text" (unlines reports)
      assertBool "o texto tem trechos de cada tipo" (n1 > 0 && n2 > 0 && n3 > 0)
  , testCase "as reticências separam as partes" $ do
      chunks "a\n...\nb\n" @?= ["a\n", "b\n"]
      inOrder ["a\n", "b\n"] "x\na\ny\nb\n" @?= True
      inOrder ["b\n", "a\n"] "x\na\ny\nb\n" @?= False
  ]
  where
    doc = tutorial </> "01-solidity.md"
    doc2 = tutorial </> "02-haskell.md"
