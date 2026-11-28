-- | @difftest-gen DIR N [SEMENTE] [--examples DIR_EXEMPLOS K] [--steps P]@:
-- escreve em @DIR@ os testes Foundry de N programas aleatórios da EDSL
-- (@GenI.t.sol@) e, com @--examples@, de cada arquivo @.sol@ do diretório
-- dado, com K sequências cada (@ExI_Nome.t.sol@); cada sequência tem até P
-- passos (padrão 20). Cada teste refaz no EVM uma
-- sequência executada no interpretador e passa se o EVM concorda com ele em
-- todos os passos (F9, ADR 0024). Também escreve @DIR/manifest.tsv@ (arquivo,
-- origem, passos). @scripts/check-difftest.py@ roda os testes.
module Main (main) where

import Control.Monad (forM)
import Data.Char (isAlphaNum)
import Data.List (isSuffixOf, sort)
import qualified Data.Text.IO as T
import SolPbt.DiffTest
import SolPbt.Syntax (parseProgram, renderDiagnostic)
import qualified Data.Text as Tx
import System.Directory (createDirectoryIfMissing, listDirectory)
import System.Environment (getArgs)
import System.Exit (die)
import System.FilePath (takeBaseName, (</>))
import System.IO (hPutStrLn, stderr)
import Test.QuickCheck.Gen (Gen (..))
import Test.QuickCheck.Random (mkQCGen)

data Opts = Opts
  { optDir :: FilePath
  , optCount :: Int
  , optSeed :: Int
  , optExamples :: Maybe (FilePath, Int)
  , optSteps :: Int
  }

parseOpts :: [String] -> Maybe Opts
parseOpts args = case args of
  d : k : rest -> go (Opts d (read k) 0 Nothing 20) rest
  _ -> Nothing
  where
    go o [] = Just o
    go o ("--examples" : e : k : rest) = go o {optExamples = Just (e, read k)} rest
    go o ("--steps" : k : rest) = go o {optSteps = read k} rest
    go o (s : rest) | all (`elem` "0123456789") s = go o {optSeed = read s} rest
    go _ _ = Nothing

-- | O caso @i@, com uma semente própria derivada da semente geral.
runCase :: Int -> Int -> Gen a -> a
runCase seed i g = unGen g (mkQCGen (seed * 1000003 + i)) 30

main :: IO ()
main = do
  args <- getArgs
  o <- maybe (die "uso: difftest-gen DIR N [SEMENTE] [--examples DIR K] [--steps P]") pure (parseOpts args)
  createDirectoryIfMissing True (optDir o)
  gens <- forM [0 .. optCount o - 1] $ \i -> do
    let name = "Gen" <> show i
    case runCase (optSeed o) i (generatedCase name (optSteps o)) of
      Left err -> die (name <> ": " <> err)
      Right c -> write o c
  exs <- case optExamples o of
    Nothing -> pure []
    Just (dir, perFile) -> do
      files <- sort . filter (".sol" `isSuffixOf`) <$> listDirectory dir
      fmap concat $ forM (zip [0 :: Int ..] files) $ \(fi, f) -> do
        src <- T.readFile (dir </> f)
        case parseProgram f src of
          Left d -> do
            hPutStrLn stderr ("ignorado (o parser não o lê): " <> Tx.unpack (renderDiagnostic f d))
            pure []
          Right sp -> forM [0 .. perFile - 1] $ \i -> do
            let name = "Ex" <> show i <> "_" <> filter isAlphaNum (takeBaseName f)
                k = 1000000 + fi * 100000 + i
            case runCase (optSeed o) k (exampleCase name f sp (optSteps o)) of
              Left err -> die (name <> ": " <> err)
              Right c -> write o c
  writeFile (optDir o </> "manifest.tsv") (unlines [n <> "\t" <> org <> "\t" <> show k | (n, org, k) <- gens <> exs])
  where
    write o c = do
      writeFile (optDir o </> (caseName c <> ".t.sol")) (caseTest c)
      pure (caseName c <> ".t.sol", caseOrigin c, caseSteps c)
