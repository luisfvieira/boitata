-- | Lê arquivos MiniSol com o parser da F7 (ADR 0022) e os confere com a
-- elaboração e o type checker extraídos: @parse-check ARQUIVO...@ imprime
-- @ok@ ou o diagnóstico de cada um; o código de saída é 1 se algum falha.
module Main (main) where

import Control.Monad (forM)
import qualified Data.Text.IO as T
import SolPbt.Syntax (loadProgram, renderDiagnostic)
import System.Environment (getArgs)
import System.Exit (exitFailure)

main :: IO ()
main = do
  files <- getArgs
  oks <- forM files $ \f -> do
    src <- T.readFile f
    case loadProgram f src of
      Right _ -> putStrLn (f <> ": ok") >> pure True
      Left d -> T.putStrLn (renderDiagnostic f d) >> pure False
  if and oks then pure () else exitFailure
