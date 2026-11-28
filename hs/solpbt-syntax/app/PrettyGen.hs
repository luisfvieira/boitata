-- | @pretty-gen DIR N [SEMENTE]@: imprime N contratos aleatórios da EDSL
-- ("SolPbt.EDSL.Gen") em @DIR/genI.sol@. O @scripts/check-pretty.py@ os
-- compila com o solc (F6, ADR 0021). Só programas que passam na elaboração
-- extraída são impressos (a propriedade da F5 diz que são todos).
module Main (main) where

import Control.Monad (forM_, when)
import qualified Data.Text.IO as T
import SolPbt.Core.Interp (elaborate)
import SolPbt.EDSL.Gen (genProgram)
import SolPbt.Syntax.Pretty (renderProgram)
import System.Directory (createDirectoryIfMissing)
import System.Environment (getArgs)
import System.Exit (die)
import System.FilePath ((</>))
import Test.QuickCheck (generate, resize, vectorOf)
import Test.QuickCheck.Gen (Gen (..))
import Test.QuickCheck.Random (mkQCGen)

main :: IO ()
main = do
  args <- getArgs
  (dir, n, seed) <- case args of
    [d, k] -> pure (d, read k, Nothing)
    [d, k, s] -> pure (d, read k, Just (read s))
    _ -> die "uso: pretty-gen DIR N [SEMENTE]"
  createDirectoryIfMissing True dir
  let gen = vectorOf n (resize 30 genProgram)
  ps <- maybe (generate gen) (\s -> pure (unGen gen (mkQCGen s) 30)) seed
  forM_ (zip [0 :: Int ..] ps) $ \(i, ep) -> case ep of
    Left err -> die ("montagem: " <> err)
    Right p -> do
      when (null (elaborate p)) $ die ("o programa " <> show i <> " não passa na elaboração")
      T.writeFile (dir </> ("gen" <> show i <> ".sol")) (renderProgram p)
