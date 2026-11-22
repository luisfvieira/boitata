module Main (main) where

import SolPbt.Core.Hello (checkedAdd, uint256Max, uncheckedAdd)

-- | Fase 0: só demonstra que o código extraído do Rocq roda.
main :: IO ()
main = do
  putStrLn "solpbt 0.1.0.0 (F0: hello world extraído do Rocq)"
  putStrLn $ "checked   max + 1 = " <> maybe "revert" show (checkedAdd uint256Max 1)
  putStrLn $ "unchecked max + 1 = " <> show (uncheckedAdd uint256Max 1)
