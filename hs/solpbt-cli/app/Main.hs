module Main (main) where

import SolPbt.Core.Examples (myTokenM1)
import SolPbt.Core.World

-- | Demonstração da API de execução (F4) sobre o MyTokenM1. A CLI de verdade
-- é a F10.
main :: IO ()
main = do
  putStrLn "solpbt 0.1.0.0 (F4: API de execução sobre o interpretador extraído do Rocq)"
  w0 <- either (fail . renderTypeError) pure (newWorld [myTokenM1])
  let alice = 0xA11CE
      bob = 0xB0B
      (o0, token, w1) = deploy alice "MyTokenM1" [uint 100] w0
      (results, w2) = runSequence
        [ CallTx alice token "transfer" [address bob, uint 30]
        , CallTx alice token "transfer" [address bob, uint 80]
        , CallTx bob token "mint" [address bob, uint 1]
        ] w1
  putStrLn $ "deploy MyTokenM1(100) em " <> renderAddress token <> " -> " <> renderOutcome o0
  mapM_ (\(t, o) -> putStrLn $ "  " <> showTx t <> " -> " <> renderOutcome o) results
  let bal a = maybe "?" renderValue (getter token "balanceOf" [address a] w2)
  putStrLn $ "balanceOf(alice) = " <> bal alice <> ", balanceOf(bob) = " <> bal bob
  where
    showTx (CallTx f _ fn args) =
      fn <> "(" <> unwords (map renderValue args) <> ") por " <> renderAddress f
    showTx (DeployTx _ _ c _) = "deploy " <> c
