module Main (main) where

import Control.Monad (forM_)
import SolPbt.Core.Examples (myTokenM1, myTokenM1SelfTransfer, myTokenM1Unchecked)
import SolPbt.Core.World
import SolPbt.PBT

-- | Demonstração da API de execução (F4) e do motor PBT mínimo (F8) sobre o
-- MyTokenM1 e as variantes com bugs plantados. A CLI de verdade é a F10.
main :: IO ()
main = do
  putStrLn "solpbt 0.1.0.0 (marco M1: interpretador extraído do Rocq + motor PBT mínimo)"
  w0 <- either (fail . renderTypeError) pure (newWorld [myTokenM1])
  let (o0, token, w1) = deploy alice "MyTokenM1" [uint 100] w0
      (results, w2) = runSequence
        [ CallTx alice token "transfer" [address bob, uint 30]
        , CallTx alice token "transfer" [address bob, uint 80]
        , CallTx bob token "mint" [address bob, uint 1]
        ] w1
  putStrLn $ "deploy MyTokenM1(100) em " <> renderAddress token <> " -> " <> renderOutcome o0
  mapM_ (\(t, o) -> putStrLn $ "  " <> showTx t <> " -> " <> renderOutcome o) results
  let bal a = maybe "?" renderValue (getter token "balanceOf" [address a] w2)
  putStrLn $ "balanceOf(alice) = " <> bal alice <> ", balanceOf(bob) = " <> bal bob
  forM_ [ (myTokenM1, "MyTokenM1")
        , (myTokenM1SelfTransfer, "MyTokenM1SelfTransfer")
        , (myTokenM1Unchecked, "MyTokenM1Unchecked") ] $ \(c, name) -> do
    putStrLn ""
    putStrLn ("PBT: " <> name <> ", invariante soma de balanceOf = totalSupply")
    camp <- either fail pure (tokenCampaign c name)
    r <- check defaultConfig {cfgSeed = Just 1} camp
    putStrLn (renderReport r)
  where
    alice = 0xA11CE
    bob = 0xB0B
    showTx (CallTx f _ fn args) =
      fn <> "(" <> unwords (map renderValue args) <> ") por " <> renderAddress f
    showTx (CallValueTx f _ fn args v) =
      fn <> "{value: " <> show v <> "}(" <> unwords (map renderValue args) <> ") por " <> renderAddress f
    showTx (DeployTx _ _ c _) = "deploy " <> c
    showTx (SendTx f _ v) = "send{value: " <> show v <> "} por " <> renderAddress f
    tokenCampaign :: Contract -> String -> Either String Campaign
    tokenCampaign c name = do
      w0 <- either (Left . renderTypeError) Right (newWorld [c])
      case deploy alice name [uint 100] w0 of
        (Success [], tok, w) ->
          let inv = invariant "soma de balanceOf = totalSupply" $ \v ->
                case (sumOfMapping tok "balanceOf" v, getter tok "totalSupply" [] v) of
                  (Just s, Just (DVal (VInt t))) -> s == t
                  _ -> False
          in Right (campaign w [tok] [alice, bob, 0xCA201] [inv])
               { campaignLabels = [(alice, "alice"), (bob, "bob"), (0xCA201, "carol"), (tok, "token")] }
        (o, _, _) -> Left ("implantação falhou: " <> renderOutcome o)
