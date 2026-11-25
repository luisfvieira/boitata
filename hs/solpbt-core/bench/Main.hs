-- | Benchmark do checkpoint de desempenho do M1 (ADR 0003).
--
-- Carga: sequência fixa (semente fixa) de 10 000 transações sobre o
-- MyTokenM1, com 5 atores e mistura de transfer, approve e transferFrom,
-- das quais cerca de 10% revertem. Mede só a execução no interpretador
-- extraído, incluindo a checagem do invariante "soma dos saldos =
-- totalSupply" depois de cada transação.
--
-- Rodar: @cabal bench solpbt-core-bench@. Além do relatório do tasty-bench
-- (média), o programa imprime a mediana de 5 medições em tx/s e o veredito
-- em relação ao limite de 1 000 tx/s. Termina com falha (e quebra o CI) se o
-- invariante for violado ou se a mediana ficar abaixo do piso de 5 000 tx/s,
-- o início da faixa de otimização do ADR 0003.
module Main (main) where

import Control.DeepSeq (NFData (..), force)
import Control.Exception (evaluate)
import Data.List (sort)
import SolPbt.Core.Examples (myTokenM1)
import SolPbt.Core.World
import System.CPUTime (getCPUTime)
import System.Exit (exitFailure)
import Test.QuickCheck (Gen, choose, elements, frequency, vectorOf)
import Test.QuickCheck.Gen (unGen)
import Test.QuickCheck.Random (mkQCGen)
import Test.Tasty.Bench (bench, bgroup, defaultMain, nf)

deployer :: Address
deployer = 0xA0

actors :: [Address]
actors = deployer : [0xA1, 0xA2, 0xA3, 0xA4]

txCount :: Int
txCount = 10000

-- | Piso vigiado no CI (ADR 0003): abaixo dele, o desempenho entrou na faixa
-- de otimização e a regressão precisa ser examinada.
floorTxPerSecond :: Double
floorTxPerSecond = 5000

-- | Mundo inicial: o token implantado pelo primeiro ator e um milhão de
-- tokens para cada ator. Fora da medição.
setup :: (Address, World)
setup =
  let w0 = either (error . renderTypeError) id (newWorld [myTokenM1])
      (_, tok, w1) = deploy deployer "MyTokenM1" [uint 5000000] w0
      dist = [CallTx deployer tok "transfer" [address a, uint 1000000] | a <- drop 1 actors]
  in (tok, snd (runSequence dist w1))

genTx :: Address -> Gen TxSpec
genTx tok = do
  from <- elements actors
  to <- elements actors
  owner <- elements actors
  amount <- frequency [(6, choose (1, 1000)), (1, pure 1000000000000)]
  op <- frequency [(4, pure "transfer"), (3, pure "approve"), (3, pure "transferFrom")]
  case op of
    "approve" -> do
      allowance <- choose (1000, 1000000)
      pure (CallTx from tok "approve" [address to, uint allowance])
    "transferFrom" -> pure (CallTx from tok "transferFrom" [address owner, address to, uint amount])
    _ -> pure (CallTx from tok "transfer" [address to, uint amount])

workload :: Address -> [TxSpec]
workload tok = unGen (vectorOf txCount (genTx tok)) (mkQCGen 2026) 30

data Summary = Summary !Int !Int !Bool  -- sucessos, reverts, invariante sempre válido

instance NFData Summary where
  rnf (Summary a b c) = a `seq` b `seq` c `seq` ()

-- | Executa a sequência checando o invariante depois de cada transação.
run :: Address -> World -> [TxSpec] -> Summary
run tok w0 = go w0 (Summary 0 0 True)
  where
    go _ s [] = s
    go w (Summary ok rv inv) (t : ts) =
      let (o, w') = runTx t w
          inv' = inv && invariant w'
          s' = if isSuccess o then Summary (ok + 1) rv inv' else Summary ok (rv + 1) inv'
      in s' `seq` go w' s' ts
    invariant w =
      sum (map (\a -> asInt (readVar tok "balanceOf" [address a] w)) actors)
        == asInt (readVar tok "totalSupply" [] w)
    asInt (Just (DVal (VInt n))) = n
    asInt _ = error "valor ilegível no storage"

main :: IO ()
main = do
  let (tok, w0) = setup
      txs = workload tok
  -- materializa a carga antes de medir
  _ <- evaluate (length (show txs))
  let Summary ok rv inv = run tok w0 txs
  putStrLn $ "carga: " <> show txCount <> " transações, " <> show rv <> " reverts ("
    <> show (100 * rv `div` txCount) <> "%), " <> show ok <> " sucessos, invariante "
    <> (if inv then "válido" else "VIOLADO")
  times <- mapM (const (timeRun tok w0 txs)) [1 .. 5 :: Int]
  let median = sort times !! 2
      rate = fromIntegral txCount / median :: Double
  putStrLn $ "mediana de 5 execuções: " <> show median <> " s = " <> show (round rate :: Integer)
    <> " tx/s (limite do ADR 0003: 1000 tx/s; "
    <> (if rate >= 5000 then "acima de 5000" else if rate >= 1000 then "entre 1000 e 5000"
        else "ABAIXO do limite") <> ")"
  if not inv || rate < floorTxPerSecond
    then do
      putStrLn $ "FALHA: " <> (if inv then "" else "invariante violado; ")
        <> "piso do CI: " <> show (round floorTxPerSecond :: Integer) <> " tx/s"
      exitFailure
    else putStrLn $ "piso do CI (" <> show (round floorTxPerSecond :: Integer) <> " tx/s): ok"
  defaultMain [bgroup "MyTokenM1" [bench "10000 tx + invariante" (nf (run tok w0) txs)]]

-- | Tempo de CPU, em segundos, de uma execução completa da carga.
{-# NOINLINE timeRun #-}
timeRun :: Address -> World -> [TxSpec] -> IO Double
timeRun tok w0 txs = do
  t0 <- getCPUTime
  _ <- evaluate (force (run tok w0 txs))
  t1 <- getCPUTime
  pure (fromIntegral (t1 - t0) / 1e12)
