module Main (main) where

import SolPbt.Core.Examples (myTokenM1)
import SolPbt.Core.Interp

-- | F3: demonstra o interpretador e o type checker extraídos do Rocq sobre o
-- MyTokenM1. A CLI de verdade é a F10.
main :: IO ()
main = do
  putStrLn "solpbt 0.1.0.0 (F3: interpretador extraído do Rocq, fragmento M1)"
  let prog = [myTokenM1]
      blk = MkBlock 1700000000 1 0
      alice = 0xA11CE
      bob = 0xB0B
      token = 0x70CE
      step sg t = case interpTx 100000 prog sg t of
        Ok (r, sg') -> (r, sg')
        other -> error (show (fmap fst other))
  putStrLn $ "typecheck MyTokenM1: " <> show (typecheck prog)
  let (r0, s0) = step emptyState (TxDeploy alice token "MyTokenM1" [VInt 100] blk)
      (r1, s1) = step s0 (TxCall alice token "transfer" [VInt bob, VInt 30] blk)
      (r2, _) = step s1 (TxCall alice token "transfer" [VInt bob, VInt 80] blk)
  putStrLn $ "deploy(100)          -> " <> show r0
  putStrLn $ "transfer(bob, 30)    -> " <> show r1
  putStrLn $ "transfer(bob, 80)    -> " <> show r2
  putStrLn $ "balanceOf(alice)     =  " <> show (getter prog s1 token "balanceOf" [VInt alice])
  putStrLn $ "balanceOf(bob)       =  " <> show (getter prog s1 token "balanceOf" [VInt bob])
