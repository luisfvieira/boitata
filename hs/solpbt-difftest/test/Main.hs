-- | O lado Haskell do teste diferencial: os casos se montam e se exportam.
-- A execução no EVM é do @scripts/check-difftest.py@ (ADR 0024).
module Main (main) where

import Control.Monad (forM_)
import SolPbt.DiffTest
import Test.QuickCheck.Gen (Gen (..))
import Test.QuickCheck.Random (mkQCGen)
import Test.Tasty
import Test.Tasty.HUnit

main :: IO ()
main = defaultMain $ testGroup "solpbt-difftest"
  [ testCase "200 programas gerados viram testes Foundry" $
      forM_ [0 .. 199 :: Int] $ \i ->
        case unGen (generatedCase ("Gen" <> show i) 20) (mkQCGen i) 30 of
          Left err -> assertFailure ("Gen" <> show i <> ": " <> err)
          Right c -> assertBool "teste vazio" (length (caseTest c) > 0)
  ]
