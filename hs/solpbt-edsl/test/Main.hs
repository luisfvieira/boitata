module Main (main) where

import Gen (genTests)
import Residual (residualTests)
import Test.Tasty

main :: IO ()
main = defaultMain $ testGroup "solpbt-edsl (F5: EDSL tipada)"
  [ genTests
  , residualTests
  ]
