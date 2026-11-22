module Main (main) where

import SolPbt.Core.Hello
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.QuickCheck

main :: IO ()
main = defaultMain $ testGroup "solpbt-core (F0: hello world extraído)"
  [ testGroup "unidade"
      [ testCase "uint256Max = 2^256 - 1" $ uint256Max @?= 2 ^ (256 :: Int) - 1
      , testCase "max + 1 reverte (checked)" $ checkedAdd uint256Max 1 @?= Nothing
      , testCase "max + 1 = 0 (unchecked)" $ uncheckedAdd uint256Max 1 @?= 0
      , testCase "1 + 2 = 3" $ checkedAdd 1 2 @?= Just 3
      ]
  , testGroup "propriedades (contra referência em Integer)"
      [ testProperty "checkedAdd" $ forAll genUint256 $ \a -> forAll genUint256 $ \b ->
          checkedAdd a b === (if a + b <= 2 ^ (256 :: Int) - 1 then Just (a + b) else Nothing)
      , testProperty "uncheckedAdd" $ forAll genUint256 $ \a -> forAll genUint256 $ \b ->
          uncheckedAdd a b === (a + b) `mod` 2 ^ (256 :: Int)
      , testProperty "inUint256" $ \(x :: Integer) ->
          inUint256 x === (0 <= x && x < 2 ^ (256 :: Int))
      ]
  ]

-- | Valores uint256 com viés para as bordas, onde mora o overflow.
genUint256 :: Gen Integer
genUint256 = frequency
  [ (3, choose (0, top))
  , (2, elements [0, 1, 2, top - 1, top, 2 ^ (255 :: Int), 2 ^ (128 :: Int)])
  , (2, (\k -> 2 ^ k - 1) <$> choose (0 :: Int, 256))
  , (1, (top -) <$> choose (0, 1000))
  ]
  where
    top = 2 ^ (256 :: Int) - 1
