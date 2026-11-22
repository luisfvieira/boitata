-- | Wrapper sobre o "hello world" extraído de @coq/Hello.v@ (Fase 0).
-- Substituído pela API de valores da F4.
module SolPbt.Core.Hello
  ( uint256Modulus
  , uint256Max
  , inUint256
  , checkedAdd
  , uncheckedAdd
  ) where

import qualified Extracted as E

uint256Modulus :: Integer
uint256Modulus = E.uint256_modulus

uint256Max :: Integer
uint256Max = E.uint256_max

inUint256 :: Integer -> Bool
inUint256 = E.in_uint256

-- | Soma checked; 'Nothing' modela o revert por overflow.
checkedAdd :: Integer -> Integer -> Maybe Integer
checkedAdd = E.checked_add

-- | Soma dentro de @unchecked { ... }@ (módulo 2^256).
uncheckedAdd :: Integer -> Integer -> Integer
uncheckedAdd = E.unchecked_add
