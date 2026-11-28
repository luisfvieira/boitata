-- erro: parâmetro em memória
-- chamada com parâmetro em memória numa expressão
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE OverloadedRecordDot #-}
{-# LANGUAGE RecursiveDo #-}
{-# LANGUAGE TypeFamilies #-}
{-# OPTIONS_GHC -Wno-unused-imports -Wno-unused-top-binds #-}
module IllTyped (prog) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)

import Control.Monad (void)
import SolPbt.EDSL

data T
data A
data B
data I
data S
data M
data OnlyMap

instance SolStruct S where
  type Fields S = '[ "x" ::: UInt256 ]

instance SolStruct M where
  type Fields M = '[ "n" ::: UInt256, "m" ::: Mapping Address UInt256 ]

instance SolStruct OnlyMap where
  type Fields OnlyMap = '[ "m" ::: Mapping Address UInt256 ]

one :: ContractDef T a -> [AnyContract]
one c = [anyContract c]

prog :: [AnyContract]
prog =
  one $ contract $ do
    h <- fn internal pureFn "h" (arg @(Mem (DArray UInt256)) "xs") (arg @UInt256 "r") $ \xs _ -> ret (len xs)
    _ <- fn public pureFn "f" (arg @(Mem (DArray UInt256)) "xs") (arg "r") $ \xs _ -> ret (call h xs)
    pure ()
