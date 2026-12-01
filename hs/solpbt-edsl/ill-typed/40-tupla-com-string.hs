-- erro: R-TUPLE-REF
-- atribuição a partir de uma tupla com componentes string (R-TUPLE-REF, ADR 0032)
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
    a <- stateVar @Str public "a"
    b <- stateVar @Str public "b"
    _ <- fn public nonpayable "f" () () $ \() () -> assignTup (a, b) (tupleOf (b, a))
    pure ()
