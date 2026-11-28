-- erro: o modificador exige um contexto view
-- modificador view numa função pure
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
    m <- modifier view "m" () $ \() -> before (require (sender /= 0) "zero")
    _ <- fn public pureFn "f" () () $ \() () -> withMods [use m ()] (pure ())
    pure ()
