-- erro: Couldn't match
-- função de outro contrato chamada internamente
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
    let a = contract @A $ fn public nonpayable "g" () () $ \() () -> pure ()
        b = contract @B $ do
          _ <- fn public nonpayable "f" () () $ \() () -> call_ (handles a) ()
          pure ()
    in [anyContract a, anyContract b]
