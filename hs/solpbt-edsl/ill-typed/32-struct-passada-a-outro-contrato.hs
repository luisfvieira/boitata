-- erro: só passa structs e enums de nível de arquivo
-- struct de contrato passada a outro contrato (F13c: só as de nível de arquivo passam)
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
    let a = contract @A $ fn public view "g" (arg @(Mem (Struct S)) "s") (arg @UInt256 "r") $ \s _ -> ret s.x
        b = contract @B $ do
          _ <- fn public view "f" (arg @(Contract A) "t") (arg "r") $ \t _ ->
            ret (ext t (handles a) (struct @S (u256 1)))
          pure ()
    in [anyContract a, anyContract b]
