-- erro: nenhum
-- controle de F13c: structs, enums, eventos e erros de nível de arquivo entre contratos e numa interface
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

data P
data Kind = Small | Big
  deriving (Show, Enum, Bounded)

instance SolEnum Kind where
  type EnumScope Kind = 'FileScope

instance SolStruct P where
  type Fields P = '[ "k" ::: EnumOf Kind, "n" ::: UInt256 ]
  type StructScope P = 'FileScope

moved :: Event ctr '[Indexed Address, Struct P]
moved = fileEvent "Moved"

bad :: ErrorH ctr '[EnumOf Kind]
bad = fileError "Bad"

prog :: [AnyContract]
prog =
  let i = interface @I (ifaceFn view "get" () (arg @(Mem (Struct P)) "p"))
      a = contract @A $ do
        _ <- fn external view "get" () (arg @(Mem (Struct P)) "p") $ \() p ->
          p .= struct @P (lit (EnumOf Big), u256 7)
        pure ()
      b = contract @B $ do
        t <- stateVar @(Contract I) public "t"
        _ <- fn external nonpayable "f" () (arg @UInt256 "r") $ \() r -> do
          q <- extAs "q" t (handles i) ()
          ifThen (q.k == lit (EnumOf Small)) $ revertWith bad (lit (EnumOf Small))
          emit moved (sender, q)
          r .= q.n
        pure ()
  in [anyContract i, anyContract a, anyContract b]
