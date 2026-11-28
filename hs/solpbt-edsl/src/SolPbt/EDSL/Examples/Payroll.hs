{-# LANGUAGE OverloadedRecordDot #-}

-- | @examples/Payroll.sol@ na EDSL: parâmetros e retornos em memória em
-- funções públicas e no construtor, e o getter de uma struct com um campo
-- struct (ADR 0013).
module SolPbt.EDSL.Examples.Payroll (Payroll, Payment, Stats, payroll) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)

import SolPbt.EDSL

data Payroll

data Payment

instance SolStruct Payment where
  type Fields Payment = '[ "to" ::: Address, "amount" ::: UInt64 ]

data Stats

instance SolStruct Stats where
  type Fields Stats =
    '[ "batches" ::: UInt32, "paid" ::: UInt64, "last" ::: Struct Payment, "history" ::: DArray UInt64 ]

payroll :: ContractDef Payroll ()
payroll = contract $ do
  balanceOf <- stateVar @(Mapping Address UInt64) public "balanceOf"
  stats <- stateVar @(Struct Stats) public "stats"
  pay <- fn internal nonpayable "pay" (arg @(Mem (Struct Payment)) "p") () $ \p () -> do
    balanceOf ! p.to += p.amount
    stats.paid += p.amount
    stats.last .= p
    push stats.history p.amount
  _ <- fn public nonpayable "payBatch" (arg @(Mem (DArray (Struct Payment))) "ps") (arg "total") $
    \ps total -> do
      i <- local "i" (u256 0)
      while (i < len ps) $ do
        call_ pay (ps ! i)
        total += (ps ! i).amount
        i += 1
      stats.batches += 1
  _ <- fn public nonpayable "split" (arg @(Mem (DArray Address)) "tos", arg "amount")
         (arg @(Mem (DArray (Struct Payment))) "ps") $ \(tos, amount) ps -> do
    ps .= new @(Struct Payment) (len tos)
    share <- local "share" (amount / conv @UInt64 (len tos))
    i <- local "i" (u256 0)
    while (i < len tos) $ do
      ps ! i .= struct @Payment (tos ! i, share)
      call_ pay (ps ! i)
      i += 1
  _ <- fn public view "lastPayment" () (arg "r") $ \() _ -> ret (copy stats.last)
  _ <- fn public view "history" () (arg "r") $ \() _ -> ret (copy stats.history)
  _ <- fn public pureFn "pick" (arg @(Mem (DArray UInt64)) "xs", arg @(Mem (Array UInt8 2)) "idx")
         (arg @(Mem (Array UInt64 2)) "out") $ \(xs, idx) out -> do
    out ! 0 .= xs ! conv (idx ! 0)
    out ! 1 .= xs ! conv (idx ! 1)
  ctor (arg "first") $ \first -> call_ pay first
