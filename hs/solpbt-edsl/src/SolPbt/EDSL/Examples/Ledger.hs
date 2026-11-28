{-# LANGUAGE OverloadedRecordDot #-}

-- | @examples/Ledger.sol@ na EDSL: memória (ADR 0012).
module SolPbt.EDSL.Examples.Ledger (Ledger, Entry, ledger) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)

import SolPbt.EDSL

data Ledger

data Entry

instance SolStruct Entry where
  type Fields Entry = '[ "who" ::: Address, "amount" ::: UInt64, "tags" ::: Array UInt8 2 ]

ledger :: ContractDef Ledger ()
ledger = contract $ do
  entries <- stateVar @(DArray (Struct Entry)) internal "entries"
  best <- stateVar @(Struct Entry) internal "best"
  make <- fn internal view "make" (arg "amount", arg "tag") (arg @(Mem (Struct Entry)) "e") $
    \(amount, tag) e -> do
      e.who .= sender
      e.amount .= amount
      e.tags ! 0 .= tag
  _ <- fn public nonpayable "record" (arg "amount", arg "tag") () $ \(amount, tag) () -> do
    e <- local "e" (call make (amount, tag))
    push entries e
    ifThen (e.amount > best.amount) $ best .= e
  _ <- fn public view "total" () (arg "sum") $ \() s -> do
    entriesM <- local "all" (copy entries)
    i <- local "i" (u256 0)
    while (i < len entriesM) $ do
      s += conv @UInt256 (entriesM ! i).amount
      i += 1
  bump <- fn internal pureFn "bump" (arg @(Mem (Struct Entry)) "e", arg "by") () $ \(e, by) () ->
    e.amount += by
  _ <- fn public view "boosted" (arg "i", arg "by") (arg "r") $ \(i, by) _ -> do
    e <- local "e" (copy (entries ! i))
    call_ bump (e, by)
    ret e.amount
  _ <- fn public view "amountOf" (arg "i") (arg "r") $ \i _ -> ret (entries ! i).amount
  _ <- fn public view "tagSum" (arg "n") (arg "s") $ \n s -> do
    tags <- local "tags" (new @UInt8 n)
    i <- local "i" (u256 0)
    while (i < n && i < len entries) $ do
      tags ! i .= (entries ! i).tags ! 0
      i += 1
    i .= 0
    while (i < len tags) $ do
      s += conv @UInt256 (tags ! i)
      i += 1
  _ <- fn public pureFn "aliasing" (arg "a") (arg "r") $ \a _ -> do
    t <- local0 @(Mem (Array UInt8 2)) "t"
    t ! 0 .= 7
    x <- local "x" (struct @Entry (0, a, t))
    y <- local "y" x
    y.amount += 1
    t ! 1 .= 9
    delete y.tags
    ret (x.amount + conv @UInt64 (x.tags ! 0) + conv @UInt64 (t ! 1))
  _ <- fn public view "bestAmount" () (arg "r") $ \() _ -> ret best.amount
  _ <- fn public view "bestWho" () (arg "r") $ \() _ -> ret best.who
  _ <- fn public nonpayable "resetBest" () () $ \() () -> delete best
  _ <- fn public view "count" () (arg "r") $ \() _ -> ret (len entries)
  pure ()
