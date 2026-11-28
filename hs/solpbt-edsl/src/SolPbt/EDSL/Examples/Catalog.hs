{-# LANGUAGE OverloadedRecordDot #-}

-- | @examples/Catalog.sol@ na EDSL: eventos com structs e arrays (um array
-- indexed), um evento no construtor, erros customizados com struct e
-- @require@ com erro customizado.
module SolPbt.EDSL.Examples.Catalog (Catalog, Entry, catalog) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)

import SolPbt.EDSL

data Catalog

data Entry

instance SolStruct Entry where
  type Fields Entry = '[ "owner" ::: Address, "value" ::: UInt64 ]

catalog :: ContractDef Catalog ()
catalog = contract $ mdo
  created <- event @'[Indexed Address, UInt64] "Created"
  registered <- event @'[Indexed Address, Indexed UInt32, Struct Entry] "Registered"
  batch <- event @'[Indexed (DArray UInt32), UInt64] "Batch"
  tooLarge <- customError @'[Struct Entry, UInt64] "TooLarge"
  unknown <- customError @'[UInt32] "Unknown"
  notOwner <- customError @'[Address, Address] "NotOwner"
  limit <- stateVar @UInt64 public "limit"
  count <- stateVar @UInt32 public "count"
  entries <- stateVar @(Mapping UInt32 (Struct Entry)) public "entries"
  register <- fn public nonpayable "register" (arg "value") (arg "id") $ \value ident -> do
    e <- local "e" (struct @Entry (sender, value))
    ifThen (value > limit) $ revertWith tooLarge (e, limit)
    count += 1
    ident .= count
    entries ! ident .= e
    emit registered (sender, ident, e)
  _ <- fn public nonpayable "update" (arg "id", arg "value") () $ \(ident, value) () -> do
    e <- local "e" (entries ! ident)
    requireWith (e.owner /= 0) unknown ident
    requireWith (e.owner == sender) notOwner (sender, e.owner)
    e.value .= value
    emit registered (sender, ident, copy e)
  _ <- fn public nonpayable "registerMany" (arg @(Mem (DArray UInt64)) "values") (arg "total") $
    \values total -> do
      ids <- local "ids" (new @UInt32 (len values))
      i <- local "i" (u256 0)
      while (i < len values) $ do
        ident <- callAs "id" register (values ! i)
        ids ! i .= ident
        total += values ! i
        i += 1
      emit batch (ids, total)
  ctor (arg "limit_") $ \l -> do
    limit .= l
    emit created (sender, l)
