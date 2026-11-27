{-# LANGUAGE OverloadedRecordDot #-}

-- | @examples/Registry.sol@ na EDSL: um array dinâmico de structs (com um
-- array fixo dentro), um enum, ponteiros de storage, push/pop/delete, cópia
-- de storage para storage e getters.
module SolPbt.EDSL.Examples.Registry (Registry, Task, Status (..), registry) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)

import SolPbt.EDSL

data Registry

data Status = Open | Done | Cancelled
  deriving (Eq, Show, Enum, Bounded)

instance SolEnum Status

data Task

instance SolStruct Task where
  type Fields Task =
    '[ "id" ::: UInt32, "owner" ::: Address, "status" ::: EnumOf Status, "scores" ::: Array UInt8 3 ]

registry :: ContractDef Registry ()
registry = contract $ do
  tasks <- stateVar @(DArray (Struct Task)) public "tasks"
  owned <- stateVar @(Mapping Address (DArray UInt256)) internal "owned"
  slots <- stateVar @(Array UInt16 4) public "slots"
  nextId <- stateVar @UInt32 public "nextId"
  let lastIndex = len tasks - 1
      task i = tasks ! i
  _ <- fn public nonpayable "add" () (arg "r") $ \() _ -> do
    push0 tasks
    t <- local "t" (tasks ! lastIndex)
    t.id .= nextId
    t.owner .= sender
    nextId += 1
    push (owned ! sender) lastIndex
    ret lastIndex
  _ <- fn public nonpayable "finish" (arg "i") () $ \i () -> do
    t <- local "t" (task i)
    require (t.owner == sender) "not owner"
    require (t.status == enumLit Open) "not open"
    t.status .= enumLit Done
  _ <- fn public nonpayable "score" (arg "i", arg "k", arg "v") () $ \(i, k, v) () ->
    (task i).scores ! k .= v
  _ <- fn public view "scoreOf" (arg "i", arg "k") (arg "r") $ \(i, k) _ -> ret ((task i).scores ! k)
  _ <- fn public nonpayable "setStatus" (arg "i", arg @UInt8 "s") () $ \(i, s) () ->
    (task i).status .= conv s
  _ <- fn public view "statusOf" (arg "i") (arg "r") $ \i _ -> ret (task i).status
  _ <- fn public nonpayable "removeLast" () () $ \() () -> pop tasks
  _ <- fn public nonpayable "clear" (arg "i") () $ \i () -> delete (task i)
  _ <- fn public nonpayable "copy" (arg "from", arg "to") () $ \(from, to) () ->
    task to .= copy (task from)
  _ <- fn public view "count" () (arg "r") $ \() _ -> ret (len tasks)
  _ <- fn public view "ownedCount" (arg "who") (arg "r") $ \who _ -> ret (len (owned ! who))
  _ <- fn public nonpayable "setSlot" (arg "i", arg "v") () $ \(i, v) () -> slots ! i .= v
  pure ()
