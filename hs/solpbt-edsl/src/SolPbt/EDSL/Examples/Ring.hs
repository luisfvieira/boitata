{-# LANGUAGE OverloadedRecordDot #-}
{-# LANGUAGE RecursiveDo #-}

-- | @examples/Ring.sol@ na EDSL (F13d, ADR 0034): @tag.length@ de um
-- @bytes4@ ('bytesLen') e o resultado de uma chamada de baixo nível numa
-- variável de estado ('lowCallIntoState'). Na EDSL, o tamanho de um array é
-- um número no tipo ('Array'): o programa impresso tem @uint64[4]@ onde o
-- exemplo tem @uint64[SIZE]@.
module SolPbt.EDSL.Examples.Ring
  ( Ring
  , Watcher
  , RingTest
  , Window
  , RingH (..)
  , ring
  , watcher
  , ringTest
  , ringProgram
  ) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)

import SolPbt.EDSL

data Ring
data Watcher
data RingTest
data Window

instance SolStruct Window where
  type Fields Window = '[ "values" ::: Array (UInt 64) 4, "count" ::: UInt8 ]

-- | As funções do anel que o contrato de teste chama.
data RingH = RingH
  { hPushes :: Fn Ring '[] '[UInt256] 'VExternal 'MView
  , hCount :: Fn Ring '[] '[UInt8] 'VExternal 'MView
  }

ring :: ContractDef Ring RingH
ring = contract $ mdo
  size <- constant @UInt256 internal "SIZE" 4
  historyN <- constant @UInt256 internal "HISTORY" (size * 2)
  empty <- customError @'[] "Empty"
  window <- stateVar @(Struct Window) internal "window"
  history <- stateVar @(Array (UInt 64) 8) public "history"
  (pushes, pushesG) <- publicVar @UInt256 "pushes"
  watcherV <- stateVar @Address public "watcher"
  notified <- stateVar @Bool public "notified"
  tag <- stateVarInit @Bytes4 public "tag" (lit (BytesN 0x52494e47))
  _ <- fn external nonpayable "push" (arg @(UInt 64) "v") () $ \v () -> do
    window.values ! (pushes % size) .= v
    history ! (pushes % historyN) .= v
    ifThen (conv @UInt256 window.count < size) $ window.count += 1
    pushes += 1
    lowCallIntoState notified watcherV NoValue
  countF <- fn external view "count" () (arg @UInt8 "c") $ \() c -> c .= window.count
  sumF <- fn public view "sum" () (arg @UInt256 "s") $ \() s -> do
    i <- local "i" (u256 0)
    while (i < conv window.count) $ do
      s += conv (window.values ! i)
      i += 1
  _ <- fn external view "average" () (arg @UInt256 "a") $ \() a -> do
    ifThen (window.count == 0) $ revertWith empty ()
    total <- callAs "total" sumF ()
    a .= total / conv window.count
  _ <- fn external view "snapshot" () (arg @(Mem (Array (UInt 64) 4)) "s") $ \() s ->
    s .= copy window.values
  _ <- fn external view "tagWidth" () (arg @UInt8 "w") $ \() w -> w .= bytesLen tag
  ctor (arg "w") $ \w -> watcherV .= w
  pure (RingH pushesG countF)

watcher :: ContractDef Watcher ()
watcher = contract $ do
  pings <- stateVar @UInt256 public "pings"
  fallback nonpayable $ pings += 1

ringTest :: ContractDef RingTest ()
ringTest = contract $ do
  let RingH pushesG countG = handles ring
  target <- stateVar @(Contract Ring) public "ring"
  _ <- fn external view "invariant_countFollowsPushes" () (arg @Bool "r") $ \() _ -> do
    p <- extAs "p" target pushesG ()
    c <- extAs "c" target countG ()
    ret (conv @UInt256 c == cond (p < 4) p 4)
  ctor (arg "r") $ \r -> target .= r

ringProgram :: [AnyContract]
ringProgram = [anyContract ring, anyContract watcher, anyContract ringTest]
