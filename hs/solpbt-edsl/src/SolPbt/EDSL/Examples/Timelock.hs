{-# LANGUAGE RecursiveDo #-}

-- | @examples/Timelock.sol@ na EDSL: guardas com erros customizados, uma
-- trava em volta do @_@, código depois do @_@, um @return@ no modificador,
-- uma local do modificador que sobrevive ao corpo, um modificador numa função
-- interna e outro no construtor.
module SolPbt.EDSL.Examples.Timelock (Timelock, timelock) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)

import SolPbt.EDSL

data Timelock

timelock :: ContractDef Timelock ()
timelock = contract $ mdo
  deposited <- event @'[Indexed Address, UInt256, UInt256] "Deposited"
  withdrawn <- event @'[Indexed Address, UInt256] "Withdrawn"
  notOwner <- customError @'[Address] "NotOwner"
  pausedE <- customError @'[] "Paused"
  tooEarly <- customError @'[UInt256, UInt256] "TooEarly"
  owner <- stateVarInit @Address public "owner" sender
  paused <- stateVar @Bool public "paused"
  locked <- stateVar @Bool private "locked"
  delay <- stateVar @UInt64 public "delay"
  balances <- stateVar @(Mapping Address UInt256) public "balances"
  unlockAt <- stateVar @(Mapping Address UInt256) public "unlockAt"
  total <- stateVar @UInt256 public "total"
  ops <- stateVar @UInt256 public "ops"

  onlyOwner <- modifier view "onlyOwner" () $ \() ->
    before $ ifThen (sender /= owner) $ revertWith notOwner sender
  whenNotPaused <- modifier view "whenNotPaused" () $ \() ->
    before $ ifThen paused $ revertWith pausedE ()
  nonReentrant <- modifier nonpayable "nonReentrant" () $ \() ->
    around (require (not locked) "reentrant" >> (locked .= true)) $ \() -> locked .= false
  counted <- modifier nonpayable "counted" () $ \() -> after (ops += 1)
  skipZero <- modifier pureFn "skipZero" (arg @UInt256 "amount") $ \amount ->
    before $ ifThen (amount == 0) ret_
  changesTotal <- modifier view "changesTotal" (arg @UInt256 "amount", arg @Bool "up") $ \(amount, up) ->
    around (local "before" total) $ \before0 ->
      ifElse up (require (total == before0 + amount) "total")
                (require (total + amount == before0) "total")
  validDelay <- modifier pureFn "validDelay" (arg @UInt64 "d") $ \d ->
    before $ require (d <= 1000000) "delay"

  _ <- fn external nonpayable "deposit" (arg "amount") (arg "unlock") $ \amount unlock ->
    withMods [ use whenNotPaused (), use nonReentrant (), use skipZero amount
             , use changesTotal (amount, true), use counted () ] $ do
      unlock .= timestamp + conv delay
      balances ! sender += amount
      unlockAt ! sender .= unlock
      total += amount
      emit deposited (sender, amount, unlock)
  _ <- fn external nonpayable "withdraw" () (arg "amount") $ \() amount ->
    withMods [use whenNotPaused (), use nonReentrant (), use counted ()] $ do
      amount .= balances ! sender
      ifThen (amount == 0) $ ret 0
      ifThen (timestamp < unlockAt ! sender) $ revertWith tooEarly (timestamp, unlockAt ! sender)
      call_ debit (sender, amount)
      emit withdrawn (sender, amount)
  debit <- fn internal nonpayable "debit" (arg @Address "who", arg @UInt256 "amount") () $ \(who, amount) () ->
    withMods [use changesTotal (amount, false)] $ do
      balances ! who -= amount
      total -= amount
  _ <- fn external nonpayable "setPaused" (arg "p") () $ \p () ->
    withMods [use onlyOwner ()] $ paused .= p
  _ <- fn external nonpayable "setDelay" (arg "d") () $ \d () ->
    withMods [use onlyOwner (), use validDelay d] $ delay .= d
  ctor (arg "delay_") $ \d -> withMods [use validDelay d] $ delay .= d
