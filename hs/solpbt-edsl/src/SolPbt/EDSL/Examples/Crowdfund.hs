{-# LANGUAGE RecursiveDo #-}

-- | @examples/Crowdfund.sol@ na EDSL: construtor @payable@, uma imutável
-- @address payable@, funções @payable@ (uma com modificador), uma função
-- interna que lê @msg.value@, @address(this).balance@ e saldos de outras
-- contas.
module SolPbt.EDSL.Examples.Crowdfund (Crowdfund, crowdfund) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)

import SolPbt.EDSL

data Crowdfund

crowdfund :: ContractDef Crowdfund ()
crowdfund = contract $ mdo
  contributed <- event @'[Indexed Address, UInt256, UInt256] "Contributed"
  closed <- customError @'[UInt256, UInt256] "Closed"
  tooSmall <- customError @'[UInt256, UInt256] "TooSmall"
  minC <- constant @UInt256 public "MIN" 10
  beneficiary <- immutable @AddressPayable public "beneficiary"
  goal <- immutable @UInt256 public "goal"
  deadline <- immutable @UInt256 public "deadline"
  seed <- stateVar @UInt256 public "seed"
  raised <- stateVar @UInt256 public "raised"
  contributions <- stateVar @(Mapping Address UInt256) public "contributions"
  open <- modifier view "open" () $ \() ->
    before $ ifThen (timestamp >= deadline) $ revertWith closed (timestamp, deadline)
  _ <- fn external payable "contribute" () (arg "r") $ \() _ -> withMods [use open ()] $ do
    ifThen (msgValue < minC) $ revertWith tooSmall (msgValue, minC)
    call_ credit sender
    ret raised
  _ <- fn external payable "contributeFor" (arg "who") () $ \who () -> withMods [use open ()] $ do
    ifThen (msgValue < minC) $ revertWith tooSmall (msgValue, minC)
    call_ credit who
  credit <- fn internal nonpayable "credit" (arg @Address "who") () $ \who () -> do
    contributions ! who += msgValue
    raised += msgValue
    emit contributed (who, msgValue, raised)
  reached <- fn public view "reached" () (arg "r") $ \() _ -> ret (raised >= goal)
  _ <- fn external view "held" () (arg "r") $ \() _ -> ret (balance self)
  _ <- fn external view "balanceOf" (arg @Address "a") (arg "r") $ \a _ -> ret (balance a)
  _ <- fn external view "isBeneficiary" (arg @Address "a") (arg "r") $ \a _ -> ret (a == conv beneficiary)
  _ <- fn external view "payee" () (arg "r") $ \() _ -> ret (toPayable sender)
  _ <- fn external view "status" () (arg @UInt256 "r") $ \() _ -> do
    ifThen (call reached ()) $ ret 2
    ret (cond (timestamp < deadline) 1 0)
  ctorPayable (arg "beneficiary_", arg "goal_", arg "duration") $ \(b, g, d) -> do
    beneficiary .= b
    goal .= g
    deadline .= timestamp + d
    seed .= msgValue
