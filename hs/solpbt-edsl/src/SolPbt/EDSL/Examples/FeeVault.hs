-- | @examples/FeeVault.sol@ na EDSL: uma constante pública, constantes que
-- dependem de outras, uma constante num bloco @unchecked@ e imutáveis
-- atribuídas no construtor (uma delas de novo num desvio) ou com
-- inicializador. Uma divisão entre constantes é feita na execução (ADR 0020).
module SolPbt.EDSL.Examples.FeeVault (FeeVault, feeVault) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)

import SolPbt.EDSL

data FeeVault

feeVault :: ContractDef FeeVault ()
feeVault = contract $ do
  deposited <- event @'[Indexed Address, UInt64, UInt64] "Deposited"
  feeTooHigh <- customError @'[UInt16, UInt16] "FeeTooHigh"
  belowMinimum <- customError @'[UInt64] "BelowMinimum"
  overCap <- customError @'[UInt64, UInt64] "OverCap"
  bps <- constant @UInt16 public "BPS" 10000
  maxFee <- constant @UInt16 internal "MAX_FEE" (bps / 20)
  capC <- constant @UInt64 internal "CAP" (2 ** u8 40)
  minDeposit <- constant @UInt64 internal "MIN_DEPOSIT" (shr capC (u8 30))
  owner <- immutable @Address public "owner"
  fee <- immutable @UInt16 public "fee"
  cap <- immutable @UInt64 public "cap"
  _ <- immutableInit @UInt256 public "deployedAt" timestamp
  balances <- stateVar @(Mapping Address UInt64) public "balances"
  collected <- stateVar @UInt64 public "collected"
  total <- stateVar @UInt64 public "total"
  quote <- fn public view "quote" (arg "amount") (arg "r") $ \amount _ ->
    ret (conv @UInt64 (conv @UInt256 amount * conv fee / conv bps))
  _ <- fn public nonpayable "deposit" (arg "amount") () $ \amount () -> do
    ifThen (amount < minDeposit) $ revertWith belowMinimum amount
    f <- local "f" (call quote amount)
    ifThen (total + amount > cap) $ revertWith overCap (total + amount, cap)
    balances ! sender += amount - f
    collected += f
    total += amount
    emit deposited (sender, amount - f, f)
  _ <- fn public nonpayable "withdrawFees" () (arg "amount") $ \() amount -> do
    require (sender == owner) "not owner"
    amount .= collected
    collected .= 0
  _ <- fn public pureFn "wrapped" () (arg "r") $ \() _ -> unchecked (ret (bps * 7))
  ctor (arg "fee_", arg "cap_") $ \(fee_, cap_) -> do
    ifThen (fee_ > maxFee) $ revertWith feeTooHigh (fee_, maxFee)
    owner .= sender
    fee .= fee_
    cap .= capC
    ifThen (cap_ /= 0 && cap_ < capC) $ cap .= cap_
