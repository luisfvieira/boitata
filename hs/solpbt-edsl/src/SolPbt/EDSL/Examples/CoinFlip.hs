{-# LANGUAGE RecursiveDo #-}

-- | @examples/CoinFlip.sol@ na EDSL (ADR 0026): cara ou coroa com
-- commit-reveal, com @keccak256(abi.encodePacked(...))@ no compromisso, uma
-- constante @keccak256(abi.encode(...))@ e o vencedor pelo hash dos dois
-- segredos.
module SolPbt.EDSL.Examples.CoinFlip (CoinFlip, coinFlip) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)

import SolPbt.EDSL

data CoinFlip

coinFlip :: ContractDef CoinFlip ()
coinFlip = contract $ mdo
  committed <- event @'[Indexed Address, Bytes32] "Committed"
  revealedE <- event @'[Indexed Address, UInt256] "Revealed"
  notPlayer <- customError @'[Address] "NotPlayer"
  badReveal <- customError @'[Address] "BadReveal"
  pending <- customError @'[] "Pending"
  domain <- constant @Bytes32 public "DOMAIN" (keccak256 (u256 1))
  alice <- immutable @Address public "alice"
  bob <- immutable @Address public "bob"
  commitments <- stateVar @(Mapping Address Bytes32) public "commitments"
  secrets <- stateVar @(Mapping Address UInt256) public "secrets"
  revealed <- stateVar @(Mapping Address Bool) public "revealed"
  onlyPlayer <- modifier view "onlyPlayer" () $ \() ->
    before $ ifThen (sender /= alice && sender /= bob) $ revertWith notPlayer sender
  commitmentOf <- fn public pureFn "commitmentOf" (arg @UInt256 "secret", arg @Bytes32 "salt", arg @Address "who")
    (arg "r") $ \(secret, salt, who) _ -> ret (keccak256Packed (domain, secret, salt, who))
  _ <- fn external nonpayable "commit" (arg @Bytes32 "c") () $ \c () -> withMods [use onlyPlayer ()] $ do
    require (commitments ! sender == conv (u256 0)) "already committed"
    commitments ! sender .= c
    emit committed (sender, c)
  _ <- fn external nonpayable "reveal" (arg @UInt256 "secret", arg @Bytes32 "salt") () $ \(secret, salt) () ->
    withMods [use onlyPlayer ()] $ do
      ifThen (call commitmentOf (secret, salt, sender) /= commitments ! sender) $ revertWith badReveal sender
      require (not (revealed ! sender)) "already revealed"
      secrets ! sender .= secret
      revealed ! sender .= true
      emit revealedE (sender, secret)
  _ <- fn external view "winner" () (arg @Address "r") $ \() _ -> do
    ifThen (not (revealed ! alice) || not (revealed ! bob)) $ revertWith pending ()
    bit <- local "bit" (conv @UInt256 (keccak256 (secrets ! alice, secrets ! bob)) % 2)
    ret (cond (bit == 0) alice bob)
  ctor (arg "a", arg "b") $ \(a, b) -> do
    alice .= a
    bob .= b
