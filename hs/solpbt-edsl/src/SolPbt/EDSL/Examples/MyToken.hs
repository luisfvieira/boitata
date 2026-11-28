{-# LANGUAGE RecursiveDo #-}

-- | @examples/MyTokenM1.sol@ e as variantes com bugs plantados, na EDSL.
module SolPbt.EDSL.Examples.MyToken
  ( MyTokenM1
  , MyTokenM1SelfTransfer
  , MyTokenM1Unchecked
  , myTokenM1
  , myTokenM1SelfTransfer
  , myTokenM1Unchecked
  ) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)

import Data.Typeable (Typeable)
import SolPbt.EDSL

data MyTokenM1
data MyTokenM1SelfTransfer
data MyTokenM1Unchecked

-- | O corpo de @_transfer(from, to, value)@, dado o mapeamento de saldos.
type TransferBody c =
  Exp c ViewE 'LStore (Mapping Address UInt256)
  -> (Exp c PureE 'LLocal Address, Exp c PureE 'LLocal Address, Exp c PureE 'LLocal UInt256)
  -> Code (FnS c 'VInternal 'MNonpayable '[]) ()

-- | O MyTokenM1 com o corpo de @_transfer@ dado.
tokenM1 :: forall c. Typeable c => TransferBody c -> ContractDef c ()
tokenM1 transferBody = contract $ mdo
  totalSupply <- stateVar @UInt256 public "totalSupply"
  minter <- stateVar @Address public "minter"
  balanceOf <- stateVar @(Mapping Address UInt256) public "balanceOf"
  allowance <- stateVar @(Mapping Address (Mapping Address UInt256)) public "allowance"

  _ <- fn public nonpayable "transfer" (arg "to", arg "value") (arg @Bool "ok") $ \(to, value) _ -> do
    call_ transfer_ (sender, to, value)
    ret true

  _ <- fn public nonpayable "approve" (arg "spender", arg "value") (arg @Bool "ok") $ \(spender, value) _ -> do
    require (spender /= 0) "zero address"
    allowance ! sender ! spender .= value
    ret true

  _ <- fn public nonpayable "transferFrom" (arg "from", arg "to", arg "value") (arg @Bool "ok") $
    \(from, to, value) _ -> do
      allowed <- local "allowed" (allowance ! from ! sender)
      require (allowed >= value) "insufficient allowance"
      allowance ! from ! sender .= allowed - value
      call_ transfer_ (from, to, value)
      ret true

  _ <- fn public nonpayable "mint" (arg "to", arg "value") () $ \(to, value) () -> do
    require (sender == minter) "not minter"
    call_ mint_ (to, value)

  transfer_ <- fn internal nonpayable "_transfer" (arg "from", arg "to", arg "value") () $
    \args () -> transferBody balanceOf args

  mint_ <- fn internal nonpayable "_mint" (arg @Address "to", arg @UInt256 "value") () $ \(to, value) () -> do
    require (to /= 0) "zero address"
    totalSupply += value
    balanceOf ! to += value

  ctor (arg "initialSupply") $ \initialSupply -> do
    minter .= sender
    call_ mint_ (sender, initialSupply)

-- | @examples/MyTokenM1.sol@.
myTokenM1 :: ContractDef MyTokenM1 ()
myTokenM1 = tokenM1 $ \balanceOf (from, to, value) -> do
  require (to /= 0) "zero address"
  available <- local "available" (balanceOf ! from)
  require (available >= value) "insufficient balance"
  balanceOf ! from .= available - value
  balanceOf ! to += value

-- | @examples/MyTokenM1SelfTransfer.sol@: lê os dois saldos antes de escrever,
-- então uma transferência para si mesmo cria tokens.
myTokenM1SelfTransfer :: ContractDef MyTokenM1SelfTransfer ()
myTokenM1SelfTransfer = tokenM1 $ \balanceOf (from, to, value) -> do
  require (to /= 0) "zero address"
  fromBalance <- local "fromBalance" (balanceOf ! from)
  toBalance <- local "toBalance" (balanceOf ! to)
  require (fromBalance >= value) "insufficient balance"
  balanceOf ! from .= fromBalance - value
  balanceOf ! to .= toBalance + value

-- | @examples/MyTokenM1Unchecked.sol@: não confere o saldo e subtrai dentro de
-- @unchecked@, então o saldo do remetente dá a volta.
myTokenM1Unchecked :: ContractDef MyTokenM1Unchecked ()
myTokenM1Unchecked = tokenM1 $ \balanceOf (from, to, value) -> do
  require (to /= 0) "zero address"
  unchecked $ do
    balanceOf ! from -= value
    balanceOf ! to += value
