-- | @examples/Vault.sol@ na EDSL (ADR 0018): a interface @IReceiver@, o cofre
-- e dois clientes, @Saver@ e @Attacker@, que chamam o cofre pelos handles das
-- funções dele.
module SolPbt.EDSL.Examples.Vault
  ( IReceiver
  , Vault
  , Saver
  , Attacker
  , VaultH (..)
  , iReceiver
  , vault
  , saver
  , attacker
  , vaultProgram
  ) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)

import SolPbt.EDSL

data IReceiver
data Vault
data Saver
data Attacker

iReceiver :: ContractDef IReceiver (Fn IReceiver '[UInt256] '[] 'VExternal 'MPayable)
iReceiver = interface $ ifaceFn payable "onWithdraw" (arg "amount") ()

-- | As funções do cofre que os clientes chamam.
data VaultH = VaultH
  { vDeposit :: Fn Vault '[] '[] 'VExternal 'MPayable
  , vWithdraw :: Fn Vault '[UInt256] '[] 'VExternal 'MNonpayable
  , vBalances :: Fn Vault '[Address] '[UInt256] 'VExternal 'MView
  }

vault :: ContractDef Vault VaultH
vault = contract $ do
  let onWithdraw = handles iReceiver
  withdrawn <- event @'[Indexed Address, UInt256] "Withdrawn"
  insufficient <- customError @'[UInt256, UInt256] "Insufficient"
  (balances, balancesG) <- publicVar @(Mapping Address UInt256) "balances"
  totalDeposits <- stateVar @UInt256 public "totalDeposits"
  deposit <- fn external payable "deposit" () () $ \() () -> do
    balances ! sender += msgValue
    totalDeposits += msgValue
  withdraw <- fn external nonpayable "withdraw" (arg "amount") () $ \amount () -> do
    b <- local "b" (balances ! sender)
    ifThen (b < amount) $ revertWith insufficient (b, amount)
    balances ! sender .= b - amount
    totalDeposits -= amount
    extV_ (conv @(Contract IReceiver) sender) onWithdraw amount amount
    emit withdrawn (sender, amount)
  _ <- fn external view "held" () (arg "r") $ \() _ -> ret (balance self)
  pure (VaultH deposit withdraw balancesG)

saver :: ContractDef Saver ()
saver = contract $ do
  let VaultH deposit withdraw balancesG = handles vault
  v <- immutable @(Contract Vault) public "vault"
  received <- stateVar @UInt256 public "received"
  _ <- fn external payable "save" () () $ \() () -> extV_ v deposit msgValue ()
  _ <- fn external nonpayable "take" (arg "amount") () $ \amount () -> ext_ v withdraw amount
  _ <- fn external payable "onWithdraw" (arg @UInt256 "amount") () $ \_ () -> received += msgValue
  saved <- fn external view "saved" () (arg "r") $ \() _ -> ret (ext v balancesG self)
  _ <- fn external view "savedViaThis" () (arg "r") $ \() _ -> ret (ext this saved ())
  ctor (arg "v") $ \x -> v .= x

attacker :: ContractDef Attacker ()
attacker = contract $ do
  let VaultH deposit withdraw _ = handles vault
  v <- immutable @(Contract Vault) public "vault"
  reentries <- stateVar @UInt256 public "reentries"
  stolen <- stateVar @UInt256 public "stolen"
  _ <- fn external payable "attack" () () $ \() () -> do
    extV_ v deposit msgValue ()
    ext_ v withdraw msgValue
  _ <- fn external payable "onWithdraw" (arg "amount") () $ \amount () -> do
    stolen += msgValue
    ifThen (reentries == 0) $ do
      reentries += 1
      ext_ v withdraw amount
  ctor (arg "v") $ \x -> v .= x

vaultProgram :: [AnyContract]
vaultProgram = [anyContract iReceiver, anyContract vault, anyContract saver, anyContract attacker]
