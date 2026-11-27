-- | @examples/Bank.sol@ na EDSL (ADR 0019): a interface @IBank@, o banco
-- correto, o banco vulnerável (zera o saldo depois da chamada de baixo nível)
-- e o atacante, que reentra a partir de @receive@. Os dois bancos vêm da
-- mesma função Haskell.
module SolPbt.EDSL.Examples.Bank
  ( IBank
  , Bank
  , VulnerableBank
  , Attacker
  , iBank
  , bank
  , vulnerableBank
  , attacker
  , bankProgram
  ) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)

import Control.Monad (unless, when)
import Data.Typeable (Typeable)
import SolPbt.EDSL

data IBank
data Bank
data VulnerableBank
data Attacker

iBank :: ContractDef IBank (Fn IBank '[] '[] 'VExternal 'MPayable, Fn IBank '[] '[] 'VExternal 'MNonpayable)
iBank = interface $ do
  d <- ifaceFn payable "deposit" () ()
  w <- ifaceFn nonpayable "withdraw" () ()
  pure (d, w)

-- | O banco; @safe@ diz se o saldo é zerado antes da chamada que envia o ether.
bankWith :: forall c. Typeable c => Bool -> ContractDef c ()
bankWith safe = contract $ do
  depositE <- event @'[Indexed Address, UInt256] "Deposit"
  withdrawalE <- event @'[Indexed Address, UInt256] "Withdrawal"
  nothing <- customError @'[] "NothingToWithdraw"
  failed <- customError @'[] "TransferFailed"
  balances <- stateVar @(Mapping Address UInt256) public "balances"
  _ <- fn public payable "deposit" () () $ \() () -> do
    balances ! sender += msgValue
    emit depositE (sender, msgValue)
  _ <- fn public nonpayable "withdraw" () () $ \() () -> do
    amount <- local "amount" (balances ! sender)
    ifThen (amount == 0) $ revertWith nothing ()
    when safe $ balances ! sender .= 0
    ok <- lowCallAs "ok" sender (WithValue amount)
    ifThen (not ok) $ revertWith failed ()
    unless safe $ balances ! sender .= 0
    emit withdrawalE (sender, amount)
  pure ()

bank :: ContractDef Bank ()
bank = bankWith True

vulnerableBank :: ContractDef VulnerableBank ()
vulnerableBank = bankWith False

attacker :: ContractDef Attacker ()
attacker = contract $ do
  let (deposit, withdraw) = handles iBank
  b <- immutable @(Contract IBank) public "bank"
  reentries <- stateVar @UInt256 public "reentries"
  maxReentries <- constant @UInt256 public "MAX_REENTRIES" 10
  receive $ ifThen (balance (conv @Address b) >= msgValue && reentries < maxReentries) $ do
    reentries += 1
    ext_ b withdraw ()
  _ <- fn public payable "attack" () () $ \() () -> do
    extV_ b deposit msgValue ()
    ext_ b withdraw ()
  ctor (arg "target") $ \t -> b .= t

bankProgram :: [AnyContract]
bankProgram = [anyContract iBank, anyContract bank, anyContract vulnerableBank, anyContract attacker]
