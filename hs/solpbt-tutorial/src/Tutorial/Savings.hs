{-# LANGUAGE DataKinds #-}

-- | O exemplo da segunda parte do tutorial (@docs/tutorial/02-haskell.md@): o
-- cofre de @docs/tutorial/solidity/Savings.sol@ escrito na EDSL, uma campanha
-- com um invariante Haskell e o atacante gerado, e uma propriedade QuickCheck
-- sobre a API de execução. Os trechos do tutorial são copiados deste arquivo,
-- e um teste confere que continuam iguais.
module Tutorial.Savings
  ( -- * O contrato
    Savings
  , Variant (..)
  , savings
  , savingsSolidity
    -- * A campanha
  , actor1
  , savingsSetup
  , solvent
  , savingsCampaign
  , savingsExport
    -- * Uma propriedade QuickCheck
  , feeOf
  , prop_feeMonotonic
  ) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)
import qualified Prelude as P

import Control.Monad (when)
import Data.List (intercalate)
import Data.Text (Text)
import qualified SolPbt.Core.World as W
import SolPbt.EDSL
import SolPbt.PBT
import SolPbt.PBT.Attacker (attackerFor, attackerName)
import SolPbt.PBT.Foundry (defaultExport, exportFoundry)
import SolPbt.Syntax (renderProgram)
import Test.QuickCheck (Gen, Property, choose, discard, forAll, oneof, property)

-- * O contrato

-- | O tipo que dá nome ao contrato (o nome Solidity vem do nome do tipo).
data Savings

-- | A versão correta e as duas variantes com defeito do tutorial.
data Variant = Correct | Reentrant | UncheckedFee
  deriving (Eq, Show, Enum, Bounded)

savings :: Variant -> ContractDef Savings ()
savings variant = contract $ do
  locked <- customError @'[UInt256] "Locked"
  nothing <- customError @'[] "NothingToWithdraw"
  failed <- customError @'[] "TransferFailed"
  lockTime <- immutable @UInt256 public "lockTime"
  feeBps <- immutable @UInt256 public "feeBps"
  balances <- stateVar @(Mapping Address UInt256) public "balances"
  unlockAt <- stateVar @(Mapping Address UInt256) public "unlockAt"
  _ <- fn external payable "deposit" () () $ \() () -> do
    balances ! sender += msgValue
    unlockAt ! sender .= timestamp + lockTime
  fee <- fn public view "fee" (arg "amount") (arg "r") $ \amount _ ->
    if variant P.== UncheckedFee
      then unchecked (ret (amount * feeBps / 10000))
      else ret (amount * feeBps / 10000)
  _ <- fn external nonpayable "withdraw" () () $ \() () -> do
    amount <- local "amount" (balances ! sender)
    ifThen (amount == 0) $ revertWith nothing ()
    ifThen (timestamp < unlockAt ! sender) $ revertWith locked (unlockAt ! sender)
    when (variant P./= Reentrant) $ balances ! sender .= 0
    ok <- lowCallAs "ok" sender (WithValue (amount - call fee amount))
    ifThen (not ok) $ revertWith failed ()
    when (variant P.== Reentrant) $ balances ! sender .= 0
  ctor (arg "lock", arg "bps") $ \(lock, bps) -> do
    require (bps <= 10000) "taxa acima de 100%"
    lockTime .= lock
    feeBps .= bps

-- | O programa impresso como Solidity 0.8.x.
savingsSolidity :: Variant -> Either String Text
savingsSolidity variant = renderProgram <$> compileProgram [anyContract (savings variant)]

-- * A campanha

actor1 :: W.Address
actor1 = 0x10000

-- | Implanta o cofre (prazo de um dia, taxa de 0,5%) e o atacante gerado da
-- interface dele, e devolve os endereços dos dois.
savingsSetup :: Variant -> Either String ((W.Address, W.Address), Setup)
savingsSetup variant = do
  prog <- compileProgram [anyContract (savings variant)]
  atk <- attackerFor prog ["Savings"]
  let atkName = attackerName prog
  runSetup (addContracts prog [atk]) $ do
    markGenerated atkName
    mapM_ (\a -> fund a (100 P.* 10 P.^ (18 :: Int))) defaultActors
    s <- deployContract actor1 "Savings" [W.uint 86400, W.uint 50]
    k <- deployContract actor1 atkName [W.address s]
    nameAddress s "savings"
    nameAddress k "attacker"
    pure (s, k)

-- | O cofre cobre a soma de todos os saldos, inclusive o do atacante: um
-- invariante Haskell enxerga todas as chaves do mapeamento. A forma Solidity,
-- calculada no mundo final, é a conferência do teste Foundry exportado.
solvent :: W.Address -> Invariant
solvent s = invariantWithSolidity "o cofre cobre todos os saldos" holds sol
  where
    holds w = maybe False (P.<= W.etherBalance s w) (sumOfMapping s "balances" w)
    sol w =
      let keys = maybe [] (map fst) (W.mappingEntries s "balances" [] w)
          owed = ["Savings(savings).balances(" <> solAddress k <> ")" | k <- keys]
      in (if null owed then "0" else intercalate " + " owed) <> " <= address(savings).balance"

savingsCampaign :: Variant -> Either String Campaign
savingsCampaign variant = do
  ((s, k), setup) <- savingsSetup variant
  pure (fromSetup setup [s, k] defaultActors [solvent s])

-- | Roda a campanha e escreve o contraexemplo como teste Foundry ('Left' se
-- ela passa).
savingsExport :: Variant -> Either String String
savingsExport variant = do
  c <- savingsCampaign variant
  exportFoundry defaultExport c (checkWithSeed 1 defaultConfig {cfgRuns = 2000} c)

-- * Uma propriedade QuickCheck

-- | @fee(x)@ chamada sem transação ('query'); 'Nothing' se reverte.
feeOf :: W.Address -> W.World -> Integer -> Maybe Integer
feeOf s w x = case W.query actor1 s "fee" [W.uint x] w of
  W.Success [W.DVal (W.VInt f)] -> Just f
  _ -> Nothing

-- | Inteiros pequenos e inteiros de 256 bits quaisquer.
genUint :: Gen Integer
genUint = oneof [choose (0, 10 P.^ (6 :: Int)), choose (0, 2 P.^ (256 :: Int) P.- 1)]

-- | Sacar mais nunca custa uma taxa menor. Um revert (overflow) descarta o caso.
prop_feeMonotonic :: W.Address -> W.World -> Property
prop_feeMonotonic s w = forAll genUint $ \a -> forAll genUint $ \b ->
  case (feeOf s w (min a b), feeOf s w (max a b)) of
    (Just lo, Just hi) -> property (lo P.<= hi)
    _ -> discard
