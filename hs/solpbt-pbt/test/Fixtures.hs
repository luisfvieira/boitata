-- | Campanhas com roteiro (ADR 0023), usadas pelos testes e pelos testes
-- Foundry exportados (@tests/pbt/export@): as de @tests/pbt/*.sol@, com
-- propriedades em Solidity, e algumas de "SolPbt.Core.Examples" e de
-- contratos escritos aqui, com invariantes Haskell.
module Fixtures
  ( fixtureDir
  , exportDir
  , tokenSupplyCampaign
  , bankSolvencyCampaign
  , averageCampaign
  , auctionCampaign
  , tokenCampaignS
  , counterCampaignS
  , batchCampaignS
  , crowdfundCampaignS
  , piggyCampaign
  , counter
  , batch
  , crowdfundSilent
  ) where

import SolPbt.Core.Build
import SolPbt.Core.Examples
import SolPbt.Core.Interp (Scontract (..), Sfun_decl (..), Sprogram, programOf)
import SolPbt.Core.World
import SolPbt.PBT
import SolPbt.PBT.Attacker (attackerFor, attackerName)
import SolPbt.Syntax (parseProgram, renderDiagnostic)
import qualified Data.Text as T
import qualified Data.Text.IO as T

fixtureDir, exportDir :: FilePath
fixtureDir = "../../tests/pbt"
exportDir = "../../tests/pbt/export"

a1, a3 :: Address
a1 = 0x10000
a3 = 0x30000

orFail :: Either String a -> IO a
orFail = either fail pure

-- | O MyTokenM1 com o bug da transferência para si mesmo e o contrato de
-- teste com @invariant_actorsWithinSupply@ (@tests/pbt/TokenSupply.sol@).
tokenSupplyCampaign :: IO Campaign
tokenSupplyCampaign = do
  r <- setupFile (fixtureDir <> "/TokenSupply.sol") $ do
    tok <- deployContract a1 "MyTokenM1SelfTransfer" [uint 100]
    t <- deployContract a1 "TokenSupplyTest" [address tok]
    nameAddress tok "token"
    nameAddress t "supplyTest"
    pure [tok, t]
  (targets, s) <- orFail r
  pure (fromSetup s targets defaultActors [])

-- | O banco (@Bank@ ou @VulnerableBank@), o atacante gerado da interface dele
-- e o contrato de teste com @invariant_solvent@
-- (@tests/pbt/BankSolvency.sol@). Os atores começam com ether.
bankSolvencyCampaign :: String -> IO Campaign
bankSolvencyCampaign bankName = do
  sp <- readProgram (fixtureDir <> "/BankSolvency.sol")
  atk <- orFail (attackerFor sp [bankName])
  let prog = addContracts sp [atk]
      atkName = attackerName sp
  (targets, s) <- orFail $ runSetup prog $ do
    markGenerated atkName
    mapM_ (\a -> fund a 1000000) defaultActors
    b <- deployContract a1 bankName []
    k <- deployContract a1 atkName [address b]
    t <- deployContract a1 "BankSolvencyTest" [address b]
    nameAddress b "bank"
    nameAddress k "attacker"
    nameAddress t "solvencyTest"
    pure [b, k, t]
  pure (fromSetup s targets defaultActors [])

-- | @tests/pbt/Average.sol@: uma @property_*@ com argumentos.
averageCampaign :: IO Campaign
averageCampaign = do
  r <- setupFile (fixtureDir <> "/Average.sol") $ do
    a <- deployContract a1 "Average" []
    nameAddress a "avg"
    pure [a]
  (targets, s) <- orFail r
  pure (fromSetup s targets defaultActors [])

-- | @tests/pbt/Auction.sol@: um @assert@ alcançável só no instante do fim.
auctionCampaign :: IO Campaign
auctionCampaign = do
  r <- setupFile (fixtureDir <> "/Auction.sol") $ do
    a <- deployContract a1 "Auction" [uint 1000]
    nameAddress a "auction"
    pure [a]
  (targets, s) <- orFail r
  pure (fromSetup s targets defaultActors [])

readProgram :: FilePath -> IO Sprogram
readProgram path = do
  src <- T.readFile path
  either (fail . T.unpack . renderDiagnostic path) pure (parseProgram path src)

-- | Um token M1 (de "SolPbt.Core.Examples") implantado com 100 tokens, com o
-- invariante Haskell "soma de balanceOf = totalSupply" e a forma Solidity
-- dele no mundo final (as chaves já escritas de @balanceOf@).
tokenCampaignS :: Scontract -> IO Campaign
tokenCampaignS src = do
  let name = case src of MkSContract n _ _ _ _ _ _ _ _ _ _ _ -> n
  (tok, s) <- orFail $ runSetup (programOf [src]) $ do
    tok <- deployContract a1 name [uint 100]
    nameAddress tok "token"
    pure tok
  let holds w = case (sumOfMapping tok "balanceOf" w, getter tok "totalSupply" [] w) of
        (Just t, Just (DVal (VInt v))) -> t == v
        _ -> False
      sol w =
        let keys = maybe [] (map fst) (mappingEntries tok "balanceOf" [] w)
            bal k = name <> "(token).balanceOf(" <> solAddress k <> ")"
        in (if null keys then "0" else foldr1 (\x y -> x <> " + " <> y) (map bal keys))
             <> " == " <> name <> "(token).totalSupply()"
  pure (fromSetup s [tok] defaultActors [invariantWithSolidity "soma de balanceOf = totalSupply" holds sol])

-- | @step()@ incrementa um contador e afirma que ele fica abaixo de 3;
-- @reset()@ e @noise(uint256)@ são distrações.
counter :: Scontract
counter = contract "Counter"
  [ stateVar Public uint256 "count" Nothing
  , stateVar Public uint256 "other" Nothing
  ]
  [ fun "step" [] [] Public Nonpayable
      [ st "count" +=: lit 1
      , assert (lt (st "count") (lit 3))
      ]
  , fun "reset" [] [] Public Nonpayable [st "count" =: lit 0]
  , fun "noise" [("x", uint256)] [] Public Nonpayable [st "other" +=: var "x"]
  ]
  Nothing

counterCampaignS :: IO Campaign
counterCampaignS = do
  (a, s) <- orFail $ runSetup (programOf [counter]) $ do
    a <- deployContract a1 "Counter" []
    nameAddress a "counter"
    pure a
  pure (fromSetup s [a] defaultActors [])

-- | Um lote de pagamentos com um bug: @paid@ só conta o primeiro pagamento.
batch :: Scontract
batch = contractT "Batch"
  [struct "Payment" [("to", addressT), ("amount", uintN 64)]] []
  [ stateVar Public (mapping addressT (uintN 64)) "balanceOf" Nothing
  , stateVar Public (uintN 64) "paid" Nothing
  ]
  [ fun "payBatch" [("ps", memory (dynArray (named "Payment")))] [] Public Nonpayable
      [ decl uint256 "i" (lit 0)
      , while (lt (var "i") (lengthE (var "ps")))
          [ st "balanceOf" ! field (var "ps" ! var "i") "to" +=: field (var "ps" ! var "i") "amount"
          , var "i" +=: lit 1
          ]
      , ifThen (gt (lengthE (var "ps")) (lit 0))
          [st "paid" +=: field (var "ps" ! lit 0) "amount"]
      ]
  ]
  Nothing

batchCampaignS :: IO Campaign
batchCampaignS = do
  (a, s) <- orFail $ runSetup (programOf [batch]) $ do
    a <- deployContract a1 "Batch" []
    nameAddress a "batch"
    pure a
  let holds v = case (sumOfMapping a "balanceOf" v, getter a "paid" [] v) of
        (Just t, Just (DVal (VInt p))) -> t == p
        _ -> False
      sol v =
        let keys = maybe [] (map fst) (mappingEntries a "balanceOf" [] v)
            bal k = "uint256(Batch(batch).balanceOf(" <> solAddress k <> "))"
        in (if null keys then "0" else foldr1 (\x y -> x <> " + " <> y) (map bal keys))
             <> " == Batch(batch).paid()"
  pure (fromSetup s [a] defaultActors [invariantWithSolidity "soma de balanceOf = paid" holds sol])

-- | O Crowdfund com um bug: @contribute@ devolve sem registrar uma
-- contribuição abaixo do mínimo, em vez de reverter, e o contrato fica com
-- o ether.
crowdfundSilent :: Scontract
crowdfundSilent = replaceContribute crowdfundSource
  where
    replaceContribute (MkSContract n ss es vs fs k evs ers ms i rv fb) =
      MkSContract n ss es vs (map silent fs) k evs ers ms i rv fb
    silent (MkSFun "contribute" ps rs vis m (_ : body) is) =
      MkSFun "contribute" ps rs vis m (ifThen (lt msgValue (var "MIN")) [ret (st "raised")] : body) is
    silent f = f

-- | O saldo do contrato é o valor da implantação mais o arrecadado. Os
-- atores começam com saldo; a forma Solidity do invariante lê os getters.
crowdfundCampaignS :: Scontract -> IO Campaign
crowdfundCampaignS src = do
  (a, s) <- orFail $ runSetup (programOf [src]) $ do
    mapM_ (\x -> fund x 1000000) defaultActors
    a <- deployContractWith 7 a1 "Crowdfund" [address a3, uint 100000, uint 1000]
    nameAddress a "fund"
    pure a
  let num f v = case query a1 a f [] v of Success [DVal (VInt z)] -> Just z; _ -> Nothing
      held = invariantWithSolidity "saldo = seed + raised"
        (\v -> Just (etherBalance a v) == ((+) <$> num "seed" v <*> num "raised" v))
        (const "fund.balance == Crowdfund(fund).seed() + Crowdfund(fund).raised()")
  pure (fromSetup s [a] defaultActors [held])

-- | Um cofrinho com @receive@: o total recebido não pode passar de 1000 wei
-- (um @assert@). Exercita os envios de ether das sequências.
piggyCampaign :: IO Campaign
piggyCampaign = do
  let piggy = withReceive
        [ st "total" +=: msgValue
        , assert (le (st "total") (lit 1000)) ]
        (contract "Piggy" [stateVar Public uint256 "total" Nothing]
          [fun "peek" [] [("", uint256)] Public View [ret (st "total")]] Nothing)
  (a, s) <- orFail $ runSetup (programOf [piggy]) $ do
    mapM_ (\x -> fund x 1000000) defaultActors
    a <- deployContract a1 "Piggy" []
    nameAddress a "piggy"
    pure a
  pure (fromSetup s [a] defaultActors [])
