-- | Casos do teste diferencial (F9, ADR 0024).
--
-- Um caso é um programa MiniSol implantado por um roteiro e uma sequência
-- aleatória de passos (os geradores do motor PBT), executada no
-- interpretador extraído e exportada como teste Foundry estrito
-- ('exportReplay'): cada passo compara o sucesso, os dados de retorno ou de
-- revert e os logs com os do interpretador, e o teste termina conferindo os
-- saldos e os getters. O teste passa se o EVM concorda com o interpretador.
--
-- Os programas vêm de duas fontes:
--
-- * 'generatedCase': um contrato aleatório da EDSL ("SolPbt.EDSL.Gen"),
--   implantado duas vezes, para que as chamadas de baixo nível de uma
--   instância alcancem o @fallback@ da outra;
-- * 'exampleCase': um arquivo de @examples/@ lido pelo parser, com cada
--   contrato implantado com argumentos aleatórios do construtor e o atacante
--   gerado ('attackerFor') dos contratos implantados, o que traz ether,
--   @payable@, @receive@ e reentrância.
module SolPbt.DiffTest
  ( Case (..)
  , generatedCase
  , exampleCase
  , caseConfig
  , caseFuel
  , caseActors
  ) where

import Control.Monad (foldM)
import Data.Char (isAlphaNum)
import SolPbt.Core.Interp (Scontract (..), Sprogram, contractsOf)
import SolPbt.Core.World
import SolPbt.EDSL.Gen (genProgram)
import SolPbt.PBT
import SolPbt.PBT.Attacker (attackerFor, attackerName)
import SolPbt.PBT.Foundry
import SolPbt.PBT.Gen (GenEnv (..), genValue)
import Test.QuickCheck (Gen, choose, resize)

-- | Um caso pronto: o nome do contrato de teste, a origem (para os
-- relatórios), o número de passos e o texto do teste Foundry.
data Case = Case
  { caseName :: String
  , caseOrigin :: String
  , caseSteps :: Int
  , caseTest :: String
  }

-- | Os atores das sequências (os padrão do motor).
caseActors :: [Address]
caseActors = defaultActors

-- | O fuel das sequências. Menor que o padrão, para que laços longos e
-- recursões sem fim terminem cedo; os passos que o esgotam são descartados
-- ('randomSequence').
caseFuel :: Integer
caseFuel = 20000

caseConfig :: Config
caseConfig = defaultConfig

-- | Quem implanta o atacante.
deployer :: Address
deployer = case caseActors of
  a : _ -> a
  [] -> 0

-- | Saldo inicial de cada ator.
actorFunds :: Integer
actorFunds = 10 ^ (20 :: Int)

contractNames :: Sprogram -> [String]
contractNames sp = [n | MkSContract n _ _ _ _ _ _ _ _ iface _ _ <- contractsOf sp, not iface]

-- | Um contrato aleatório da EDSL, implantado duas vezes por atores
-- diferentes, com uma sequência de até @n@ passos.
generatedCase :: String -> Int -> Gen (Either String Case)
generatedCase name n = do
  ep <- resize 30 genProgram
  case ep of
    Left err -> pure (Left ("montagem: " <> err))
    Right sp -> case contractNames sp of
      [cn] -> do
        let setup = do
              mapM_ (`fund` actorFunds) caseActors
              x <- deployContract (caseActors !! 0) cn []
              y <- deployContract (caseActors !! 1) cn []
              nameAddress x "c1"
              nameAddress y "c2"
              pure [x, y]
        case runSetup sp setup of
          Left err -> pure (Left err)
          Right (targets, s) -> sequenceCase name ("programa gerado " <> name) s targets n
      _ -> pure (Left "o programa gerado não tem exatamente um contrato")

-- | Um programa de @examples/@: cada contrato implantado com argumentos
-- aleatórios do construtor (até 20 tentativas; um contrato que não se
-- implanta fica de fora), o atacante gerado dos implantados e uma sequência
-- de até @n@ passos.
exampleCase :: String -> String -> Sprogram -> Int -> Gen (Either String Case)
exampleCase name origin sp0 n = do
  let atkName = attackerName sp0
  -- Primeiro descobre que contratos se implantam, num mundo sem o atacante.
  case runSetup sp0 (mapM_ (`fund` actorFunds) caseActors) of
    Left err -> pure (Left err)
    Right ((), s0) -> do
      (deployed, _) <- foldM tryDeploy ([], setupWorld s0) (contractNames sp0)
      let names = [cn | (cn, _, _, _, _) <- deployed]
          (sp, atk) = case attackerFor sp0 names of
            Right a | not (null names) -> (addContracts sp0 [a], True)
            _ -> (sp0, False)
          setup = do
            mapM_ (`fund` actorFunds) caseActors
            addrs <- mapM (\(cn, from, args, v, _) -> do
                             a <- deployContractWith v from cn args
                             nameAddress a (label cn)
                             pure a) deployed
            extra <- if atk
              then do
                markGenerated atkName
                k <- deployContract deployer atkName (map address addrs)
                nameAddress k "attacker"
                pure [k]
              else pure []
            pure (addrs <> extra)
      case runSetup sp setup of
        Left err -> pure (Left err)
        Right (targets, s)
          | null targets -> pure (Left "nenhum contrato se implantou")
          | otherwise -> sequenceCase name origin s targets n
  where
    label cn = "c_" <> filter (\ch -> isAlphaNum ch || ch == '_') cn
    -- Implanta @cn@ no mundo de descoberta, com os mesmos passos que o
    -- roteiro refaz depois (então os endereços coincidem).
    tryDeploy (acc, w) cn = case findContract cn w of
      Nothing -> pure (acc, w)
      Just ct -> attempt (20 :: Int)
        where
          env = GenEnv caseActors [a | (_, _, _, _, a) <- acc] [] [] False actorFunds []
          attempt 0 = pure (acc, w)
          attempt k = do
            args <- traverse (genValue env) (constructorParams ct)
            v <- if constructorPayable ct then choose (0, 1000) else pure 0
            i <- choose (0, length caseActors - 1)
            let from = caseActors !! i
            case deployWith v from cn args w of
              (Success [], a, w') -> pure (acc <> [(cn, from, args, v, a)], w')
              _ -> attempt (k - 1)

-- | Gera a sequência e exporta o teste.
sequenceCase :: String -> String -> Setup -> [Address] -> Int -> Gen (Either String Case)
sequenceCase name origin s targets n = do
  let c0 = fromSetup s targets caseActors []
      c = c0 {campaignWorld = withFuel caseFuel (campaignWorld c0)}
  r <- randomSequence caseConfig c n
  pure $ do
    steps <- r
    txt <- exportReplay (ExportConfig InlineProgram name True) c (map fst steps)
    pure (Case name origin (length steps) txt)
