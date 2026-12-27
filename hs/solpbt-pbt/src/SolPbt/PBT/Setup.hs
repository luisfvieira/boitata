{-# LANGUAGE DerivingStrategies #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}

-- | O preparo de uma campanha como um roteiro (ADR 0023): implantações,
-- saldos iniciais, chamadas e mudanças do bloco, executados pela API
-- 'SolPbt.Core.World' e registrados, para que o contraexemplo exportado
-- como teste Foundry ('SolPbt.PBT.Foundry') refaça o mesmo mundo inicial.
--
-- @
-- runSetup bankSource $ do
--   mapM_ (\\a -> fund a 1000000) actors
--   b <- deployContract alice \"Bank\" []
--   nameAddress b \"bank\"
--   pure b
-- @
module SolPbt.PBT.Setup
  ( -- * Roteiro
    Setup (..)
  , SetupStep (..)
  , SetupM
  , runSetup
  , runSetupFrom
  , addContracts
  , setupFile
    -- * Passos do roteiro
  , deployContract
  , deployContractWith
  , fund
  , setupCall
  , setupCallWith
  , setupSend
  , setupWarp
  , setupRoll
  , setupPrevrandao
  , nameAddress
  , markGenerated
  , currentWorld
  , liftSetup
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, get, modify', put, runStateT)
import qualified Data.Text.IO as T
import SolPbt.Core.Interp (Sprogram, addContracts)
import SolPbt.Core.World
import SolPbt.PBT.Call (Labels)
import SolPbt.Syntax (parseProgram, renderDiagnostic)
import qualified Data.Text as T

-- | Um passo do roteiro. Os endereços e o bloco são absolutos.
data SetupStep
  = SetupBlock Integer Integer Integer
    -- ^ @block.timestamp@, @block.number@ e @block.prevrandao@
  | SetupDeal Address Integer                          -- ^ saldo inicial (o @vm.deal@ do Foundry)
  | SetupDeploy Address Address String [Dval] Integer
    -- ^ remetente, endereço, contrato, argumentos do construtor e valor
  | SetupCall Address Address String [Dval] Integer
    -- ^ remetente, destino, função, argumentos e valor; precisa ter sucesso
  | SetupSend Address Address Integer                  -- ^ envio de ether (dados vazios)
  deriving (Eq, Show)

-- | O resultado do roteiro: o programa (forma concreta), o mundo preparado e
-- os passos que o produzem a partir do mundo vazio.
data Setup = Setup
  { setupProgram :: Sprogram
  , setupWorld :: World
  , setupSteps :: [SetupStep]
  , setupLabels :: Labels           -- ^ nomes de endereços, para relatórios e testes exportados
  , setupGenerated :: [String]      -- ^ contratos gerados (o atacante), impressos no teste exportado
  }

newtype SetupM a = SetupM (StateT Setup (Either String) a)
  deriving newtype (Functor, Applicative, Monad)

-- | Cria o mundo do programa (elaboração e type checker extraídos) e executa
-- o roteiro. 'Left' se o programa é rejeitado ou um passo falha.
runSetup :: Sprogram -> SetupM a -> Either String (a, Setup)
runSetup sp m = do
  w <- either (Left . renderTypeError) Right (newWorldFromSource sp)
  runSetupFrom sp w m

-- | Como 'runSetup', com o mundo vazio do programa já criado
-- ('newWorldFromSource'): refazer um roteiro com outros argumentos não
-- elabora o programa de novo.
runSetupFrom :: Sprogram -> World -> SetupM a -> Either String (a, Setup)
runSetupFrom sp w (SetupM m) = do
  let (t, n, r) = blockInfo w
  (a, s) <- runStateT m (Setup sp w [SetupBlock t n r] [] [])
  pure (a, s {setupSteps = reverse (setupSteps s)})

-- | Lê um arquivo MiniSol com o parser (F7, ADR 0022) e executa o roteiro.
setupFile :: FilePath -> SetupM a -> IO (Either String (a, Setup))
setupFile path m = do
  src <- T.readFile path
  pure $ case parseProgram path src of
    Left d -> Left (T.unpack (renderDiagnostic path d))
    Right sp -> runSetup sp m

liftSetup :: Either String a -> SetupM a
liftSetup = SetupM . lift

currentWorld :: SetupM World
currentWorld = SetupM (setupWorld <$> get)

record :: SetupStep -> World -> SetupM ()
record step w = SetupM (modify' (\s -> s {setupWorld = w, setupSteps = step : setupSteps s}))

-- | Implanta o contrato no próximo endereço livre, sem valor.
deployContract :: Address -> String -> [Dval] -> SetupM Address
deployContract = deployContractWith 0

deployContractWith :: Integer -> Address -> String -> [Dval] -> SetupM Address
deployContractWith v from c args = do
  w <- currentWorld
  case deployWith v from c args w of
    (Success [], addr, w') -> record (SetupDeploy from addr c args v) w' >> pure addr
    (o, _, _) -> liftSetup (Left ("implantação de " <> c <> " falhou: " <> renderOutcome o))

-- | Define o saldo inicial de uma conta.
fund :: Address -> Integer -> SetupM ()
fund a n = do
  w <- currentWorld
  record (SetupDeal a n) (deal a n w)

setupCall :: Address -> Address -> String -> [Dval] -> SetupM [Dval]
setupCall = setupCallWith 0

-- | Uma chamada do preparo; precisa ter sucesso.
setupCallWith :: Integer -> Address -> Address -> String -> [Dval] -> SetupM [Dval]
setupCallWith v from to f args = do
  w <- currentWorld
  case callWith v from to f args w of
    (Success rs, w') -> record (SetupCall from to f args v) w' >> pure rs
    (o, _) -> liftSetup (Left ("chamada " <> f <> " do preparo falhou: " <> renderOutcome o))

setupSend :: Address -> Address -> Integer -> SetupM ()
setupSend from to v = do
  w <- currentWorld
  case send v from to w of
    (Success _, w') -> record (SetupSend from to v) w'
    (o, _) -> liftSetup (Left ("envio do preparo falhou: " <> renderOutcome o))

setBlockStep :: (World -> World) -> SetupM ()
setBlockStep f = do
  w <- currentWorld
  let w' = f w
      (t, n, r) = blockInfo w'
  record (SetupBlock t n r) w'

-- | Define @block.timestamp@ (absoluto).
setupWarp :: Integer -> SetupM ()
setupWarp t = setBlockStep (warp t)

setupRoll :: Integer -> SetupM ()
setupRoll n = setBlockStep (roll n)

setupPrevrandao :: Integer -> SetupM ()
setupPrevrandao r = setBlockStep (setPrevrandao r)

-- | Dá um nome a um endereço (um identificador Solidity: o teste exportado
-- declara uma constante com ele).
nameAddress :: Address -> String -> SetupM ()
nameAddress a n = SetupM (modify' (\s -> s {setupLabels = (a, n) : filter ((/= a) . fst) (setupLabels s)}))

-- | Marca um contrato do programa como gerado (o atacante): o teste
-- exportado o imprime, em vez de importá-lo.
markGenerated :: String -> SetupM ()
markGenerated c = SetupM $ do
  s <- get
  put s {setupGenerated = setupGenerated s <> [c]}
