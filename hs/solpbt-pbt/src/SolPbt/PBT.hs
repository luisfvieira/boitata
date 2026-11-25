-- | Motor de testes baseados em propriedades sobre sequências de transações
-- (F8, versão mínima do marco M1; ADR 0008).
--
-- Uma campanha parte de um mundo já preparado (contratos implantados) e gera
-- sequências aleatórias de chamadas às funções externas dos contratos alvo,
-- com remetentes tirados de um conjunto de atores. Depois de cada chamada,
-- confere:
--
-- * que a chamada não terminou com um @Panic@ proibido (por padrão, só
--   @0x01@, de @assert@);
-- * os invariantes da campanha, escritos em Haskell sobre o 'World'.
--
-- Na primeira falha, a sequência é reduzida ('SolPbt.PBT.Shrink') até um
-- contraexemplo mínimo. Toda execução passa pela API 'SolPbt.Core.World'.
module SolPbt.PBT
  ( -- * Campanhas
    Campaign (..)
  , campaign
  , Invariant (..)
  , invariant
  , sumOfMapping
    -- * Configuração
  , Config (..)
  , defaultConfig
    -- * Execução
  , check
  , checkWithSeed
    -- * Resultados
  , Failure (..)
  , Counterexample (..)
  , Report (..)
  , isPassed
  , renderReport
  , replay
    -- * Reexportações
  , module SolPbt.PBT.Call
  ) where

import Data.List (find, intercalate, nub)
import Data.Maybe (listToMaybe)
import SolPbt.Core.World
import SolPbt.PBT.Call
import SolPbt.PBT.Gen
import SolPbt.PBT.Shrink
import Test.QuickCheck (Gen, choose)
import Test.QuickCheck.Gen (unGen)
import Test.QuickCheck.Random (mkQCGen, newQCGen)

-- * Campanhas

-- | Uma propriedade do estado, conferida depois de cada chamada que teve
-- sucesso. (Chamadas revertidas não mudam o mundo, pelo teorema T5.)
data Invariant = Invariant
  { invariantName :: String
  , invariantHolds :: World -> Bool
  }

invariant :: String -> (World -> Bool) -> Invariant
invariant = Invariant

data Campaign = Campaign
  { campaignWorld :: World            -- ^ estado inicial de toda sequência
  , campaignTargets :: [Address]      -- ^ contratos cujas funções são chamadas
  , campaignActors :: [Address]       -- ^ remetentes; a ordem guia o shrinking
  , campaignInvariants :: [Invariant]
  , campaignLabels :: Labels          -- ^ nomes para os relatórios
  }

-- | Campanha com rótulos @ator1@, @ator2@, ... para os atores.
campaign :: World -> [Address] -> [Address] -> [Invariant] -> Campaign
campaign w targets actors invs =
  Campaign w targets actors invs [(a, "ator" <> show i) | (i, a) <- zip [1 :: Int ..] actors]

-- | Soma de todos os valores do mapeamento @s@ do contrato em @addr@, ou
-- 'Nothing' se @s@ não é um mapeamento de inteiros.
sumOfMapping :: Address -> String -> World -> Maybe Integer
sumOfMapping addr s w = do
  es <- mappingEntries addr s [] w
  sum <$> traverse asInt (map snd es)
  where
    asInt (DVal (VInt z)) = Just z
    asInt _ = Nothing

-- * Configuração

data Config = Config
  { cfgRuns :: Int              -- ^ número de sequências
  , cfgMaxLength :: Int         -- ^ chamadas por sequência (no máximo)
  , cfgSeed :: Maybe Int        -- ^ semente; 'Nothing' sorteia uma
  , cfgShrinkBudget :: Int      -- ^ execuções de candidatos durante o shrinking
  , cfgFailOnPanic :: [Integer] -- ^ códigos de @Panic@ que contam como falha
  , cfgDictionary :: [Integer]  -- ^ inteiros extras para os geradores
  , cfgCandidates :: Int        -- ^ sequências que falham reduzidas antes de escolher a menor
  }

defaultConfig :: Config
defaultConfig = Config
  { cfgRuns = 500
  , cfgMaxLength = 30
  , cfgSeed = Nothing
  , cfgShrinkBudget = 20000
  , cfgFailOnPanic = [0x01]
  , cfgDictionary = []
  , cfgCandidates = 8
  }

-- * Resultados

data Failure
  = InvariantBroken String   -- ^ nome do invariante
  | PanicRaised Integer      -- ^ código do @Panic@
  deriving (Eq, Show)

data Counterexample = Counterexample
  { cxFailure :: Failure
  , cxSteps :: [(Call, Outcome)]  -- ^ sequência reduzida; a última chamada falha
  , cxRun :: Int                  -- ^ sequência da campanha em que a falha apareceu
  , cxOriginalLength :: Int       -- ^ tamanho da primeira sequência que falhou
  , cxCandidates :: Int           -- ^ sequências que falharam e foram reduzidas
  }

data Report
  = Passed
      { reportSeed :: Int
      , reportRuns :: Int
      , reportCalls :: Int
      , reportReverted :: Int
      }
  | Failed
      { reportSeed :: Int
      , reportCounterexample :: Counterexample
      , reportLabels :: Labels
      }
  | SetupError String

isPassed :: Report -> Bool
isPassed Passed {} = True
isPassed _ = False

-- * Execução

check :: Config -> Campaign -> IO Report
check cfg c = do
  seed <- maybe randomSeed pure (cfgSeed cfg)
  pure (checkWithSeed seed cfg c)
  where
    randomSeed = (\g -> unGen (choose (0, maxBound)) g 0) <$> newQCGen

-- | Campanha determinística: a mesma semente dá o mesmo relatório.
checkWithSeed :: Int -> Config -> Campaign -> Report
checkWithSeed seed cfg c = case targetEntries (campaignWorld c) (campaignTargets c) of
  Left err -> SetupError err
  Right [] -> SetupError "os contratos alvo não têm funções externas"
  Right entries
    | null (campaignActors c) -> SetupError "a campanha precisa de pelo menos um ator"
    | Just f <- judgeWorld c (campaignWorld c) ->
        Failed seed (Counterexample f [] 0 0 0) (campaignLabels c)
    | otherwise ->
        case unGen (campaignLoop cfg c entries) (mkQCGen seed) 30 of
          Right (calls, reverted) -> Passed seed (cfgRuns cfg) calls reverted
          Left (run, f, candidates) ->
            let test xs = case replay c (cfgFailOnPanic cfg) xs of
                  (Just f', ys) | f' == f -> Just (map fst ys)
                  _ -> Nothing
                shrunk = map (fst . minimize actors (cfgShrinkBudget cfg) test) candidates
                best = minimumBy' (sequenceCost actors) shrunk
                (_, final) = replay c (cfgFailOnPanic cfg) best
                original = maybe 0 length (listToMaybe candidates)
            in Failed seed (Counterexample f final run original (length candidates))
                 (campaignLabels c)
  where
    actors = campaignActors c

-- | O primeiro mínimo (a lista nunca é vazia: há ao menos um candidato).
minimumBy' :: Ord b => (a -> b) -> [a] -> a
minimumBy' f = foldr1 (\x y -> if f y < f x then y else x)

-- | Gera e executa as sequências. 'Right' traz o total de chamadas e de
-- chamadas sem sucesso. Na primeira falha, continua gerando até juntar
-- 'cfgCandidates' sequências com a mesma falha (ou acabarem as sequências) e
-- devolve a sequência da primeira falha, a falha e os candidatos ao shrinking.
-- O tamanho máximo das sequências cresce de 1 até 'cfgMaxLength' na primeira
-- metade da campanha, como o @size@ do QuickCheck: falhas rasas aparecem
-- primeiro em sequências curtas.
campaignLoop
  :: Config -> Campaign -> [Entry] -> Gen (Either (Int, Failure, [[Call]]) (Int, Int))
campaignLoop cfg c entries = go 1 0 0
  where
    env0 = GenEnv (campaignActors c) (campaignTargets c)
      (nub (cfgDictionary cfg <> storageInts (campaignWorld c) (campaignTargets c)))
    ramp = max 1 (cfgRuns cfg `div` 2)
    maxLen run = max 1 (min (cfgMaxLength cfg) ((cfgMaxLength cfg * run) `div` ramp))
    genSequence run = do
      len <- choose (1, maxLen run)
      sequenceRun len env0 (campaignWorld c) []
    go run calls reverted
      | run > cfgRuns cfg = pure (Right (calls, reverted))
      | otherwise = do
          (steps, failure) <- genSequence run
          case failure of
            Just f -> do
              more <- collect f (run + 1) (cfgCandidates cfg - 1)
              pure (Left (run, f, map fst steps : more))
            Nothing ->
              go (run + 1) (calls + length steps)
                (reverted + length (filter (not . isSuccess . snd) steps))
    collect f run k
      | k <= 0 || run > cfgRuns cfg = pure []
      | otherwise = do
          (steps, failure) <- genSequence run
          if failure == Just f
            then (map fst steps :) <$> collect f (run + 1) (k - 1)
            else collect f (run + 1) k
    sequenceRun :: Int -> GenEnv -> World -> [(Call, Outcome)]
                -> Gen ([(Call, Outcome)], Maybe Failure)
    sequenceRun 0 _ _ acc = pure (reverse acc, Nothing)
    sequenceRun n env w acc = do
      call' <- genCall env entries
      let (o, w') = runTx (callTx call') w
          acc' = (call', o) : acc
      case judge c (cfgFailOnPanic cfg) o w' of
        Just f -> pure (reverse acc', Just f)
        Nothing -> sequenceRun (n - 1) (remember call' env) w' acc'

-- | Reexecuta uma sequência a partir do mundo inicial da campanha, parando na
-- primeira falha.
replay :: Campaign -> [Integer] -> [Call] -> (Maybe Failure, [(Call, Outcome)])
replay c panics = go (campaignWorld c) []
  where
    go _ acc [] = (Nothing, reverse acc)
    go w acc (x : xs) =
      let (o, w') = runTx (callTx x) w
          acc' = (x, o) : acc
      in case judge c panics o w' of
           Just f -> (Just f, reverse acc')
           Nothing -> go w' acc' xs

judge :: Campaign -> [Integer] -> Outcome -> World -> Maybe Failure
judge c panics o w = case o of
  Reverted (RevertPanic code) | code `elem` panics -> Just (PanicRaised code)
  Success _ -> judgeWorld c w
  _ -> Nothing

judgeWorld :: Campaign -> World -> Maybe Failure
judgeWorld c w =
  InvariantBroken . invariantName <$> find (\i -> not (invariantHolds i w)) (campaignInvariants c)

-- | Inteiros do estado inicial dos alvos (variáveis escalares e valores e
-- chaves de mapeamentos de um nível), para o dicionário dos geradores.
storageInts :: World -> [Address] -> [Integer]
storageInts w targets = nub
  [ z
  | a <- targets
  , Just n <- [codeAt a w]
  , Just ct <- [findContract n w]
  , (s, t) <- stateVariables ct
  , z <- valuesOf a s t
  , z /= 0 ]
  where
    valuesOf a s (TMapping _ _) =
      concat [[k, v] | Just es <- [mappingEntries a s [] w], (k, DVal (VInt v)) <- es]
    valuesOf a s _ = [z | Just (DVal (VInt z)) <- [readVar a s [] w]]

-- * Relatório

renderReport :: Report -> String
renderReport (SetupError e) = "solpbt: campanha inválida: " <> e
renderReport (Passed seed runs calls reverted) =
  "solpbt: OK — " <> show runs <> " sequências, " <> show calls <> " chamadas ("
  <> show (percent reverted calls) <> "% sem sucesso), semente " <> show seed
renderReport (Failed seed cx ls) = intercalate "\n" $
  [ "solpbt: FALHOU (semente " <> show seed <> ", sequência " <> show (cxRun cx) <> ")"
  , "  " <> renderFailure (cxFailure cx)
  , "  contraexemplo com " <> plural (length (cxSteps cx)) "chamada" <> shrinkNote <> ":"
  ]
  <> [ "    " <> show i <> ". " <> renderCall ls x <> "  ⇒ " <> renderOutcome o
     | (i, (x, o)) <- zip [1 :: Int ..] (cxSteps cx) ]
  where
    plural n w = show n <> " " <> w <> if n == 1 then "" else "s"
    shrinkNote
      | cxCandidates cx == 0 = " (o estado inicial já viola o invariante)"
      | otherwise = " (a primeira sequência que falhou tinha "
          <> plural (cxOriginalLength cx) "chamada" <> "; "
          <> plural (cxCandidates cx) "sequência" <> " reduzida" <> (if cxCandidates cx == 1 then "" else "s")
          <> ")"

renderFailure :: Failure -> String
renderFailure (InvariantBroken n) = "invariante quebrado: " <> n
renderFailure (PanicRaised code) = "chamada terminou em " <> renderOutcome (Reverted (RevertPanic code))

percent :: Int -> Int -> Int
percent _ 0 = 0
percent a b = (100 * a) `div` b
