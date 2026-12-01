-- | Motor de testes baseados em propriedades sobre sequências de transações
-- (F8; ADR 0008 e ADR 0023).
--
-- Uma campanha parte de um mundo já preparado (contratos implantados,
-- de preferência por um roteiro, 'SolPbt.PBT.Setup') e gera sequências
-- aleatórias de passos: chamadas às funções externas dos contratos alvo, com
-- remetentes tirados de um conjunto de atores, envios de ether a contratos
-- com @receive@/@fallback@ e mudanças do bloco. Depois de cada passo,
-- confere:
--
-- * que a chamada não terminou com um @Panic@ proibido (por padrão, só
--   @0x01@, de @assert@);
-- * os invariantes da campanha, escritos em Haskell sobre o 'World';
-- * as funções @invariant_*()@ dos alvos, que precisam devolver @true@ (ou,
--   sem retorno, como no Foundry, não reverter);
--
-- e as funções @property_*(...)@ dos alvos são chamadas como passos, com
-- argumentos gerados, e precisam devolver @true@ (um revert é uma
-- pré-condição não satisfeita).
--
-- Na primeira falha, a sequência é reduzida ('SolPbt.PBT.Shrink') até um
-- contraexemplo mínimo, que pode ser exportado como teste Foundry
-- ('SolPbt.PBT.Foundry'). Toda execução passa pela API 'SolPbt.Core.World'.
module SolPbt.PBT
  ( -- * Campanhas
    Campaign (..)
  , campaign
  , fromSetup
  , defaultActors
  , Invariant (..)
  , invariant
  , invariantWithSolidity
  , sumOfMapping
  , solAddress
    -- * Configuração
  , Config (..)
  , defaultConfig
    -- * Execução
  , check
  , checkWithSeed
  , randomSequence
    -- * Resultados
  , Failure (..)
  , Counterexample (..)
  , Report (..)
  , isPassed
  , renderReport
  , renderFailure
  , replay
  , finalWorld
    -- * Reexportações
  , module SolPbt.PBT.Call
  , module SolPbt.PBT.Setup
  ) where

import Data.List (find, intercalate, nub)
import Data.Maybe (listToMaybe)
import SolPbt.Core.World
import SolPbt.PBT.Call
import SolPbt.PBT.Gen
import SolPbt.PBT.Setup
import SolPbt.PBT.Shrink
import Test.QuickCheck (Gen, choose)
import Test.QuickCheck.Gen (unGen)
import Test.QuickCheck.Random (mkQCGen, newQCGen)

-- * Campanhas

-- | Uma propriedade do estado, conferida depois de cada passo que teve
-- sucesso. (Chamadas revertidas não mudam o mundo, pelo teorema T5.)
-- 'invariantSolidity' dá, para o mundo final de um contraexemplo, uma
-- expressão Solidity booleana com o mesmo sentido, que o teste Foundry
-- exportado confere; sem ela, o teste só reproduz a sequência.
data Invariant = Invariant
  { invariantName :: String
  , invariantHolds :: World -> Bool
  , invariantSolidity :: Maybe (World -> String)
  }

invariant :: String -> (World -> Bool) -> Invariant
invariant n h = Invariant n h Nothing

invariantWithSolidity :: String -> (World -> Bool) -> (World -> String) -> Invariant
invariantWithSolidity n h s = Invariant n h (Just s)

data Campaign = Campaign
  { campaignWorld :: World            -- ^ estado inicial de toda sequência
  , campaignTargets :: [Address]      -- ^ contratos cujas funções são chamadas
  , campaignActors :: [Address]       -- ^ remetentes; a ordem guia o shrinking
  , campaignInvariants :: [Invariant]
  , campaignLabels :: Labels          -- ^ nomes para os relatórios
  , campaignSetup :: Maybe Setup      -- ^ como o mundo inicial foi feito (para a exportação)
  }

-- | Os atores padrão, @0x10000@, @0x20000@ e @0x30000@ (os do Echidna): um
-- contrato de teste em Solidity pode citá-los.
defaultActors :: [Address]
defaultActors = [0x10000, 0x20000, 0x30000]

-- | Campanha com rótulos @ator1@, @ator2@, ... para os atores.
campaign :: World -> [Address] -> [Address] -> [Invariant] -> Campaign
campaign w targets actors invs =
  Campaign w targets actors invs [(a, "ator" <> show i) | (i, a) <- zip [1 :: Int ..] actors] Nothing

-- | Campanha a partir de um roteiro: o mundo preparado e os nomes dados no
-- roteiro (que têm precedência sobre os rótulos dos atores).
fromSetup :: Setup -> [Address] -> [Address] -> [Invariant] -> Campaign
fromSetup s targets actors invs =
  let c = campaign (setupWorld s) targets actors invs
  in c { campaignLabels = setupLabels s <> filter ((`notElem` map fst (setupLabels s)) . fst) (campaignLabels c)
       , campaignSetup = Just s }

-- | Soma de todos os valores do mapeamento @s@ do contrato em @addr@, ou
-- 'Nothing' se @s@ não é um mapeamento de inteiros.
sumOfMapping :: Address -> String -> World -> Maybe Integer
sumOfMapping addr s w = do
  es <- mappingEntries addr s [] w
  sum <$> traverse asInt (map snd es)
  where
    asInt (DVal (VInt z)) = Just z
    asInt _ = Nothing

-- | Um endereço como expressão Solidity: @address(uint160(0xa11ce))@. Um
-- literal hexadecimal de 40 dígitos seria lido como literal de endereço (com
-- checksum, e com 39 dígitos é rejeitado), então os endereços a partir de
-- 2^152 vão em decimal.
solAddress :: Address -> String
solAddress 0 = "address(0)"
solAddress a
  | a >= 2 ^ (152 :: Int) = "address(uint160(" <> show a <> "))"
  | otherwise = "address(uint160(" <> renderAddress a <> "))"

-- * Configuração

data Config = Config
  { cfgRuns :: Int              -- ^ número de sequências
  , cfgMaxLength :: Int         -- ^ passos por sequência (no máximo)
  , cfgSeed :: Maybe Int        -- ^ semente; 'Nothing' sorteia uma
  , cfgShrinkBudget :: Int      -- ^ execuções de candidatos durante o shrinking
  , cfgFailOnPanic :: [Integer] -- ^ códigos de @Panic@ que contam como falha
  , cfgDictionary :: [Integer]  -- ^ inteiros extras para os geradores
  , cfgCandidates :: Int        -- ^ sequências que falham reduzidas antes de escolher a menor
  , cfgBlockSteps :: Bool       -- ^ gerar mudanças do bloco (@warp@, @roll@, @prevrandao@)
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
  , cfgBlockSteps = True
  }

-- * Resultados

data Failure
  = InvariantBroken String   -- ^ invariante Haskell, pelo nome
  | SolidityInvariantBroken Address String String
    -- ^ @invariant_*@ que devolveu @false@ ou reverteu: endereço, contrato e função
  | PropertyFalsified String String
    -- ^ @property_*@ que devolveu @false@ no último passo: contrato e função
  | PanicRaised Integer      -- ^ código do @Panic@
  deriving (Eq, Show)

data Counterexample = Counterexample
  { cxFailure :: Failure
  , cxSteps :: [(Step, Outcome)]  -- ^ sequência reduzida; o último passo falha
  , cxRun :: Int                  -- ^ sequência da campanha em que a falha apareceu
  , cxOriginalLength :: Int       -- ^ tamanho da primeira sequência que falhou
  , cxCandidates :: Int           -- ^ sequências que falharam e foram reduzidas
  , cxCalls :: Int                -- ^ passos executados até a falha, contando a sequência que falhou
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

-- * Preparação

-- | O que a campanha confere e chama, calculado uma vez.
data Prepared = Prepared
  { pEntries :: [Entry]          -- ^ funções comuns e @property_*@ chamadas pelas sequências
  , pSolInvariants :: [Entry]    -- ^ @invariant_*@
  , pSends :: [SendTarget]
  }

prepare :: Campaign -> Either String Prepared
prepare c = do
  es <- targetEntries (campaignWorld c) (campaignTargets c)
  let invs = [e | e <- es, entryRole (entrySig e) == InvariantEntry]
      props = [e | e <- es, entryRole (entrySig e) == PropertyEntry]
      plain = [e | e <- es, entryRole (entrySig e) == PlainEntry]
      sends = sendTargets (campaignWorld c) (campaignTargets c)
      label e = entryContract e <> "." <> entryName (entrySig e)
      readOnly e = entryMutability (entrySig e) `elem` [View, Pure]
      boolRet e = entryReturns (entrySig e) == [TBool]
      boolOrNothing e = boolRet e || null (entryReturns (entrySig e))
  case [e | e <- invs, not (readOnly e && boolOrNothing e && null (entryParams (entrySig e)))] of
    e : _ -> Left (label e <> ": uma função invariant_* precisa ser view ou pure, sem parâmetros, "
                   <> "e devolver bool ou nada")
    [] -> pure ()
  case [e | e <- props, not (readOnly e && boolRet e)] of
    e : _ -> Left (label e <> ": uma função property_* precisa ser view ou pure e devolver bool")
    [] -> pure ()
  if null (campaignActors c) then Left "a campanha precisa de pelo menos um ator" else pure ()
  if null (plain <> props) && null sends
    then Left "os contratos alvo não têm funções externas"
    else pure ()
  pure (Prepared (plain <> props) invs sends)

-- * Execução

check :: Config -> Campaign -> IO Report
check cfg c = do
  seed <- maybe randomSeed pure (cfgSeed cfg)
  pure (checkWithSeed seed cfg c)
  where
    randomSeed = (\g -> unGen (choose (0, maxBound)) g 0) <$> newQCGen

-- | Campanha determinística: a mesma semente dá o mesmo relatório.
checkWithSeed :: Int -> Config -> Campaign -> Report
checkWithSeed seed cfg c = case prepare c of
  Left err -> SetupError err
  Right p
    | Just f <- judgeWorld c p (campaignWorld c) ->
        Failed seed (Counterexample f [] 0 0 0 0) (campaignLabels c)
    | otherwise ->
        case unGen (campaignLoop cfg c p) (mkQCGen seed) 30 of
          Right (calls, reverted) -> Passed seed (cfgRuns cfg) calls reverted
          Left (run, executed, f, candidates) ->
            let test xs = case replayWith c p (cfgFailOnPanic cfg) xs of
                  (Just f', ys) | f' == f -> Just (map fst ys)
                  _ -> Nothing
                shrunk = map (fst . minimize actors (cfgShrinkBudget cfg) test) candidates
                best = minimumBy' (sequenceCost actors) shrunk
                (_, final) = replayWith c p (cfgFailOnPanic cfg) best
                original = maybe 0 length (listToMaybe candidates)
            in Failed seed (Counterexample f final run original (length candidates) executed)
                 (campaignLabels c)
  where
    actors = campaignActors c

-- | O primeiro mínimo (a lista nunca é vazia: há ao menos um candidato).
minimumBy' :: Ord b => (a -> b) -> [a] -> a
minimumBy' f = foldr1 (\x y -> if f y < f x then y else x)

-- | Gera e executa as sequências. 'Right' traz o total de passos e de
-- passos sem sucesso. Na primeira falha, continua gerando até juntar
-- 'cfgCandidates' sequências com a mesma falha (ou acabarem as sequências) e
-- devolve a sequência da primeira falha, os passos executados até ela (com os
-- dela), a falha e os candidatos ao shrinking.
-- O tamanho máximo das sequências cresce de 1 até 'cfgMaxLength' na primeira
-- metade da campanha, como o @size@ do QuickCheck: falhas rasas aparecem
-- primeiro em sequências curtas.
campaignLoop
  :: Config -> Campaign -> Prepared -> Gen (Either (Int, Int, Failure, [[Step]]) (Int, Int))
campaignLoop cfg c p = go 1 0 0
  where
    env0 = genEnv cfg c p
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
              pure (Left (run, calls + length steps, f, map fst steps : more))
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
    sequenceRun :: Int -> GenEnv -> World -> [(Step, Outcome)]
                -> Gen ([(Step, Outcome)], Maybe Failure)
    sequenceRun 0 _ _ acc = pure (reverse acc, Nothing)
    sequenceRun n env w acc = do
      step <- genStep env (pEntries p)
      let (o, w') = runStep step w
          acc' = (step, o) : acc
      case judge c p (cfgFailOnPanic cfg) step o w' of
        Just f -> pure (reverse acc', Just f)
        Nothing -> sequenceRun (n - 1) (remember step env) w' acc'

genEnv :: Config -> Campaign -> Prepared -> GenEnv
genEnv cfg c p = GenEnv (campaignActors c) (campaignTargets c)
  (nub (cfgDictionary cfg <> storageInts (campaignWorld c) (campaignTargets c)))
  (pSends p) (cfgBlockSteps cfg)
  (maximum (0 : [etherBalance a (campaignWorld c) | a <- campaignActors c]))
  (storageStrings (campaignWorld c) (campaignTargets c))

-- | Uma sequência aleatória de @n@ passos a partir do mundo inicial da
-- campanha, com os mesmos geradores das campanhas, mas sem conferir
-- propriedades nem parar em falhas (teste diferencial, ADR 0024). Passos que
-- esgotam o fuel são descartados (não mudam o mundo), então a sequência pode
-- ter menos de @n@ passos.
randomSequence :: Config -> Campaign -> Int -> Gen (Either String [(Step, Outcome)])
randomSequence cfg c n = case prepare c of
  Left err -> pure (Left err)
  Right p -> Right <$> go n (genEnv cfg c p) (campaignWorld c) []
    where
      go 0 _ _ acc = pure (reverse acc)
      go k env w acc = do
        step <- genStep env (pEntries p)
        let (o, w') = runStep step w
        case o of
          OutOfFuel -> go (k - 1) env w acc
          _ -> go (k - 1) (remember step env) w' ((step, o) : acc)

-- | Reexecuta uma sequência a partir do mundo inicial da campanha, parando na
-- primeira falha.
replay :: Campaign -> [Integer] -> [Step] -> (Maybe Failure, [(Step, Outcome)])
replay c panics xs = case prepare c of
  Left _ -> (Nothing, [])
  Right p -> replayWith c p panics xs

-- | O mundo depois dos passos de um contraexemplo.
finalWorld :: Campaign -> Counterexample -> World
finalWorld c cx = foldl (\w (s, _) -> snd (runStep s w)) (campaignWorld c) (cxSteps cx)

replayWith :: Campaign -> Prepared -> [Integer] -> [Step] -> (Maybe Failure, [(Step, Outcome)])
replayWith c p panics = go (campaignWorld c) []
  where
    go _ acc [] = (Nothing, reverse acc)
    go w acc (x : xs) =
      let (o, w') = runStep x w
          acc' = (x, o) : acc
      in case judge c p panics x o w' of
           Just f -> (Just f, reverse acc')
           Nothing -> go w' acc' xs

judge :: Campaign -> Prepared -> [Integer] -> Step -> Outcome -> World -> Maybe Failure
judge c p panics step o w = case o of
  Reverted (RevertPanic code) | code `elem` panics -> Just (PanicRaised code)
  Success rs
    | Just call' <- stepCall step
    , entryRole (entrySig (callEntry call')) == PropertyEntry ->
        if rs == [DVal (VBool False)]
          then Just (PropertyFalsified (entryContract (callEntry call')) (callEntryName call'))
          else Nothing
    | otherwise -> judgeWorld c p w
  _ -> Nothing

judgeWorld :: Campaign -> Prepared -> World -> Maybe Failure
judgeWorld c p w =
  case find (\i -> not (invariantHolds i w)) (campaignInvariants c) of
    Just i -> Just (InvariantBroken (invariantName i))
    Nothing -> case find broken (pSolInvariants p) of
      Just e -> Just (SolidityInvariantBroken (entryAddress e) (entryContract e) (entryName (entrySig e)))
      Nothing -> Nothing
  where
    observer = case campaignActors c of
      a : _ -> a
      [] -> 0
    -- uma invariant_* sem retorno (como no Foundry) só falha revertendo
    broken e = case query observer (entryAddress e) (entryName (entrySig e)) [] w of
      Success [] -> not (null (entryReturns (entrySig e)))
      o -> o /= Success [DVal (VBool True)]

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

-- | Strings do estado inicial dos alvos (variáveis @string@), para o
-- dicionário dos geradores (ADR 0031).
storageStrings :: World -> [Address] -> [String]
storageStrings w targets = nub
  [ x
  | a <- targets
  , Just n <- [codeAt a w]
  , Just ct <- [findContract n w]
  , (s, TString) <- stateVariables ct
  , Just (DVal (VStr x)) <- [readVar a s [] w]
  , not (null x) ]

-- * Relatório

renderReport :: Report -> String
renderReport (SetupError e) = "solpbt: campanha inválida: " <> e
renderReport (Passed seed runs calls reverted) =
  "solpbt: OK — " <> show runs <> " sequências, " <> show calls <> " passos ("
  <> show (percent reverted calls) <> "% sem sucesso), semente " <> show seed
renderReport (Failed seed cx ls) = intercalate "\n" $
  [ "solpbt: FALHOU (semente " <> show seed <> ", sequência " <> show (cxRun cx) <> ")"
  , "  " <> renderFailure (cxFailure cx)
  , "  contraexemplo com " <> plural (length (cxSteps cx)) "passo" <> shrinkNote <> ":"
  ]
  <> [ "    " <> show i <> ". " <> renderStep ls x <> "  ⇒ " <> renderOutcome o
     | (i, (x, o)) <- zip [1 :: Int ..] (cxSteps cx) ]
  where
    plural n w = show n <> " " <> w <> if n == 1 then "" else "s"
    shrinkNote
      | cxCandidates cx == 0 = " (o estado inicial já viola o invariante)"
      | otherwise = " (a primeira sequência que falhou tinha "
          <> plural (cxOriginalLength cx) "passo" <> "; "
          <> plural (cxCandidates cx) "sequência" <> " reduzida" <> (if cxCandidates cx == 1 then "" else "s")
          <> ")"

renderFailure :: Failure -> String
renderFailure (InvariantBroken n) = "invariante quebrado: " <> n
renderFailure (SolidityInvariantBroken _ c f) = "invariante quebrado: " <> c <> "." <> f <> "()"
renderFailure (PropertyFalsified c f) = "propriedade falsa: " <> c <> "." <> f
renderFailure (PanicRaised code) = "chamada terminou em " <> renderOutcome (Reverted (RevertPanic code))

percent :: Int -> Int -> Int
percent _ 0 = 0
percent a b = (100 * a) `div` b
