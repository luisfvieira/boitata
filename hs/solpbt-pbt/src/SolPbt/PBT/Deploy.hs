-- | A implantação sem roteiro (F10, ADR 0025): as campanhas de um arquivo
-- MiniSol, montadas pela convenção da CLI.
--
-- * __Raízes.__ Cada contrato de teste (um contrato com funções
--   @invariant_*@ ou @property_*@) é a raiz de uma campanha. Num arquivo sem
--   contratos de teste, as raízes são os contratos de que nenhum construtor
--   depende.
--
-- * __Dependências.__ Como o MiniSol não cria contratos a partir de
--   contratos, um contrato de teste recebe os contratos que observa pelo
--   construtor. Um parâmetro de tipo contrato @C@ é uma instância de @C@ (uma
--   por tipo em cada campanha, implantada antes). Um parâmetro de tipo
--   interface @I@ é uma instância de um contrato do arquivo que tem todas as
--   funções de @I@ (pela assinatura canônica); com vários candidatos, a raiz
--   dá uma campanha para cada escolha, como @Teste[IBank=VulnerableBank]@.
--
-- * __Valores.__ Os demais parâmetros vêm da configuração do contrato
--   ('ccArgs': configuração da CLI ou NatSpec), ou são gerados a partir da
--   semente, com os geradores do motor; se a implantação reverte, são
--   gerados de novo, até 'dcAttempts' vezes. Com 'dcVaryArgs', cada
--   sequência da campanha parte de uma implantação com argumentos próprios
--   (ADR 0040).
--
-- * __Contas.__ O primeiro ator implanta tudo, os atores começam com
--   'dcActorBalance' wei e, com 'dcAttacker', um atacante gerado
--   ('SolPbt.PBT.Attacker') observa os contratos implantados que não são de
--   teste.
--
-- Tudo passa pelo roteiro ('SolPbt.PBT.Setup'), que a exportação para o
-- Foundry refaz.
module SolPbt.PBT.Deploy
  ( -- * Configuração
    DeployConfig (..)
  , defaultDeployConfig
  , ContractConfig (..)
  , defaultContractConfig
    -- * Campanhas
  , AutoCampaign (..)
  , Deployed (..)
  , autoCampaigns
  , deployedWith
  , isTestContract
  , contractLabel
  ) where

import Control.Monad (foldM, forM, forM_, unless, when)
import Data.Char (toLower)
import Data.List (intercalate, nub)
import Data.Maybe (fromMaybe, isNothing)
import SolPbt.Core.Interp (Scontract (..), Sctor_decl (..), Sprogram, contractsOf, xtableOf)
import SolPbt.Core.World
import SolPbt.PBT
import SolPbt.PBT.Abi (canonicalType)
import SolPbt.PBT.Attacker (attackerFor, attackerFunctions, attackerName)
import SolPbt.PBT.Gen (GenEnv (..), genValue, intEdges, uintEdges)
import SolPbt.PBT.Literal
import SolPbt.PBT.Shrink (shrinkValue)
import Test.QuickCheck (Gen, choose, elements, frequency, vectorOf)
import Test.QuickCheck.Gen (unGen)
import Test.QuickCheck.Random (mkQCGen)

-- | Como implantar um contrato.
data ContractConfig = ContractConfig
  { ccArgs :: Maybe String    -- ^ argumentos do construtor ('SolPbt.PBT.Literal')
  , ccValue :: Maybe Integer  -- ^ wei enviados ao construtor
  , ccSkip :: Bool            -- ^ não implantar
  }
  deriving (Eq, Show)

defaultContractConfig :: ContractConfig
defaultContractConfig = ContractConfig Nothing Nothing False

data DeployConfig = DeployConfig
  { dcActors :: [Address]
  , dcActorBalance :: Integer
  , dcAttacker :: Bool
  , dcContracts :: [(String, ContractConfig)]
  , dcSeed :: Int                   -- ^ semente dos argumentos gerados
  , dcDictionary :: [Integer]       -- ^ inteiros extras para os argumentos gerados
  , dcAttempts :: Int               -- ^ tentativas de implantação com argumentos gerados
  , dcMaxPlans :: Int               -- ^ campanhas por raiz (escolhas de interfaces)
  , dcVaryArgs :: Bool              -- ^ argumentos gerados novos a cada sequência
  }

defaultDeployConfig :: DeployConfig
defaultDeployConfig = DeployConfig
  { dcActors = defaultActors
  , dcActorBalance = 100 * 10 ^ (18 :: Int)
  , dcAttacker = True
  , dcContracts = []
  , dcSeed = 0
  , dcDictionary = []
  , dcAttempts = 20
  , dcMaxPlans = 16
  , dcVaryArgs = True
  }

-- | Um contrato implantado pelo roteiro.
data Deployed = Deployed
  { depContract :: String
  , depAddress :: Address
  , depParams :: [(String, Ty)]  -- ^ nomes e tipos dos parâmetros do construtor
  , depArgs :: [Dval]
  , depValue :: Integer
  , depGenerated :: [Bool]       -- ^ quais argumentos foram gerados
  }

-- | Uma campanha da convenção: o nome (a raiz e as escolhas de interfaces) e
-- a campanha com os contratos implantados, ou o erro da implantação.
data AutoCampaign = AutoCampaign
  { acName :: String
  , acRoot :: String
  , acResult :: Either String (Campaign, [Deployed])
  }

-- | Um contrato com funções @invariant_*@ ou @property_*@.
isTestContract :: Contract -> Bool
isTestContract ct = any ((/= PlainEntry) . entryRole) (externalInterface ct)

-- | O rótulo de um contrato implantado: o nome com a inicial minúscula.
contractLabel :: String -> String
contractLabel [] = []
contractLabel (c : cs) = toLower c : cs

data Info = Info
  { iWorld :: World
  , iProgram :: Sprogram
  , iConcrete :: [String]                 -- ^ contratos implantáveis, na ordem do arquivo
  , iSkipped :: [String]
  , iInterfaces :: [(String, [String])]   -- ^ interface e assinaturas canônicas
  , iTests :: [String]
  , iArgs :: [(String, [Lit])]            -- ^ argumentos configurados, já lidos
  }

-- | As campanhas de um programa. 'Left' se o programa é rejeitado, se a
-- configuração cita um contrato que ele não tem ou se não há o que implantar.
autoCampaigns :: DeployConfig -> Sprogram -> Either String [AutoCampaign]
autoCampaigns cfg sp = do
  w <- either (Left . renderTypeError) Right (newWorldFromSource sp)
  let contracts = [n | MkSContract n _ _ _ _ _ _ _ _ False _ _ <- contractsOf sp]
      -- As assinaturas das interfaces, com os tipos resolvidos pela elaboração
      -- (structs e enums de interfaces, F13c).
      ifaces = [ (n, [ f <> "(" <> intercalate "," (map (fromMaybe "?" . canonicalType) ps) <> ")"
                     | (f, ((ps, _), _)) <- fromMaybe [] (lookup n (xtableOf sp)) ])
               | MkSContract n _ _ _ _ _ _ _ _ True _ _ <- contractsOf sp ]
      cc c = fromMaybe defaultContractConfig (lookup c (dcContracts cfg))
      skipped = [c | c <- contracts, ccSkip (cc c)]
      concrete = [c | c <- contracts, c `notElem` skipped]
  forM_ (dcContracts cfg) $ \(c, _) ->
    unless (c `elem` contracts) $ Left ("the configuration names contract " <> c <> ", which is not in the file")
  when (null (dcActors cfg)) $ Left "the campaign needs at least one actor"
  args <- forM concrete $ \c -> case ccArgs (cc c) of
    Nothing -> Right (c, [])
    Just s -> either (\e -> Left (c <> ": " <> e)) (\ls -> Right (c, ls)) (parseLits s)
  let tests = [c | c <- concrete, Just ct <- [findContract c w], isTestContract ct]
      info = Info w sp concrete skipped ifaces tests [(c, ls) | (c, ls) <- args, isJust' (ccArgs (cc c))]
      isJust' = not . isNothing
      referenced = nub [d | c <- concrete, d <- candidatesOf info c]
      roots
        | not (null tests) = tests
        | otherwise = [c | c <- concrete, c `notElem` referenced]
  when (null concrete) $ Left "the file has no contracts to deploy"
  when (null roots) $ Left "no root contract: the constructor dependencies form cycles"
  pure (concatMap (campaignsOf cfg info) roots)

-- | Assinaturas canônicas das funções externas (e getters) de um contrato.
contractSigs :: World -> String -> [String]
contractSigs w c = case findContract c w of
  Nothing -> []
  Just ct -> [ entryName s <> "(" <> intercalate "," cs <> ")"
             | s <- externalInterface ct, Just cs <- [traverse canonicalType (entryParams s)] ]

-- | Os contratos que implementam uma interface.
implementers :: Info -> String -> [String]
implementers info i = case lookup i (iInterfaces info) of
  Nothing -> []
  Just sigs -> [c | c <- iConcrete info, let have = contractSigs (iWorld info) c, all (`elem` have) sigs]

-- | Parâmetros do construtor (nome e tipo), da forma concreta e da anotada.
ctorParams :: Info -> String -> [(String, Ty)]
ctorParams info c =
  let names = case [k | MkSContract n _ _ _ _ k _ _ _ _ _ _ <- contractsOf (iProgram info), n == c] of
        Just (MkSCtor ps _ _ _) : _ -> map fst ps
        _ -> []
      tys = maybe [] constructorParams (findContract c (iWorld info))
  in zip (names <> ["p" <> show i | i <- [length names ..]]) tys

-- | O argumento configurado de cada parâmetro ('LDefault' sem configuração).
configured :: Info -> String -> [Lit]
configured info c = case lookup c (iArgs info) of
  Just ls -> ls
  Nothing -> map (const LDefault) (ctorParams info c)

-- | A dependência de um parâmetro: um contrato pelo nome no argumento
-- configurado, o tipo contrato, ou a interface a escolher.
data Dep = DepContract String | DepInterface String

paramDeps :: Info -> String -> [Dep]
paramDeps info c =
  [ d
  | ((_, t), l) <- zip (ctorParams info c) (configured info c <> repeat LDefault)
  , Just d <- [depOf t l] ]
  where
    depOf t l = case (contractTy t, l) of
      (Just _, LName n) | n `elem` iConcrete info || n `elem` iSkipped info -> Just (DepContract n)
      (Just n, LDefault)
        | n `elem` map fst (iInterfaces info) -> Just (DepInterface n)
        | otherwise -> Just (DepContract n)
      _ -> Nothing

contractTy :: Ty -> Maybe String
contractTy (TContract n) = Just n
contractTy (TMem t) = contractTy t
contractTy _ = Nothing

-- | Os contratos de que um construtor pode depender.
candidatesOf :: Info -> String -> [String]
candidatesOf info c = concat
  [ case d of
      DepContract n -> [n]
      DepInterface i -> filter (/= c) (implementers info i)
  | d <- paramDeps info c ]

type Choices = [(String, String)]   -- ^ interface e o contrato escolhido

-- | Os planos de uma raiz: as escolhas de interfaces e a ordem de
-- implantação (dependências primeiro).
plansOf :: Info -> String -> Either String [(Choices, [String])]
plansOf info root = visit [] root ([], [])
  where
    visit path c st@(_, order)
      | c `elem` order = Right [st]
      | c `elem` path = Left ("cycle in the constructor dependencies: "
                               <> intercalate " -> " (reverse (c : path)))
      | c `elem` iSkipped info = Left (c <> " is a dependency of " <> headOr "?" path
                                        <> ", but the configuration excludes it (skip)")
      | otherwise = do
          sts <- foldM (\acc d -> concat <$> traverse (step d) acc) [st] (paramDeps info c)
          pure [(ch, o <> [c]) | (ch, o) <- sts]
      where
        path' = c : path
        step (DepContract n) s = visit path' n s
        step (DepInterface i) s@(ch, o) = case lookup i ch of
          Just impl -> visit path' impl s
          Nothing -> case filter (`notElem` path') (implementers info i) of
            [] -> Left ("no contract in the file implements the interface " <> i
                         <> ", a constructor parameter of " <> c)
            is -> concat <$> traverse (\impl -> visit path' impl (ch <> [(i, impl)], o)) is
    headOr d xs = case xs of
      x : _ -> x
      [] -> d

campaignsOf :: DeployConfig -> Info -> String -> [AutoCampaign]
campaignsOf cfg info root = case plansOf info root of
  Left e -> [AutoCampaign root root (Left e)]
  Right ps
    | length ps > dcMaxPlans cfg ->
        [AutoCampaign root root (Left (show (length ps) <> " combinations of interface implementations "
                                       <> "(the maximum is " <> show (dcMaxPlans cfg) <> "); choose the contracts "
                                       <> "in the constructor arguments"))]
    | otherwise ->
        [ AutoCampaign (planName ch) root (buildCampaign cfg info i ch order)
        | (i, (ch, order)) <- zip [0 ..] ps ]
  where
    planName [] = root
    planName ch = root <> "[" <> intercalate "," [i <> "=" <> c | (i, c) <- ch] <> "]"

buildCampaign :: DeployConfig -> Info -> Int -> Choices -> [String] -> Either String (Campaign, [Deployed])
buildCampaign cfg info planIx choices order = do
  let w = iWorld info
      sp = iProgram info
      actors = dcActors cfg
      deployer = case actors of
        a : _ -> a
        [] -> 0
      atkTargets =
        [ c | dcAttacker cfg, c <- order, c `notElem` iTests info
            , Right (_ : _) <- [attackerFunctions w c] ]
  atk <- if null atkTargets then Right Nothing else Just <$> attackerFor sp atkTargets
  let prog = addContracts sp (maybe [] pure atk)
      atkName = attackerName sp
  empty <- either (Left . renderTypeError) Right (newWorldFromSource prog)
  -- A implantação número v (0 é a da campanha), ou com os argumentos dados
  -- de cada contrato, na ordem de implantação.
  let build v given = runSetupFrom prog empty $ do
          when (dcActorBalance cfg > 0) $ mapM_ (\a -> fund a (dcActorBalance cfg)) actors
          ds <- foldM (\acc (k, c) -> (\d -> acc <> [d]) <$> deployOne v (drop k <$> given) deployer acc k c)
                  [] (zip [0 ..] order)
          forM_ ds $ \d -> nameAddress (depAddress d) (contractLabel (depContract d))
          a <- case atk of
            Nothing -> pure Nothing
            Just _ -> do
              markGenerated atkName
              let addrOf c = [depAddress d | d <- ds, depContract d == c]
              x <- deployContract deployer atkName (map address (concatMap addrOf atkTargets))
              nameAddress x "boitataAttacker"
              pure (Just x)
          pure (ds, a)
  ((deployed, atkAddr), s) <- build 0 Nothing
  let targets = map depAddress deployed <> maybe [] pure atkAddr
      varies = dcVaryArgs cfg && any (or . depGenerated) deployed
      variants = Variants
        { variantFor = \run -> if run <= 1 then Nothing else rightSetup (build (run - 1) Nothing)
        , variantShrinks = \s' ->
            let args = map depArgs (deployedWith s' deployed)
            in [ s''
               | (k, d) <- zip [0 ..] deployed
               , (j, ((_, t), True)) <- zip [0 ..] (zip (depParams d) (depGenerated d))
               , x <- shrinkValue actors t (args !! k !! j)
               , Just s'' <- [rightSetup (build 0 (Just (setAt k (setAt j x (args !! k)) args)))] ]
        }
  pure ((fromSetup s targets actors []) {campaignVariants = if varies then Just variants else Nothing}, deployed)
  where
    rightSetup = either (const Nothing) (Just . snd)
    setAt i x xs = take i xs <> [x] <> drop (i + 1) xs
    deployOne :: Int -> Maybe [[Dval]] -> Address -> [Deployed] -> Int -> String -> SetupM Deployed
    deployOne variant explicit deployer done k c = do
      let ps = ctorParams info c
          given = configured info c
          ccfg = fromMaybe defaultContractConfig (lookup c (dcContracts cfg))
          v = fromMaybe 0 (ccValue ccfg)
          env = LitEnv (dcActors cfg) [(depContract d, depAddress d) | d <- done]
          instanceOf n = case [depAddress d | d <- done, depContract d == n] of
            a : _ -> Just a
            [] -> lookup n choices >>= \impl -> case [depAddress d | d <- done, depContract d == impl] of
              a : _ -> Just a
              [] -> Nothing
      ct <- liftSetup (maybe (Left ("the program has no contract " <> c)) Right (findContract c (iWorld info)))
      when (v > 0 && not (constructorPayable ct)) $
        liftSetup (Left (c <> ": value " <> show v <> " for a constructor that is not payable"))
      when (length given /= length ps) $
        liftSetup (Left (c <> ": the constructor has " <> count (length ps) "parameter" <> " and the configuration gives "
                         <> count (length given) "argument"))
      fixed <- forM (zip ps given) $ \((x, t), l) -> case typedLit env t l of
        Left e -> liftSetup (Left (c <> ", parameter " <> x <> ": " <> e))
        Right (Just d) -> pure (Just d)
        Right Nothing -> case contractTy t >>= instanceOf of
          Just a -> pure (Just (address a))
          Nothing -> pure Nothing
      w0 <- currentWorld
      let generated = map isNothing fixed
          attempts = if or generated && isNothing explicit then max 1 (dcAttempts cfg) else 1
          genEnv = GenEnv (dcActors cfg) (map depAddress done) (dcDictionary cfg) [] False
                     (dcActorBalance cfg) []
          argsFor i
            | Just (as : _) <- explicit = as
            | otherwise =
                [ fromMaybe (unGen (genCtorValue genEnv t) (mkQCGen (seedFor i j)) 30) f
                | (j, ((_, t), f)) <- zip [0 :: Int ..] (zip ps fixed) ]
          seedFor i j = dcSeed cfg + 1000003 * planIx + 10007 * k + 101 * i + j + 1000000007 * variant
          tryAt i last'
            | i >= attempts = liftSetup (Left ("deployment of " <> c <> " failed"
                                               <> (if attempts > 1 then " after " <> show attempts <> " attempts" else "")
                                               <> ": " <> last'))
            | otherwise =
                let as = argsFor i
                in case deployWith v deployer c as w0 of
                     (Success [], _, _) -> do
                       a <- deployContractWith v deployer c as
                       pure (Deployed c a ps as v generated)
                     (o, _, _) -> tryAt (i + 1) (renderOutcome o)
      tryAt (0 :: Int) ""

-- | @count 1 "argument"@ é @1 argument@; os outros números levam o plural.
count :: Int -> String -> String
count n w = show n <> " " <> w <> (if n == 1 then "" else "s")

-- | Os contratos implantados, com os argumentos de um roteiro da mesma
-- campanha ('Variants').
deployedWith :: Setup -> [Deployed] -> [Deployed]
deployedWith s ds =
  [ d {depArgs = fromMaybe (depArgs d) (lookup (depAddress d) args)} | d <- ds ]
  where
    args = [(a, as) | SetupDeploy _ a _ as _ <- setupSteps s]

-- | Um argumento de construtor gerado. Parâmetros de construtor costumam ser
-- configuração (quantidades, prazos, limites): os inteiros são quase sempre
-- pequenos e positivos, e só às vezes valores de borda, que tornariam a
-- campanha degenerada (um prazo de 2^255 segundos nunca chega). Os demais
-- tipos usam os geradores do motor.
genCtorValue :: GenEnv -> Ty -> Gen Dval
genCtorValue env t = case t of
  TUint n ->
    let top = 2 ^ n - 1
    in uint <$> frequency
         [ (16, choose (1, min top 1000))
         , (3, choose (0, min top (10 ^ (6 :: Int))))
         , (1, elements (uintEdges n)) ]
  TInt n ->
    let lo = -(2 ^ (n - 1))
        hi = 2 ^ (n - 1) - 1
    in int <$> frequency
         [ (16, choose (1, min hi 1000))
         , (3, choose (max lo (-1000), min hi 1000))
         , (1, elements (intEdges n)) ]
  TMem t' -> genCtorValue env t'
  -- Nomes e símbolos: quase sempre uma palavra ASCII curta.
  TString -> DVal . VStr <$> frequency
    [ (6, choose (1, 8) >>= \k -> vectorOf k (elements ['A' .. 'Z']))
    , (1, pure "") ]
  TStruct _ fs -> structV <$> traverse (genCtorValue env) fs
  TArray et n -> arrayV <$> vectorOf (fromInteger n) (genCtorValue env et)
  TDArray et -> do
    k <- frequency [(1, pure 0), (4, choose (1, 4))]
    arrayV <$> vectorOf k (genCtorValue env et)
  _ -> genValue env t
