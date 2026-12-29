-- | Os experimentos da F11c (ADR 0029): as campanhas dos estudos de caso e os
-- mutantes das versões corretas, cada um num diretório que as quatro
-- ferramentas rodam (o Boitatá pela CLI; Echidna, Medusa e Foundry pelo
-- harness, "SolPbt.Experiments.Harness"). @experiments/run.py@ executa as
-- ferramentas e junta os resultados.
--
-- Cada diretório tem:
--
-- * @Program.sol@ e @boitata.toml@: o programa da campanha impresso pelo
--   pretty-printer (só as interfaces e os contratos implantados, então a CLI
--   monta uma campanha só) e os argumentos de construtor configurados (o
--   NatSpec não sobrevive à impressão);
-- * @tools/@: o harness e a configuração das outras ferramentas;
-- * @meta.json@: a campanha, o mutante (operador, lugar, linhas trocadas) e
--   as funções do harness.
module SolPbt.Experiments
  ( Prepared (..)
  , MutantInfo (..)
  , loadCampaigns
  , campaignProgram
  , prepareCampaign
  , prepareMutants
  , writePrepared
  , campaignSlug
  ) where

import Control.Monad (forM_)
import Data.Char (isAlphaNum, isAscii)
import Data.List (intercalate, sortOn)
import qualified Data.Text as T
import qualified Data.Text.IO as T
import SolPbt.CLI.Config
import SolPbt.Core.Interp (Scontract (..), Sprogram (..), contractsOf)
import SolPbt.Core.World (newWorldFromSource, renderTypeError)
import SolPbt.Experiments.Harness
import SolPbt.Experiments.Mutate
import SolPbt.PBT
import SolPbt.PBT.Deploy
import SolPbt.Syntax (parseProgram, renderDiagnostic, renderProgram)
import SolPbt.Syntax.NatSpec (natspecTags)
import System.Directory (createDirectoryIfMissing)
import System.FilePath (takeDirectory, (</>))
import Test.QuickCheck.Gen (shuffle, unGen)
import Test.QuickCheck.Random (mkQCGen)

-- | Um mutante preparado.
data MutantInfo = MutantInfo
  { miId :: String
  , miOperator :: String
  , miLocation :: String
  , miBefore :: [String]
  , miAfter :: [String]
  }

-- | Uma campanha pronta para as ferramentas.
data Prepared = Prepared
  { pDir :: String                 -- ^ nome do diretório
  , pCampaign :: String            -- ^ nome da campanha na CLI
  , pProgram :: Sprogram           -- ^ programa da campanha (sem o atacante)
  , pContracts :: [(String, ContractConfig)]
  , pMutant :: Maybe MutantInfo
  , pFiles :: [(FilePath, String)] -- ^ arquivos do harness, relativos a tools/
  }

-- | Lê um arquivo com a configuração da CLI (o @boitata.toml@ dado e o
-- NatSpec) e devolve o programa, a configuração de implantação e as
-- campanhas da convenção.
loadCampaigns :: Maybe FilePath -> FilePath -> IO (Either String (Sprogram, DeployConfig, [AutoCampaign]))
loadCampaigns cfgPath path = do
  efc <- case cfgPath of
    Nothing -> pure (Right emptyFileConfig)
    Just p -> fmap fst <$> readFileConfig p
  src <- T.readFile path
  pure $ do
    fc <- efc
    sp <- either (Left . T.unpack . renderDiagnostic path) Right (parseProgram path src)
    let (nat, _) = natspecContracts path (natspecTags src)
        names = [n | MkSContract n _ _ _ _ _ _ _ _ False _ _ <- contractsOf sp]
        cfgFor c = mergeContract (lookup c (fcContracts fc)) (lookup c nat)
        dcfg = defaultDeployConfig
          { dcActors = maybe defaultActors id (fcActors fc)
          , dcActorBalance = maybe (dcActorBalance defaultDeployConfig) id (fcActorBalance fc)
          , dcAttacker = maybe True id (fcAttacker fc)
          , dcDictionary = maybe [] id (fcDictionary fc)
          , dcContracts = [(c, cfgFor c) | c <- names]
          }
    acs <- autoCampaigns dcfg sp
    pure (sp, dcfg, acs)

-- | O programa de uma campanha: as interfaces e os contratos implantados,
-- na ordem do arquivo.
campaignProgram :: Sprogram -> [Deployed] -> Sprogram
campaignProgram (MkSProgram fsts fens fevs fers cs) ds = MkSProgram fsts fens fevs fers
  [ k | k@(MkSContract n _ _ _ _ _ _ _ _ iface _ _) <- cs, iface || n `elem` map depContract ds ]

-- | O nome do diretório de uma campanha (@BankTest[IBank=Bank]@ vira
-- @BankTest-IBank-Bank@).
campaignSlug :: String -> String
campaignSlug = intercalate "-" . words . map (\c -> if isAscii c && isAlphaNum c then c else ' ')

-- | A única campanha de um programa restrito, com o harness.
singleCampaign :: HarnessConfig -> DeployConfig -> Sprogram -> Either String (String, [(FilePath, String)])
singleCampaign hc dcfg0 sp = do
  let names = [n | MkSContract n _ _ _ _ _ _ _ _ _ _ _ <- contractsOf sp]
      dcfg = dcfg0 {dcContracts = [cc | cc@(n, _) <- dcContracts dcfg0, n `elem` names]}
  acs <- autoCampaigns dcfg sp
  case acs of
    [ac] -> do
      (c, _) <- acResult ac
      files <- harnessFiles hc c
      pure (acName ac, files)
    _ -> Left ("o programa restrito tem " <> show (length acs) <> " campanhas")

-- | Prepara uma campanha do arquivo (pelo nome da CLI).
prepareCampaign :: HarnessConfig -> DeployConfig -> Sprogram -> AutoCampaign -> Either String Prepared
prepareCampaign hc dcfg sp ac = do
  (_, ds) <- acResult ac
  let prog = campaignProgram sp ds
  (name, files) <- singleCampaign hc dcfg prog
  pure (Prepared (campaignSlug (acName ac)) name prog (dcContracts dcfg) Nothing files)

-- | Os mutantes do contrato @target@ na campanha dada: os preparados (no
-- máximo @limit@, sorteados com a semente se houver mais) e um resumo
-- (válidos, rejeitados pela elaboração e natimortos, cuja implantação
-- falha).
prepareMutants :: HarnessConfig -> DeployConfig -> Sprogram -> AutoCampaign -> String -> Maybe Int -> Int
               -> Either String ([Prepared], [(String, String)], (Int, Int))
prepareMutants hc dcfg sp ac target limit seed = do
  (_, ds) <- acResult ac
  let prog = campaignProgram sp ds
  _ <- either (Left . renderTypeError) Right (newWorldFromSource prog)
  let (valid, rejected) = validMutants prog target
      numbered = zip [1 :: Int ..] valid
      chosen = case limit of
        Just n | n < length numbered ->
          sortOn fst (take n (unGen (shuffle numbered) (mkQCGen seed) 30))
        _ -> numbered
      build (i, (m, prog')) =
        let mid = "m" <> pad4 (show i)
            (before, after) = mutantDiff prog prog'
            info = MutantInfo mid (mOperator m) (mLocation m) before after
        in case singleCampaign hc dcfg prog' of
             Right (name, files) -> Right (Prepared mid name prog' (dcContracts dcfg) (Just info) files)
             Left e -> Left (mid, e)
      results = map build chosen
  pure ( [p | Right p <- results]
       , [x | Left x <- results]
       , (length valid, rejected) )
  where
    pad4 s = replicate (4 - length s) '0' <> s

-- | Escreve o diretório de uma campanha preparada.
writePrepared :: FilePath -> Prepared -> IO ()
writePrepared root p = do
  let dir = root </> pDir p
  createDirectoryIfMissing True (dir </> "tools" </> "test")
  T.writeFile (dir </> "Program.sol") (renderProgram (pProgram p))
  writeFile (dir </> "boitata.toml") (tomlOf (pContracts p))
  forM_ (pFiles p) $ \(f, txt) -> do
    createDirectoryIfMissing True (takeDirectory (dir </> "tools" </> f))
    writeFile (dir </> "tools" </> f) txt
  writeFile (dir </> "meta.json") (renderJson (metaOf p) <> "\n")
  where
    tomlOf cs = unlines $
      "# Gerado pelo solpbt-exp (F11c, ADR 0029): os argumentos de construtor configurados."
      : concat [ ["", "[contract." <> c <> "]"]
                 <> ["args = " <> show a | Just a <- [ccArgs cc]]
                 <> ["value = \"" <> show v <> " wei\"" | Just v <- [ccValue cc]]
               | (c, cc) <- cs, ccArgs cc /= Nothing || ccValue cc /= Nothing
               , c `elem` [n | MkSContract n _ _ _ _ _ _ _ _ _ _ _ <- contractsOf (pProgram p)] ]
    metaOf q = JObj $
      [ ("campaign", JStr (pCampaign q)) ]
      <> case pMutant q of
           Nothing -> []
           Just m -> [ ("mutant", JObj
                         [ ("id", JStr (miId m))
                         , ("operator", JStr (miOperator m))
                         , ("location", JStr (miLocation m))
                         , ("before", JArr (map JStr (miBefore m)))
                         , ("after", JArr (map JStr (miAfter m))) ]) ]
