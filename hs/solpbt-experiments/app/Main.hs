-- | @solpbt-exp@: prepara os diretórios dos experimentos da F11c (ADR 0029).
--
-- @
-- solpbt-exp campaigns ARQUIVO --out DIR [--config TOML] [--calls N] [--max-length N]
-- solpbt-exp mutants ARQUIVO --campaign NOME --target CONTRATO --out DIR
--            [--config TOML] [--calls N] [--max-length N] [--limit N] [--sample-seed N]
-- @
module Main (main) where

import Control.Monad (forM_)
import Options.Applicative
import SolPbt.Experiments
import SolPbt.Experiments.Harness (HarnessConfig (..), Json (..), renderJson)
import SolPbt.PBT.Deploy (AutoCampaign (..))
import System.Directory (createDirectoryIfMissing)
import System.Exit (exitFailure)
import System.FilePath ((</>))
import System.IO (hPutStrLn, stderr)

data Common = Common
  { cFile :: FilePath
  , cOut :: FilePath
  , cConfig :: Maybe FilePath
  , cCalls :: Int
  , cMaxLength :: Int
  }

data Cmd
  = Campaigns Common
  | Mutants Common String String (Maybe Int) Int

common :: Parser Common
common = Common
  <$> argument str (metavar "ARQUIVO")
  <*> strOption (long "out" <> metavar "DIR")
  <*> optional (strOption (long "config" <> metavar "TOML"))
  <*> option auto (long "calls" <> metavar "N" <> value 116000 <> help "chamadas por campanha nas outras ferramentas")
  <*> option auto (long "max-length" <> metavar "N" <> value 30)

cmdParser :: ParserInfo Cmd
cmdParser = info (hsubparser cmds <**> helper) (fullDesc <> header "solpbt-exp — experimentos da F11c")
  where
    cmds = command "campaigns" (info (Campaigns <$> common) (progDesc "uma campanha por diretório"))
        <> command "mutants" (info mutants (progDesc "um mutante por diretório"))
    mutants = Mutants <$> common
      <*> strOption (long "campaign" <> metavar "NOME")
      <*> strOption (long "target" <> metavar "CONTRATO")
      <*> optional (option auto (long "limit" <> metavar "N"))
      <*> option auto (long "sample-seed" <> metavar "N" <> value 1)

die' :: String -> IO a
die' e = hPutStrLn stderr ("erro: " <> e) >> exitFailure

main :: IO ()
main = do
  cmd <- execParser cmdParser
  let c = case cmd of
        Campaigns x -> x
        Mutants x _ _ _ _ -> x
      hc = HarnessConfig (cCalls c) (cMaxLength c)
  loaded <- loadCampaigns (cConfig c) (cFile c)
  (sp, dcfg, acs) <- either die' pure loaded
  createDirectoryIfMissing True (cOut c)
  case cmd of
    Campaigns _ ->
      forM_ acs $ \ac -> case prepareCampaign hc dcfg sp ac of
        Right p -> writePrepared (cOut c) p >> putStrLn (pDir p)
        Left e -> die' (acName ac <> ": " <> e)
    Mutants _ name target limit seed -> do
      ac <- case [a | a <- acs, acName a == name] of
        a : _ -> pure a
        [] -> die' ("campanha desconhecida: " <> name <> " (há: " <> unwords (map acName acs) <> ")")
      (ps, stillborn, (nValid, nRejected)) <- either die' pure (prepareMutants hc dcfg sp ac target limit seed)
      mapM_ (writePrepared (cOut c)) ps
      writeFile (cOut c </> "mutants.json") $ renderJson (JObj
        [ ("campaign", JStr name)
        , ("target", JStr target)
        , ("valid", JInt (fromIntegral nValid))
        , ("rejected", JInt (fromIntegral nRejected))
        , ("prepared", JArr [JStr (pDir p) | p <- ps])
        , ("stillborn", JArr [JObj [("id", JStr i), ("error", JStr e)] | (i, e) <- stillborn]) ]) <> "\n"
      putStrLn (name <> ": " <> show nValid <> " mutantes válidos, " <> show nRejected <> " rejeitados, "
                <> show (length ps) <> " preparados, " <> show (length stillborn) <> " natimortos")
