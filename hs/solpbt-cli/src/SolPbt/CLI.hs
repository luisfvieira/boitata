-- | A CLI @boitata@ (F10, ADR 0025).
--
-- @
-- boitata test [ARQUIVO|DIRETÓRIO...] [opções]   -- roda as campanhas
-- boitata check [ARQUIVO|DIRETÓRIO...]           -- lê, confere e lista as campanhas
-- @
--
-- Cada arquivo é lido pelo parser (F7) e as campanhas são montadas pela
-- convenção de implantação ("SolPbt.PBT.Deploy"), com a configuração de
-- @boitata.toml@ e das tags NatSpec. Saída: 0 se tudo passou, 1 se uma
-- propriedade falhou, 2 se algo não pôde rodar (o 2 tem precedência),
-- inclusive por uma opção inválida ou uma exceção inesperada. Entradas e saídas são em UTF-8,
-- qualquer que seja o locale.
module SolPbt.CLI
  ( main
  , runCli
  , Out (..)
  , stdOut
  ) where

import Control.Exception hiding (IOException)
import Control.Monad (forM, forM_, unless, when)
import Data.Char (isAlphaNum, isAscii)
import Data.List (intercalate, isPrefixOf, isSuffixOf, sort, stripPrefix)
import Data.Maybe (fromMaybe, isJust)
import qualified Data.Text as T
import qualified Data.Text.IO as T
import Data.Version (showVersion)
import GHC.IO.Encoding
import GHC.IO.Encoding.Failure (CodingFailureMode (..))
import GHC.IO.Encoding.UTF8 (mkUTF8)
import GHC.IO.Exception (IOErrorType (..), IOException (..))
import Options.Applicative hiding (Failure, Success, renderFailure)
import qualified Options.Applicative as O
import Paths_solpbt_cli (version)
import SolPbt.CLI.Config
import SolPbt.Core.Interp (Scontract (..), Sprogram, contractsOf)
import SolPbt.Core.World
import SolPbt.PBT
import SolPbt.PBT.Deploy
import SolPbt.PBT.Foundry (ExportConfig (..), ExportSource (..), exportFoundry)
import SolPbt.Syntax (parseProgram, renderDiagnostic)
import SolPbt.Syntax.NatSpec (natspecTags)
import System.Directory
import System.Exit (ExitCode (..), exitWith)
import System.FilePath
import System.IO (hFlush, hPutStrLn, hSetEncoding, stderr, stdout)
import Test.QuickCheck (choose)
import Test.QuickCheck.Gen (unGen)
import Test.QuickCheck.Random (newQCGen)

-- * Opções

data Command
  = CmdTest TestOpts
  | CmdCheck CommonOpts

data CommonOpts = CommonOpts
  { optPaths :: [FilePath]
  , optConfig :: Maybe FilePath
  , optContract :: [String]
  , optNoAttacker :: Bool
  }

data TestOpts = TestOpts
  { optCommon :: CommonOpts
  , optRuns :: Maybe Int
  , optMaxLength :: Maybe Int
  , optSeed :: Maybe Int
  , optNoBlockSteps :: Bool
  , optExport :: Maybe FilePath
  , optStrict :: Bool
  , optSource :: Maybe SourceMode
  , optSummary :: Maybe FilePath
  , optVerbose :: Bool
  }

commonOpts :: Parser CommonOpts
commonOpts = CommonOpts
  <$> many (argument str (metavar "CAMINHO..." <> help "arquivos .sol ou diretórios (padrão: files da configuração)"))
  <*> optional (strOption (long "config" <> metavar "ARQUIVO" <> help "configuração (padrão: boitata.toml no diretório atual ou acima)"))
  <*> many (strOption (long "contract" <> metavar "NOME" <> help "só as campanhas desta raiz (pode repetir)"))
  <*> switch (long "no-attacker" <> help "não gerar o contrato atacante")

testOpts :: Parser TestOpts
testOpts = TestOpts
  <$> commonOpts
  <*> optional (option auto (long "runs" <> metavar "N" <> help "sequências por campanha (padrão 500)"))
  <*> optional (option auto (long "max-length" <> metavar "N" <> help "passos por sequência, no máximo (padrão 30)"))
  <*> optional (option auto (long "seed" <> metavar "N" <> help "semente (padrão: sorteada e mostrada)"))
  <*> switch (long "no-block-steps" <> help "não gerar mudanças do bloco (warp, roll, prevrandao)")
  <*> optional (strOption (long "export" <> metavar "DIR" <> help "exportar cada contraexemplo como teste Foundry em DIR"))
  <*> switch (long "strict" <> help "no teste exportado, comparar o resultado de cada passo com o interpretador")
  <*> optional (option sourceMode (long "export-source" <> metavar "auto|import|inline"
                                   <> help "importar o arquivo testado ou imprimir o programa no teste exportado"))
  <*> optional (strOption (long "summary" <> metavar "ARQUIVO" <> help "escrever um resumo em Markdown (GitHub)"))
  <*> switch (long "verbose" <> short 'v' <> help "mostrar as implantações de todas as campanhas")
  where
    sourceMode = eitherReader $ \case
      "auto" -> Right SourceAuto
      "import" -> Right SourceImport
      "inline" -> Right SourceInline
      _ -> Left "use auto, import ou inline"

commandParser :: ParserInfo Command
commandParser = info (hsubparser cmds <**> versionOpt <**> helper)
  (fullDesc <> failureCode 2 <> header ("boitata " <> showVersion version <> " — testes baseados em propriedades para contratos MiniSol"))
  where
    cmds = command "test" (info (CmdTest <$> testOpts) (progDesc "roda as campanhas dos arquivos"))
        <> command "check" (info (CmdCheck <$> commonOpts) (progDesc "lê e confere os arquivos e lista as campanhas, sem rodá-las"))
    versionOpt = infoOption ("boitata " <> showVersion version) (long "version" <> help "mostra a versão")

-- * Saída

-- | Para onde vão as linhas (stdout e stderr; os testes as capturam).
data Out = Out
  { outLine :: String -> IO ()
  , errLine :: String -> IO ()
  }

stdOut :: Out
stdOut = Out putStrLn (hPutStrLn stderr)

main :: IO ()
main = do
  code <- handle unexpected $ do
    useUtf8
    cmd <- customExecParser (prefs showHelpOnEmpty) commandParser
    code <- runCommand stdOut cmd
    -- um erro de escrita no fim também conta, mas não o de quem fechou o pipe
    -- antes: as campanhas já terminaram, e o código é o delas
    hFlush stdout `catch` \e -> unless (closedPipe e) (throwIO e)
    pure code
  exitWith code

-- | UTF-8 em qualquer locale. Vem antes de ler os argumentos: os nomes de
-- arquivo (e o que se escreve deles) mantêm os bytes originais, mesmo os que
-- não são UTF-8. O conteúdo lido dos arquivos precisa ser UTF-8.
useUtf8 :: IO ()
useUtf8 = do
  let roundtrip = mkUTF8 RoundtripFailure
  setFileSystemEncoding roundtrip
  setLocaleEncoding utf8
  hSetEncoding stdout roundtrip
  hSetEncoding stderr roundtrip

-- | Uma exceção inesperada é um erro (2): o padrão do GHC sairia com 1, o
-- código de uma propriedade que falhou. A saída pedida (inclusive a do parser
-- de opções) e a interrupção pelo usuário seguem como estão. Se quem lê stdout
-- fecha o pipe no meio (@boitata test | head@), as campanhas não terminaram: 2,
-- sem mensagem.
unexpected :: SomeException -> IO ExitCode
unexpected e
  | Just code <- fromException e :: Maybe ExitCode = throwIO code
  | Just UserInterrupt <- fromException e = throwIO e
  | Just io <- fromException e, closedPipe io = pure (ExitFailure 2)
  | otherwise = do
      -- se nem stderr aceitar a mensagem, o código de saída ainda é 2
      _ <- try (hPutStrLn stderr ("erro: " <> displayException e)) :: IO (Either IOException ())
      pure (ExitFailure 2)

-- | Quem lia stdout fechou o pipe.
closedPipe :: IOException -> Bool
closedPipe e = ioe_type e == ResourceVanished && ioe_handle e == Just stdout

-- | Roda a CLI com os argumentos dados.
runCli :: Out -> [String] -> IO ExitCode
runCli out args = case execParserPure defaultPrefs commandParser args of
  O.Success cmd -> runCommand out cmd
  O.Failure f -> do
    let (msg, code) = O.renderFailure f "boitata"
    errLine out msg
    pure code
  O.CompletionInvoked _ -> pure (ExitFailure 2)

-- * Configuração efetiva

data Settings = Settings
  { sConfig :: Config
  , sDeploy :: DeployConfig
  , sFileContracts :: [(String, ContractEntry)]
  , sFilter :: [String]
  , sExportDir :: Maybe FilePath
  , sStrict :: Bool
  , sSource :: SourceMode
  , sVerbose :: Bool
  }

loadConfig :: Out -> Maybe FilePath -> IO (Either String FileConfig)
loadConfig out explicit = do
  path <- maybe (findConfig ".") (pure . Just) explicit
  case path of
    Nothing -> pure (Right emptyFileConfig)
    Just p -> do
      exists <- doesFileExist p
      if not exists then pure (Left ("configuração não encontrada: " <> p)) else do
        r <- readFileConfig p
        case r of
          Left e -> pure (Left e)
          Right (c, ws) -> mapM_ (errLine out . ("aviso: " <>)) ws >> pure (Right c)

settingsOf :: FileConfig -> CommonOpts -> Maybe TestOpts -> Int -> Settings
settingsOf fc co to seed = Settings
  { sConfig = defaultConfig
      { cfgRuns = pickT optRuns (fromMaybe (cfgRuns defaultConfig) (fcRuns fc))
      , cfgMaxLength = pickT optMaxLength (fromMaybe (cfgMaxLength defaultConfig) (fcMaxLength fc))
      , cfgSeed = Just seed
      , cfgShrinkBudget = fromMaybe (cfgShrinkBudget defaultConfig) (fcShrinkBudget fc)
      , cfgFailOnPanic = fromMaybe (cfgFailOnPanic defaultConfig) (fcFailOnPanic fc)
      , cfgDictionary = fromMaybe [] (fcDictionary fc)
      , cfgCandidates = fromMaybe (cfgCandidates defaultConfig) (fcCandidates fc)
      , cfgBlockSteps = not (maybe False optNoBlockSteps to) && fromMaybe True (fcBlockSteps fc)
      }
  , sDeploy = defaultDeployConfig
      { dcActors = fromMaybe defaultActors (fcActors fc)
      , dcActorBalance = fromMaybe (dcActorBalance defaultDeployConfig) (fcActorBalance fc)
      , dcAttacker = not (optNoAttacker co) && fromMaybe True (fcAttacker fc)
      , dcSeed = seed
      , dcVaryArgs = fromMaybe True (fcVaryArgs fc)
      , dcDictionary = fromMaybe [] (fcDictionary fc)
      }
  , sFileContracts = fcContracts fc
  , sFilter = optContract co
  , sExportDir = (to >>= optExport) `orElse` fcExportDir fc
  , sStrict = maybe False optStrict to || fromMaybe False (fcExportStrict fc)
  , sSource = fromMaybe SourceAuto ((to >>= optSource) `orElse` fcExportSource fc)
  , sVerbose = maybe False optVerbose to
  }
  where
    pickT f d = fromMaybe d (to >>= f)
    orElse a b = maybe b Just a

-- * Arquivos

-- | Os arquivos @.sol@ dos caminhos: um arquivo dado é sempre incluído; nos
-- diretórios (recursivamente), ficam de fora os testes Foundry (@*.t.sol@),
-- os diretórios ocultos e os de saída e dependências do Foundry.
collectFiles :: [FilePath] -> IO (Either String [FilePath])
collectFiles paths = do
  rs <- forM paths $ \p -> do
    isDir <- doesDirectoryExist p
    isFile <- doesFileExist p
    if isDir then Right <$> walk p
      else if isFile then pure (Right [p])
      else pure (Left ("caminho não encontrado: " <> p))
  cwd <- getCurrentDirectory
  -- caminhos dentro do diretório atual aparecem relativos a ele
  pure (map (makeRelative cwd) . concat <$> sequence rs)
  where
    walk d = do
      es <- sort <$> listDirectory d
      fmap concat $ forM es $ \e -> do
        let p = d </> e
        isDir <- doesDirectoryExist p
        if isDir
          then if skipDir e then pure [] else walk p
          else pure [p | ".sol" `isSuffixOf` e, not (".t.sol" `isSuffixOf` e)]
    skipDir e = "." `isPrefixOf` e || e `elem` ["out", "cache", "lib", "node_modules", "broadcast"]

-- * Execução

data Outcome' = OPass | OFail | OError
  deriving (Eq)

data Row = Row
  { rowFile :: FilePath
  , rowName :: String
  , rowOutcome :: Outcome'
  , rowDetail :: [String]      -- ^ linhas do relatório (sem indentação)
  , rowExport :: Maybe FilePath
  }

runCommand :: Out -> Command -> IO ExitCode
runCommand out cmd = do
  let (co, to) = case cmd of
        CmdTest t -> (optCommon t, Just t)
        CmdCheck c -> (c, Nothing)
  efc <- loadConfig out (optConfig co)
  case efc of
    Left e -> errLine out ("erro: " <> e) >> pure (ExitFailure 2)
    Right fc -> do
      seed <- maybe randomSeed pure ((to >>= optSeed) `orElse` fcSeed fc)
      let s = settingsOf fc co to seed
          paths = if null (optPaths co) then fcFiles fc else optPaths co
      if null paths
        then errLine out "erro: nenhum arquivo (dê caminhos ou files no boitata.toml)" >> pure (ExitFailure 2)
        else do
          efiles <- collectFiles paths
          case efiles of
            Left e -> errLine out ("erro: " <> e) >> pure (ExitFailure 2)
            Right [] -> errLine out "erro: nenhum arquivo .sol nos caminhos dados" >> pure (ExitFailure 2)
            Right files -> do
              case to of
                Just _ -> outLine out ("boitata " <> showVersion version <> " · semente " <> show seed <> " · "
                                       <> show (cfgRuns (sConfig s)) <> " sequências de até "
                                       <> show (cfgMaxLength (sConfig s)) <> " passos por campanha")
                Nothing -> outLine out ("boitata " <> showVersion version)
              warnUnknownContracts out s files
              rows <- concat <$> forM files (runFile out s (isJust to))
              let nPass = count OPass rows
                  nFail = count OFail rows
                  nErr = count OError rows
              outLine out ""
              outLine out ("resumo: " <> show nPass <> (if isJust to then " passaram, " else " prontas, ")
                           <> show nFail <> " falharam, " <> show nErr <> " com erro ("
                           <> plural (length files) "arquivo" <> ")")
              forM_ (to >>= optSummary) $ \p -> writeFile p (summaryMarkdown seed rows)
              pure $ if nErr > 0 then ExitFailure 2 else if nFail > 0 then ExitFailure 1 else ExitSuccess
  where
    count o = length . filter ((== o) . rowOutcome)
    orElse a b = maybe b Just a
    randomSeed = (\g -> unGen (choose (0, 2 ^ (30 :: Int))) g 0) <$> newQCGen

-- | Avisa dos contratos da configuração que nenhum arquivo tem (a busca é
-- textual, só para o aviso).
warnUnknownContracts :: Out -> Settings -> [FilePath] -> IO ()
warnUnknownContracts out s files = unless (null (sFileContracts s)) $ do
  srcs <- mapM T.readFile files
  forM_ (sFileContracts s) $ \(c, _) ->
    unless (any (T.isInfixOf (T.pack ("contract " <> c))) srcs) $
      errLine out ("aviso: a configuração cita o contrato " <> c <> ", que nenhum arquivo tem")

runFile :: Out -> Settings -> Bool -> FilePath -> IO [Row]
runFile out s running path = do
  src <- T.readFile path
  outLine out ""
  outLine out path
  case parseProgram path src of
    Left d -> do
      let msg = T.unpack (renderDiagnostic path d)
      outLine out (indent 2 ("ERRO    " <> firstLine msg))
      mapM_ (outLine out . indent 10) (drop 1 (lines msg))
      pure [Row path "(arquivo)" OError (lines msg) Nothing]
    Right sp -> do
      let (nat, ws) = natspecContracts path (natspecTags src)
          names = [n | MkSContract n _ _ _ _ _ _ _ _ False _ _ <- contractsOf sp]
          cfgFor c = mergeContract (lookup c (sFileContracts s)) (lookup c nat)
          dcfg = (sDeploy s) { dcContracts = [(c, cfgFor c) | c <- names] }
      mapM_ (errLine out . ("aviso: " <>)) ws
      case autoCampaigns dcfg sp of
        Left e -> do
          outLine out (indent 2 ("ERRO    " <> e))
          pure [Row path "(arquivo)" OError [e] Nothing]
        Right acs -> do
          let selected = [ac | ac <- acs, null (sFilter s) || acRoot ac `elem` sFilter s || acName ac `elem` sFilter s]
          when (null selected) $ outLine out (indent 2 "(nenhuma campanha selecionada)")
          forM selected (runCampaign out s running path sp)

runCampaign :: Out -> Settings -> Bool -> FilePath -> Sprogram -> AutoCampaign -> IO Row
runCampaign out s running path _ ac = case acResult ac of
  Left e -> do
    outLine out (indent 2 ("ERRO    " <> acName ac))
    outLine out (indent 10 e)
    pure (Row path (acName ac) OError [e] Nothing)
  Right (c, deployed)
    | not running -> do
        outLine out (indent 2 ("PRONTA  " <> acName ac))
        mapM_ (outLine out . indent 10) (deployLines c deployed)
        pure (Row path (acName ac) OPass [] Nothing)
    | otherwise -> do
        r <- check (sConfig s) c
        case r of
          Passed _ runs calls reverted -> do
            outLine out (indent 2 ("OK      " <> acName ac <> "  (" <> show runs <> " sequências, "
                                   <> show calls <> " passos, " <> show (percent reverted calls)
                                   <> "% sem sucesso)"))
            when (sVerbose s) $ mapM_ (outLine out . indent 10) (deployLines c deployed)
            pure (Row path (acName ac) OPass [] Nothing)
          SetupError e -> do
            outLine out (indent 2 ("ERRO    " <> acName ac))
            outLine out (indent 10 e)
            pure (Row path (acName ac) OError [e] Nothing)
          Failed seed cx ls -> do
            -- a implantação com que o contraexemplo falha (ADR 0040)
            let detail = deployLines c {campaignVariants = Nothing} (maybe id deployedWith (cxSetup cx) deployed)
                           <> failureLines seed cx ls
            outLine out (indent 2 ("FALHOU  " <> acName ac))
            mapM_ (outLine out . indent 10) detail
            ex <- case sExportDir s of
              Nothing -> pure Nothing
              Just dir -> do
                e <- exportCounterexample s dir path ac c r
                case e of
                  Left err -> outLine out (indent 10 ("exportação falhou: " <> err)) >> pure Nothing
                  Right p -> outLine out (indent 10 ("exportado: " <> p)) >> pure (Just p)
            pure (Row path (acName ac) OFail detail ex)

percent :: Int -> Int -> Int
percent _ 0 = 0
percent a b = (100 * a) `div` b

deployLines :: Campaign -> [Deployed] -> [String]
deployLines c ds =
  [ "implantado: " <> renderAddr ls (depAddress d) <> " = " <> depContract d <> "("
    <> intercalate ", " [ x <> " = " <> renderArg ls t v <> (if g then "*" else "")
                        | ((x, t), v, g) <- zip3 (depParams d) (depArgs d) (depGenerated d) ]
    <> ")" <> (if depValue d > 0 then " com " <> show (depValue d) <> " wei" else "")
  | d <- ds ]
  <> [ "(* argumento gerado" <> (if isJust (campaignVariants c) then ", outro a cada sequência)" else ")")
     | any or (map depGenerated ds) ]
  where
    ls = campaignLabels c

failureLines :: Int -> Counterexample -> Labels -> [String]
failureLines seed cx ls =
  [ renderFailure (cxFailure cx)
  , "contraexemplo com " <> plural (length (cxSteps cx)) "passo" <> note <> (if null (cxSteps cx) then "" else ":") ]
  <> [ "  " <> show i <> ". " <> renderStep ls x <> "  ⇒ " <> renderOutcome o
     | (i, (x, o)) <- zip [1 :: Int ..] (cxSteps cx) ]
  where
    note
      | null (cxSteps cx) = " (o estado inicial já viola a propriedade)"
      | otherwise = " (semente " <> show seed <> ", sequência " <> show (cxRun cx) <> " após "
                    <> plural (cxCalls cx) "passo" <> ", reduzida de " <> plural (cxOriginalLength cx) "passo" <> ")"

plural :: Int -> String -> String
plural n w = show n <> " " <> w <> if n == 1 then "" else "s"

indent :: Int -> String -> String
indent n l = replicate n ' ' <> l

firstLine :: String -> String
firstLine = takeWhile (/= '\n')

-- * Exportação

-- | Escreve o teste Foundry do contraexemplo em @dir@ e devolve o caminho.
exportCounterexample :: Settings -> FilePath -> FilePath -> AutoCampaign -> Campaign -> Report
                     -> IO (Either String FilePath)
exportCounterexample s dir path ac c r = do
  createDirectoryIfMissing True dir
  source <- sourceFor (sSource s) dir path
  let base = sanitize (takeBaseName path <> "_" <> acName ac)
      cfg = ExportConfig source ("Boitata_" <> base) (sStrict s)
      file = dir </> (base <> ".t.sol")
  case exportFoundry cfg c r of
    Left e -> pure (Left e)
    Right txt -> do
      writeFile file txt
      cwd <- getCurrentDirectory
      Right . makeRelative cwd <$> makeAbsolute file
  where
    sanitize = map (\ch -> if isAscii ch && (isAlphaNum ch || ch == '_') then ch else '_') . squash
    squash = filter (/= ']')

-- | Importar o arquivo testado (caminho relativo ao teste) quando ele e o
-- diretório da exportação estão no mesmo projeto Foundry; senão, imprimir o
-- programa no teste.
sourceFor :: SourceMode -> FilePath -> FilePath -> IO ExportSource
sourceFor mode dir path = do
  absDir <- makeAbsolute dir
  absFile <- makeAbsolute path
  root <- foundryRoot absDir
  let underRoot = case root of
        Just r -> isJust (stripPrefix (addTrailingPathSeparator r) absFile)
        Nothing -> False
      imp = ImportFiles [relativeTo absDir absFile]
  pure $ case mode of
    SourceInline -> InlineProgram
    SourceImport -> imp
    SourceAuto -> if underRoot then imp else InlineProgram

-- | O diretório com @foundry.toml@ mais próximo, subindo.
foundryRoot :: FilePath -> IO (Maybe FilePath)
foundryRoot dir = do
  ok <- doesFileExist (dir </> "foundry.toml")
  if ok then pure (Just dir)
    else let up = takeDirectory dir in if up == dir then pure Nothing else foundryRoot up

-- | O caminho de @file@ relativo ao diretório @dir@ (ambos absolutos), com
-- @..@ quando preciso.
relativeTo :: FilePath -> FilePath -> FilePath
relativeTo dir file =
  let ds = splitDirectories (normalise dir)
      fs = splitDirectories (normalise file)
      common = length (takeWhile id (zipWith (==) ds fs))
      ups = replicate (length ds - common) ".."
      rel = joinPath (ups <> drop common fs)
  in if null ups then "./" <> rel else rel

-- * Resumo em Markdown

summaryMarkdown :: Int -> [Row] -> String
summaryMarkdown seed rows = unlines $
  [ "## Boitatá"
  , ""
  , show (length [r | r <- rows, rowOutcome r == OPass]) <> " passaram, "
    <> show (length [r | r <- rows, rowOutcome r == OFail]) <> " falharam, "
    <> show (length [r | r <- rows, rowOutcome r == OError]) <> " com erro · semente " <> show seed
  , ""
  , "| Arquivo | Campanha | Resultado |"
  , "|---|---|---|" ]
  <> [ "| `" <> rowFile r <> "` | `" <> rowName r <> "` | " <> mark (rowOutcome r) <> " |" | r <- rows ]
  <> concat
     [ [ ""
       , "<details><summary>" <> icon (rowOutcome r) <> " <code>" <> rowFile r <> "</code> · <code>"
         <> rowName r <> "</code></summary>"
       , ""
       , "```" ]
       <> rowDetail r
       <> [ "```" ]
       <> [ "Teste Foundry exportado: `" <> p <> "`" | Just p <- [rowExport r] ]
       <> [ "", "</details>" ]
     | r <- rows, rowOutcome r /= OPass ]
  where
    mark OPass = "✅ passou"
    mark OFail = "❌ falhou"
    mark OError = "⚠️ erro"
    icon OPass = "✅"
    icon OFail = "❌"
    icon OError = "⚠️"
