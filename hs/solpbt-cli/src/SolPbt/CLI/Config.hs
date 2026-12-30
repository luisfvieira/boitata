{-# LANGUAGE OverloadedStrings #-}

-- | O arquivo de configuração @boitata.toml@ e as tags NatSpec
-- @\@custom:boitata-*@ (F10, ADR 0025).
--
-- @
-- files = [\"test\/boitata\"]
--
-- [test]
-- runs = 500
-- max-length = 30
-- seed = 42
-- shrink-budget = 20000
-- candidates = 8
-- fail-on-panic = [0x01, 0x11]
-- dictionary = [\"1000\", \"1 ether\"]
-- block-steps = true
-- attacker = true
-- vary-args = true
-- actors = [\"0x10000\", \"0x20000\", \"0x30000\"]
-- actor-balance = \"100 ether\"
--
-- [contract.Auction]
-- args = \"1000\"
-- value = \"7 wei\"
-- skip = false
--
-- [export]
-- dir = \"test\/boitata\"
-- strict = false
-- source = \"auto\"        # auto | import | inline
-- @
--
-- Inteiros grandes vão em strings (os inteiros do TOML têm 64 bits), com a
-- sintaxe de "SolPbt.PBT.Literal". Caminhos relativos são relativos ao
-- diretório do arquivo de configuração.
module SolPbt.CLI.Config
  ( FileConfig (..)
  , emptyFileConfig
  , ContractEntry (..)
  , SourceMode (..)
  , parseFileConfig
  , readFileConfig
  , findConfig
  , natspecContracts
  , mergeContract
  ) where

import Data.List (isPrefixOf)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.IO as T
import SolPbt.Core.World (Address)
import SolPbt.PBT.Deploy (ContractConfig (..))
import SolPbt.PBT.Literal (parseAddressLit, parseAmount, parseInteger)
import SolPbt.Syntax.NatSpec
import System.Directory (doesFileExist, makeAbsolute)
import System.FilePath (takeDirectory, (</>))
import Toml (decode, valueAnn)
import Toml.Schema

-- | De onde vêm os contratos do teste exportado.
data SourceMode = SourceAuto | SourceImport | SourceInline
  deriving (Eq, Show)

-- | A configuração de um contrato; os campos ausentes ficam com o NatSpec
-- ou o padrão.
data ContractEntry = ContractEntry
  { ceArgs :: Maybe String
  , ceValue :: Maybe Integer
  , ceSkip :: Maybe Bool
  }
  deriving (Eq, Show)

data FileConfig = FileConfig
  { fcFiles :: [FilePath]
  , fcRuns :: Maybe Int
  , fcMaxLength :: Maybe Int
  , fcSeed :: Maybe Int
  , fcShrinkBudget :: Maybe Int
  , fcCandidates :: Maybe Int
  , fcFailOnPanic :: Maybe [Integer]
  , fcDictionary :: Maybe [Integer]
  , fcBlockSteps :: Maybe Bool
  , fcAttacker :: Maybe Bool
  , fcVaryArgs :: Maybe Bool
  , fcActors :: Maybe [Address]
  , fcActorBalance :: Maybe Integer
  , fcContracts :: [(String, ContractEntry)]
  , fcExportDir :: Maybe FilePath
  , fcExportStrict :: Maybe Bool
  , fcExportSource :: Maybe SourceMode
  }
  deriving (Eq, Show)

emptyFileConfig :: FileConfig
emptyFileConfig = FileConfig [] Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing
  Nothing Nothing Nothing [] Nothing Nothing Nothing

-- | Um inteiro do TOML ou uma string com a sintaxe dos valores.
newtype Big = Big Integer

instance FromValue Big where
  fromValue (Integer' _ z) = pure (Big z)
  fromValue v@(Text' _ t) = either (failAt (valueAnn v)) (pure . Big) (parseInteger (T.unpack t))
  fromValue v = failAt (valueAnn v) "expected an integer or a string with an integer"

newtype Amount = Amount Integer

instance FromValue Amount where
  fromValue v = do
    Big z <- fromValue v
    if z < 0 then failAt (valueAnn v) "negative amount" else pure (Amount z)

newtype Addr = Addr Address

instance FromValue Addr where
  fromValue (Integer' l z)
    | z >= 0 && z < 2 ^ (160 :: Int) = pure (Addr z)
    | otherwise = failAt l "address out of range"
  fromValue v@(Text' _ t) = either (failAt (valueAnn v)) (pure . Addr) (parseAddressLit (T.unpack t))
  fromValue v = failAt (valueAnn v) "expected an address"

instance FromValue SourceMode where
  fromValue v = do
    t <- fromValue v
    case t :: Text of
      "auto" -> pure SourceAuto
      "import" -> pure SourceImport
      "inline" -> pure SourceInline
      _ -> failAt (valueAnn v) "source must be auto, import or inline"

instance FromValue ContractEntry where
  fromValue = parseTableFromValue $ do
    a <- optKey "args"
    v <- fmap (\(Amount z) -> z) <$> optKey "value"
    s <- optKey "skip"
    pure (ContractEntry a v s)

data TestSection = TestSection
  (Maybe Int) (Maybe Int) (Maybe Int) (Maybe Int) (Maybe Int) (Maybe [Integer]) (Maybe [Integer])
  (Maybe Bool) (Maybe Bool) (Maybe Bool) (Maybe [Address]) (Maybe Integer)

instance FromValue TestSection where
  fromValue = parseTableFromValue $ do
    runs <- optKey "runs"
    len <- optKey "max-length"
    seed <- optKey "seed"
    budget <- optKey "shrink-budget"
    cands <- optKey "candidates"
    panics <- fmap (map (\(Big z) -> z)) <$> optKey "fail-on-panic"
    dict <- fmap (map (\(Big z) -> z)) <$> optKey "dictionary"
    blocks <- optKey "block-steps"
    atk <- optKey "attacker"
    vary <- optKey "vary-args"
    actors <- fmap (map (\(Addr a) -> a)) <$> optKey "actors"
    bal <- fmap (\(Amount z) -> z) <$> optKey "actor-balance"
    pure (TestSection runs len seed budget cands panics dict blocks atk vary actors bal)

data ExportSection = ExportSection (Maybe FilePath) (Maybe Bool) (Maybe SourceMode)

instance FromValue ExportSection where
  fromValue = parseTableFromValue $
    ExportSection <$> optKey "dir" <*> optKey "strict" <*> optKey "source"

instance FromValue FileConfig where
  fromValue = parseTableFromValue $ do
    files <- optKey "files"
    TestSection runs len seed budget cands panics dict blocks atk vary actors bal <-
      maybe (TestSection Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing) id
        <$> optKey "test"
    cs <- maybe [] Map.toList <$> optKey "contract"
    ExportSection dir strict src <- maybe (ExportSection Nothing Nothing Nothing) id <$> optKey "export"
    pure FileConfig
      { fcFiles = maybe [] id files
      , fcRuns = runs, fcMaxLength = len, fcSeed = seed, fcShrinkBudget = budget
      , fcCandidates = cands, fcFailOnPanic = panics, fcDictionary = dict
      , fcBlockSteps = blocks, fcAttacker = atk, fcVaryArgs = vary, fcActors = actors, fcActorBalance = bal
      , fcContracts = [(T.unpack k, v) | (k, v) <- cs]
      , fcExportDir = dir, fcExportStrict = strict, fcExportSource = src
      }

-- | Lê a configuração; devolve os avisos (chaves desconhecidas) junto.
parseFileConfig :: Text -> Either String (FileConfig, [String])
parseFileConfig t = case decode t of
  Failure es -> Left (unlines es)
  Success ws c -> Right (c, ws)

-- | Lê o arquivo e torna os caminhos relativos ao diretório dele.
readFileConfig :: FilePath -> IO (Either String (FileConfig, [String]))
readFileConfig path = do
  t <- T.readFile path
  dir <- takeDirectory <$> makeAbsolute path
  pure $ case parseFileConfig t of
    Left e -> Left (path <> ": " <> e)
    Right (c, ws) -> Right
      ( c { fcFiles = map (dir </>) (fcFiles c), fcExportDir = (dir </>) <$> fcExportDir c }
      , map ((path <> ": ") <>) ws )

-- | O primeiro @boitata.toml@ a partir do diretório dado, subindo.
findConfig :: FilePath -> IO (Maybe FilePath)
findConfig start = makeAbsolute start >>= go
  where
    go dir = do
      let f = dir </> "boitata.toml"
      ok <- doesFileExist f
      if ok then pure (Just f)
        else let up = takeDirectory dir in if up == dir then pure Nothing else go up

-- | A configuração dos contratos pelas tags NatSpec, com avisos para as tags
-- @boitata@ desconhecidas ou fora do lugar.
natspecContracts :: FilePath -> [DocTag] -> ([(String, ContractEntry)], [String])
natspecContracts path tags = (Map.toList (Map.fromListWith (flip combine) entries), warnings)
  where
    entries = [(docContract t, e) | t <- tags, Just (Right e) <- [entryOf t]]
    warnings = [ warnLine t m | t <- tags, Just (Left m) <- [entryOf t] ]
    warnLine t m = path <> ":" <> show (docLine t) <> ": " <> m
    entryOf t = case (docTag t, docTarget t) of
      ("custom:boitata-args", DocConstructor) -> Just (Right (ContractEntry (Just (docValue t)) Nothing Nothing))
      ("custom:boitata-value", DocConstructor) -> Just $ case parseAmount (docValue t) of
        Right z -> Right (ContractEntry Nothing (Just z) Nothing)
        Left e -> Left ("@custom:boitata-value: " <> e)
      ("custom:boitata-skip", DocContract) -> Just (Right (ContractEntry Nothing Nothing (Just True)))
      (n, _)
        | "custom:boitata-" `isPrefixOf` n -> Just (Left ("tag @" <> n <> " is unknown or misplaced "
                                                         <> "(args and value go on the constructor, skip on the contract)"))
        | "boitata" `isPrefixOf` n -> Just (Left ("tag @" <> n <> ": solc only accepts custom tags written as "
                                                 <> "@custom:" <> n))
        | otherwise -> Nothing
    combine a b = ContractEntry (pick ceArgs) (pick ceValue) (pick ceSkip)
      where pick f = maybe (f a) Just (f b)

-- | A configuração de um contrato: a do arquivo de configuração tem
-- precedência sobre a do NatSpec, campo a campo.
mergeContract :: Maybe ContractEntry -> Maybe ContractEntry -> ContractConfig
mergeContract file nat = ContractConfig
  { ccArgs = pick ceArgs
  , ccValue = pick ceValue
  , ccSkip = maybe False id (pick ceSkip)
  }
  where
    pick f = maybe (nat >>= f) Just (file >>= f)
