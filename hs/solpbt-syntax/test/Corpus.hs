{-# LANGUAGE OverloadedStrings #-}

-- | O corpus do MiniSol como suíte de aceitação do parser (F7, ADR 0022):
-- cada arquivo de @tests/minisol@, de @examples@ e de @case-studies@ é lido com 'loadProgram'
-- e conferido com o cabeçalho (@// minisol: ok | reject type | reject R-...
-- | reject OUT-...@).
--
-- * @ok@: lido, elaborado e aceito pelo type checker;
-- * @reject type@: rejeitado;
-- * @reject R-...@ ou @OUT-...@: rejeitado com esse identificador, ou pela
--   elaboração quando a restrição é semântica (os identificadores que só o
--   parser confere, em 'parserCodes', precisam vir dele).
--
-- Os casos que usam o que ainda não tem forma em @Surface.v@ estão em
-- 'pendingCases', com o recurso; a lista é conferida nos dois sentidos.
module Corpus (corpusTests) where

import Control.Monad (forM)
import Data.List (isSuffixOf, sort)
import qualified Data.Text as T
import qualified Data.Text.IO as T
import SolPbt.Syntax (Diagnostic (..), Kind (..), loadProgram, renderDiagnostic)
import System.Directory (listDirectory)
import System.FilePath (takeFileName, (</>))
import Test.Tasty
import Test.Tasty.HUnit

root :: FilePath
root = "../.."

data Expect = EOk | EType | ECode T.Text
  deriving (Show)

-- | Casos que o parser lê, mas que usam recursos ainda sem forma concreta em
-- Rocq: o diretório e o arquivo, e um trecho da mensagem.
pendingCases :: [(FilePath, T.Text)]
pendingCases =
  [ ("accept/01-arithmetic.sol", "tuple")
  , ("accept/02-integer-types.sol", "tuple")
  , ("accept/03-addresses.sol", "tuple")
  , ("accept/04-fixed-bytes.sol", "string values")
  , ("accept/08-enums.sol", "tuple")
  , ("accept/09-state-variables.sol", "`string`")
  , ("accept/13-errors.sol", "file-level errors")
  , ("accept/15-events.sol", "file-level events")
  , ("accept/16-environment.sol", "tuple")
  , ("accept/19-try-catch.sol", "`string`")
  , ("accept/21-tuples.sol", "tuple")
  , ("accept/22-strings.sol", "`string`")
  , ("accept/24-literals.sol", "tuple")
  , ("accept/30-abi.sol", "tuple")
  , ("examples/MyToken.sol", "`string`")
  , ("type/array-length-too-large.sol", "array lengths")
  , ("type/immutable-reference-type.sol", "`string`")
  , ("type/string-equality.sol", "`string`")
  ]

-- | Restrições e recursos que só o parser confere (a elaboração não os vê).
parserCodes :: [T.Text]
parserCodes =
  [ "R-CALLDATA", "R-EVENT-ANON", "R-HEX-STRING", "R-ARRAY-LITERAL", "R-ASSIGN-STMT", "R-EXPR-STMT"
  , "R-TUPLE", "R-LVALUE", "R-CALL", "R-NAMED-ARGS", "R-CATCH-BYTES", "R-FALLBACK-ARGS"
  , "R-INTERFACE-RECEIVE", "R-PRAGMA", "OUT-INHERITANCE", "OUT-LIBRARY"
  , "OUT-ASSEMBLY", "OUT-CREATE", "OUT-FUNCTION-TYPE", "OUT-UDVT", "OUT-FIXED", "OUT-BYTES", "OUT-ABI"
  , "OUT-BUILTIN", "OUT-ENV", "OUT-IMPORT", "OUT-FREE-FUNCTION", "OUT-TRANSIENT", "OUT-STORAGE-LAYOUT"
  ]

corpusTests :: IO TestTree
corpusTests = do
  groups <- forM ["accept", "type", "restrict", "out"] $ \d -> do
    fs <- sort . filter (".sol" `isSuffixOf`) <$> listDirectory (root </> "tests/minisol" </> d)
    pure $ testGroup d [testCase f (check (d </> f) (root </> "tests/minisol" </> d </> f) Nothing) | f <- fs]
  let dirGroup d = do
        fs <- sort . filter (".sol" `isSuffixOf`) <$> listDirectory (root </> d)
        pure $ testGroup d [testCase f (check (d </> f) (root </> d </> f) (Just EOk)) | f <- fs]
  exGroup <- dirGroup "examples"
  csGroup <- dirGroup "case-studies"
  pure (testGroup "corpus: tests/minisol, examples e case-studies" (groups <> [exGroup, csGroup]))

header :: T.Text -> Maybe Expect
header src = case [T.strip r | l <- T.lines src, Just r <- [T.stripPrefix "// minisol:" l]] of
  ("ok" : _) -> Just EOk
  (r : _) | Just c <- T.stripPrefix "reject " r -> Just (if c == "type" then EType else ECode c)
  _ -> Nothing

check :: FilePath -> FilePath -> Maybe Expect -> Assertion
check key path given = do
  src <- T.readFile path
  ex <- maybe (assertFailure "sem cabeçalho `// minisol:`") pure (maybe (header src) Just given)
  let r = loadProgram (takeFileName path) src
      shown = either (T.unpack . renderDiagnostic key) (const "aceito") r
  case (lookup key pendingCases, r) of
    (Just what, Left d) | dKind d == KPending ->
      assertBool ("esperava o recurso pendente " <> T.unpack what <> ": " <> shown) (what `T.isInfixOf` dMsg d)
    (Just what, _) -> assertFailure ("listado como pendente (" <> T.unpack what <> "), mas: " <> shown)
    (Nothing, _) -> case (ex, r) of
      (EOk, Right _) -> pure ()
      (EOk, Left _) -> assertFailure shown
      (EType, Left d) | dKind d /= KPending -> pure ()
      (EType, _) -> assertFailure shown
      (ECode c, Left d)
        | dKind d == KType ->
            assertBool ("o parser deveria rejeitar com " <> T.unpack c <> ": " <> shown)
              (c `notElem` parserCodes && maybe True (== c) (dCode d))
        | otherwise -> assertEqual shown (Just c) (dCode d)
      (ECode _, Right _) -> assertFailure "aceito"
