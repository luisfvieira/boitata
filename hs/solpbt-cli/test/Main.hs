{-# LANGUAGE OverloadedStrings #-}

-- | Testes da CLI (F10, ADR 0025).
module Main (main) where

import Control.Exception (bracket)
import Control.Monad (forM, forM_, unless)
import qualified Data.ByteString as BS
import Data.Either (isLeft)
import Data.IORef
import Data.List (isInfixOf, nub)
import qualified Data.Text as T
import qualified Data.Text.Encoding as T
import GHC.IO.Encoding (setFileSystemEncoding, utf8)
import SolPbt.CLI (Out (..), runCli)
import SolPbt.CLI.Config
import SolPbt.Core.Interp (Sprogram)
import SolPbt.Core.World
import SolPbt.PBT
import SolPbt.PBT.Deploy
import SolPbt.PBT.Literal
import SolPbt.Syntax (parseProgram, renderDiagnostic)
import SolPbt.Syntax.NatSpec
import System.Directory
import System.Environment (getEnvironment, lookupEnv)
import System.FilePath ((</>))
import System.Exit (ExitCode (..))
import System.IO (Handle, IOMode (..), hClose, openTempFile, withBinaryFile)
import System.Process
import Test.Tasty
import Test.Tasty.HUnit

main :: IO ()
main = do
  -- os testes do executável criam arquivos com nomes acentuados
  setFileSystemEncoding utf8
  defaultMain $ testGroup "solpbt-cli"
    [ goldenTests
    , executableTests
    , literalTests
    , natspecTests
    , configTests
    , deployTests
    ]

-- * Golden: os exemplos e os casos de tests/pbt, sem configuração, e os estudos de caso

-- | Roda a CLI na raiz do repositório e devolve o código de saída e as linhas.
cli :: [String] -> IO (ExitCode, [String])
cli = cliIn "."

-- | Roda a CLI num diretório relativo à raiz do repositório.
cliIn :: FilePath -> [String] -> IO (ExitCode, [String])
cliIn dir args = withCurrentDirectory ("../.." </> dir) $ do
  ref <- newIORef []
  let add l = modifyIORef' ref (l :)
  code <- runCli (Out add (add . ("[stderr] " <>))) args
  ls <- reverse <$> readIORef ref
  pure (code, ls)

goldenTests :: TestTree
goldenTests = testGroup "golden"
  [ testCase "boitata test examples tests/pbt --seed 1 (tests/cli/expected.txt)" $ do
      (code, ls) <- cli ["test", "examples", "tests/pbt", "--seed", "1"]
      let out = unlines ls
          path = "../../tests/cli/expected.txt"
      accept <- maybe False (not . null) <$> lookupEnv "SOLPBT_ACCEPT"
      if accept then writeFile path out else do
        expected <- readFile path
        length expected `seq` unless (expected == out) $
          assertFailure ("a saída mudou (SOLPBT_ACCEPT=1 reescreve o golden):\n" <> out)
      -- os bugs plantados de tests/pbt falham; nenhum arquivo dá erro
      code @?= ExitFailure 1
      let has l = assertBool ("falta a linha: " <> l) (any (l `isInfixOf`) ls)
      mapM_ has
        [ "FAILED  TokenSupplyTest"
        , "OK      BankSolvencyTest[IBank=Bank]"
        , "FAILED  BankSolvencyTest[IBank=VulnerableBank]"
        , "FAILED  Average"
        , "FAILED  Auction"
        , "FAILED  Commission"
        , "deployed: commission = Commission(fee = 20000*)"
        , "OK      MyToken"
        , "OK      BankTest"
        , "OK      VaultTest"
        , "summary: 22 passed, 5 failed, 0 with errors (26 files)" ]
  , testCase "estudos de caso: boitata test em case-studies --seed 10 (case-studies/expected.txt)" $ do
      -- O orçamento vem de case-studies/boitata.toml (10 000 sequências, ADR 0028).
      (code, ls) <- cliIn "case-studies" ["test", "--seed", "10"]
      let out = unlines ls
          path = "../../case-studies/expected.txt"
      accept <- maybe False (not . null) <$> lookupEnv "SOLPBT_ACCEPT"
      if accept then writeFile path out else do
        expected <- readFile path
        length expected `seq` unless (expected == out) $
          assertFailure ("a saída mudou (SOLPBT_ACCEPT=1 reescreve o golden):\n" <> out)
      code @?= ExitFailure 1
      let has l = assertBool ("falta a linha: " <> l) (any (l `isInfixOf`) ls)
      mapM_ has
        [ "OK      BlackJackTest[IBlackJack=BlackJack]"
        , "OK      TokenTest[IERC20=Token]"
        , "OK      BankTest[IBank=Bank]"
        , "OK      VaultTest[IERC4626=Vault]"
        , "summary: 4 passed, 14 failed, 0 with errors (4 files)" ]
  , testCase "sem falhas nem erros, a saída é 0" $ do
      (code, _) <- cli ["test", "tests/pbt/BankSolvency.sol", "--contract", "BankSolvencyTest[IBank=Bank]", "--seed", "2", "--runs", "50"]
      code @?= ExitSuccess
  , testCase "uma falha dá 1" $ do
      (code, _) <- cli ["test", "tests/pbt/Average.sol", "--seed", "2", "--runs", "200"]
      code @?= ExitFailure 1
  , testCase "check lista as campanhas sem rodá-las" $ do
      (code, ls) <- cli ["check", "tests/pbt/BankSolvency.sol"]
      code @?= ExitSuccess
      assertBool (unlines ls) (any ("READY   BankSolvencyTest[IBank=VulnerableBank]" `isInfixOf`) ls)
  , testCase "tags NatSpec num arquivo do corpus (accept/39-natspec-custom.sol)" $ do
      (code, ls) <- cli ["check", "tests/minisol/accept/39-natspec-custom.sol"]
      code @?= ExitSuccess
      let has l = assertBool (unlines ls) (any (l `isInfixOf`) ls)
      has "READY   Holder"
      has "deployed: holder = Holder(c = 1000, o = actor2) with 3 wei"
      assertBool (unlines ls) (not (any ("Helper" `isInfixOf`) ls))
  , testCase "caminho inexistente dá 2" $ do
      (code, _) <- cli ["test", "nao-existe.sol"]
      code @?= ExitFailure 2
  ]

-- * O executável, com e sem locale UTF-8

-- | Um diretório temporário novo, apagado no fim.
withTempDir :: (FilePath -> IO a) -> IO a
withTempDir = bracket create removePathForcibly
  where
    create = do
      tmp <- getTemporaryDirectory
      (path, h) <- openTempFile tmp "boitata-test"
      hClose h
      removeFile path
      createDirectory path
      pure path

-- | Roda o executável @boitata@ no diretório, com o @LC_ALL@ dado, e devolve o
-- código de saída e os bytes de stdout e stderr.
boitata :: String -> FilePath -> [String] -> IO (ExitCode, BS.ByteString, BS.ByteString)
boitata locale dir args = withTempDir $ \logs -> do
  let outFile = logs </> "stdout"
  (code, err) <- withBinaryFile outFile WriteMode $ \o -> boitataTo o locale dir args
  out <- BS.readFile outFile
  pure (code, out, err)

-- | Como 'boitata', com stdout no handle dado (que é fechado).
boitataTo :: Handle -> String -> FilePath -> [String] -> IO (ExitCode, BS.ByteString)
boitataTo o locale dir args = withTempDir $ \logs -> do
  env0 <- getEnvironment
  let errFile = logs </> "stderr"
  code <- withBinaryFile errFile WriteMode $ \e ->
    withCreateProcess (proc "boitata" args)
      { cwd = Just dir
      , env = Just (("LC_ALL", locale) : filter ((/= "LC_ALL") . fst) env0)
      , std_out = UseHandle o
      , std_err = UseHandle e
      } $ \_ _ _ ph -> waitForProcess ph
  (,) code <$> BS.readFile errFile

-- | Como 'boitata', com stdout num pipe que ninguém lê, já fechado.
boitataClosedPipe :: FilePath -> [String] -> IO (ExitCode, BS.ByteString)
boitataClosedPipe dir args = do
  (r, w) <- createPipe
  hClose r
  boitataTo w "C.UTF-8" dir args

writeUtf8 :: FilePath -> [T.Text] -> IO ()
writeUtf8 path = BS.writeFile path . T.encodeUtf8 . T.unlines

executableTests :: TestTree
executableTests = testGroup "executável"
  [ testCase "com LC_ALL=C, a mesma saída e os mesmos arquivos do locale UTF-8" $ do
      src <- BS.readFile "../../tests/pbt/Average.sol"
      let run locale = withTempDir $ \dir -> do
            BS.writeFile (dir </> "m\233dia.sol") (T.encodeUtf8 "// média\n" <> src)
            writeUtf8 (dir </> "boitata.toml")
              [ "# configuração", "[contract.Ausente]", "skip = true" ]
            r <- boitata locale dir
              ["test", ".", "--seed", "1", "--export", "export", "--summary", "resumo.md"]
            summary <- readIfExists (dir </> "resumo.md")
            exportDir <- doesDirectoryExist (dir </> "export")
            names' <- if exportDir then listDirectory (dir </> "export") else pure []
            exports <- forM names' $ \n -> (,) n <$> BS.readFile (dir </> "export" </> n)
            pure (r, summary, exports)
      expected@((code, _, err), summary, exports) <- run "C.UTF-8"
      code @?= ExitFailure 1
      assertBool "aviso em stderr" (not (BS.null err))
      assertBool "resumo" (not (BS.null summary))
      length exports @?= 1
      actual <- run "C"
      actual @?= expected
  , testCase "uma exceção inesperada dá 2: resumo num diretório que não existe" $
      withTempDir $ \dir -> do
        writeUtf8 (dir </> "A.sol")
          (header <> ["contract A { function f() external {} }"])
        (code, _, err) <- boitata "C" dir
          ["test", "A.sol", "--runs", "1", "--summary", "nao-existe/resumo.md"]
        code @?= ExitFailure 2
        assertBool (show err) (not (BS.null err))
  , testCase "uma exceção inesperada dá 2: arquivo que não é UTF-8" $
      withTempDir $ \dir -> do
        BS.writeFile (dir </> "A.sol") (BS.pack [0x2f, 0x2f, 0x20, 0xe9, 0x0a])
        forM_ ["C", "C.UTF-8"] $ \locale -> do
          (code, _, _) <- boitata locale dir ["check", "A.sol"]
          code @?= ExitFailure 2
  , testCase "uma opção inválida dá 2, não o 1 de uma propriedade que falhou" $
      withTempDir $ \dir -> do
        forM_ [[], ["tset"], ["test", "--sed", "1"], ["test", "--runs", "abc"], ["check", "--nada"]] $ \args -> do
          (code, _, err) <- boitata "C" dir args
          assertEqual (unwords args) (ExitFailure 2) code
          assertBool (unwords args) (not (BS.null err))
        forM_ [["--help"], ["--version"], ["test", "--help"]] $ \args -> do
          (code, _, _) <- boitata "C" dir args
          assertEqual (unwords args) ExitSuccess code
  , testCase "stdout fechado no fim: o código é o das campanhas, sem mensagem" $
      withTempDir $ \dir -> do
        writeUtf8 (dir </> "A.sol") passing
        BS.readFile "../../tests/pbt/Average.sol" >>= BS.writeFile (dir </> "Average.sol")
        boitataClosedPipe dir ["test", "A.sol", "--runs", "1"] >>= (@?= (ExitSuccess, BS.empty))
        boitataClosedPipe dir ["test", "Average.sol", "--seed", "1"] >>= (@?= (ExitFailure 1, BS.empty))
  , testCase "stdout fechado no meio: 2, sem mensagem" $
      withTempDir $ \dir -> do
        -- mais saída do que cabe no buffer de stdout
        forM_ [1 .. 200 :: Int] $ \i ->
          writeUtf8 (dir </> (replicate 100 'a' <> show i <> ".sol")) passing
        boitataClosedPipe dir ["check", "."] >>= (@?= (ExitFailure 2, BS.empty))
  ]
  where
    passing = header <> ["contract A { function f() external {} }"]
    readIfExists p = do
      ok <- doesFileExist p
      if ok then BS.readFile p else pure BS.empty

-- * Sintaxe dos valores

literalTests :: TestTree
literalTests = testGroup "valores"
  [ testCase "inteiros, unidades, notação científica e sinais" $ do
      parseInteger "1_000" @?= Right 1000
      parseInteger "0xff" @?= Right 255
      parseInteger "1e18" @?= Right (10 ^ (18 :: Int))
      parseInteger "100 ether" @?= Right (100 * 10 ^ (18 :: Int))
      parseInteger "2gwei" @?= Right (2 * 10 ^ (9 :: Int))
      parseInteger "1 days" @?= Right 86400
      parseInteger "-5" @?= Right (-5)
      assertBool "lixo" (isLeft (parseInteger "12abc"))
  , testCase "listas, tuplas, nomes e _" $
      parseLits "1, true, actor2, [1, 2], (3, Bank), _" @?=
        Right [LInt 1, LBool True, LName "actor2", LList [LInt 1, LInt 2], LTuple [LInt 3, LName "Bank"], LDefault]
  , testCase "a mensagem de um literal mal formado traz a explicação, não o acento circunflexo" $ do
      let Left e = parseLits "1 +"
      assertBool e ("invalid value: \"1 +\": unexpected '+'" `isInfixOf` e)
      assertBool e (not ("^" `isInfixOf` e))
  , testCase "lista vazia" $ parseLits "  " @?= Right []
  , testCase "valores tipados" $ do
      let env = LitEnv [0x10000, 0x20000] [("Bank", 0xBA)]
          typed t s = parseLit s >>= typedLit env t
      typed (TUint 8) "255" @?= Right (Just (uint 255))
      assertBool "uint8 256" (isLeft (typed (TUint 8) "256"))
      typed (TInt 8) "-128" @?= Right (Just (int (-128)))
      typed TAddress "actor2" @?= Right (Just (address 0x20000))
      typed (TContract "IBank") "Bank" @?= Right (Just (address 0xBA))
      assertBool "actor3" (isLeft (typed TAddress "actor3"))
      typed (TDArray (TUint 256)) "[1, 2]" @?= Right (Just (arrayV [uint 1, uint 2]))
      assertBool "array fixo" (isLeft (typed (TArray (TUint 256) 3) "[1]"))
      typed (TStruct "P" [TBool, TUint 8]) "(true, 3)" @?= Right (Just (structV [bool True, uint 3]))
      typed (TUint 256) "_" @?= Right Nothing
      assertBool "bool como inteiro" (isLeft (typed TBool "1"))
  ]

-- * NatSpec

natspecTests :: TestTree
natspecTests = testGroup "NatSpec"
  [ testCase "tags do contrato, do construtor e das funções" $ do
      let src = T.unlines
            [ "// SPDX-License-Identifier: MIT"
            , "/// @title T"
            , "/// @custom:boitata-skip"
            , "contract A {"
            , "    // comentário comum: \"/// não é tag\""
            , "    string s = \"/// @custom:boitata-args 9\";"
            , "    /**"
            , "     * @notice cria"
            , "     * @custom:boitata-args 1000,"
            , "     *   actor2"
            , "     */"
            , "    constructor(uint256 x, address y) {}"
            , "    /// @custom:boitata-value 1 ether"
            , "    function f() public {}"
            , "}"
            , "/// @custom:boitata-args 5"
            , "interface I { function g() external; }" ]
          tags = [(docContract t, docTarget t, docTag t, docValue t) | t <- natspecTags src]
      tags @?=
        [ ("A", DocContract, "title", "T")
        , ("A", DocContract, "custom:boitata-skip", "")
        , ("A", DocConstructor, "notice", "cria")
        , ("A", DocConstructor, "custom:boitata-args", "1000, actor2")
        , ("A", DocFunction "f", "custom:boitata-value", "1 ether")
        , ("I", DocContract, "custom:boitata-args", "5") ]
  , testCase "configuração dos contratos e avisos" $ do
      let tags =
            [ DocTag "A" DocConstructor "custom:boitata-args" "1, 2" 3
            , DocTag "A" DocConstructor "custom:boitata-value" "7 wei" 4
            , DocTag "B" DocContract "custom:boitata-skip" "" 5
            , DocTag "B" (DocFunction "f") "custom:boitata-args" "1" 6
            , DocTag "C" DocConstructor "boitata-args" "1" 7 ]
          (cs, ws) = natspecContracts "F.sol" tags
      cs @?= [ ("A", ContractEntry (Just "1, 2") (Just 7) Nothing)
             , ("B", ContractEntry Nothing Nothing (Just True)) ]
      length ws @?= 2
  , testCase "a configuração do arquivo tem precedência, campo a campo" $
      mergeContract (Just (ContractEntry (Just "9") Nothing Nothing))
                    (Just (ContractEntry (Just "1") (Just 3) (Just True)))
        @?= ContractConfig (Just "9") (Just 3) True
  ]

-- * boitata.toml

configTests :: TestTree
configTests = testGroup "boitata.toml"
  [ testCase "todas as chaves" $ do
      let t = T.unlines
            [ "files = [\"src\"]"
            , "[test]"
            , "runs = 10"
            , "max-length = 5"
            , "seed = 7"
            , "fail-on-panic = [0x01, 0x11]"
            , "dictionary = [\"1 ether\", 3]"
            , "block-steps = false"
            , "attacker = false"
            , "vary-args = false"
            , "actors = [\"0x10000\", 131072]"
            , "actor-balance = \"2 ether\""
            , "[contract.Auction]"
            , "args = \"1000\""
            , "value = \"7 wei\""
            , "[contract.Helper]"
            , "skip = true"
            , "[export]"
            , "dir = \"test/boitata\""
            , "strict = true"
            , "source = \"inline\"" ]
      case parseFileConfig t of
        Left e -> assertFailure e
        Right (c, ws) -> do
          ws @?= []
          fcFiles c @?= ["src"]
          fcRuns c @?= Just 10
          fcMaxLength c @?= Just 5
          fcSeed c @?= Just 7
          fcFailOnPanic c @?= Just [1, 0x11]
          fcDictionary c @?= Just [10 ^ (18 :: Int), 3]
          fcBlockSteps c @?= Just False
          fcAttacker c @?= Just False
          fcVaryArgs c @?= Just False
          fcActors c @?= Just [0x10000, 0x20000]
          fcActorBalance c @?= Just (2 * 10 ^ (18 :: Int))
          fcContracts c @?= [ ("Auction", ContractEntry (Just "1000") (Just 7) Nothing)
                            , ("Helper", ContractEntry Nothing Nothing (Just True)) ]
          fcExportDir c @?= Just "test/boitata"
          fcExportStrict c @?= Just True
          fcExportSource c @?= Just SourceInline
  , testCase "chave desconhecida é um aviso" $
      fmap (length . snd) (parseFileConfig "[test]\nrunz = 3\n") @?= Right 1
  , testCase "tipo errado é um erro" $
      assertBool "erro" (isLeft (parseFileConfig "[test]\nruns = \"x\"\n"))
  , testCase "quantia negativa é um erro" $
      assertBool "erro" (isLeft (parseFileConfig "[test]\nactor-balance = -1\n"))
  ]

-- * Convenção de implantação

program :: T.Text -> IO Sprogram
program src = either (assertFailure . T.unpack . renderDiagnostic "t.sol") pure (parseProgram "t.sol" src)

header :: [T.Text]
header = ["// SPDX-License-Identifier: MIT", "pragma solidity ^0.8.27;"]

names :: Either String [AutoCampaign] -> Either String [(String, Either String [String])]
names = fmap (map (\ac -> (acName ac, map depContract . snd <$> acResult ac)))

deployTests :: TestTree
deployTests = testGroup "implantação sem roteiro"
  [ testCase "interface com duas implementações: uma campanha para cada" $ do
      sp <- program $ T.unlines $ header <>
        [ "interface I { function f() external; }"
        , "contract A { function f() external {} }"
        , "contract B { function f() external {} function g() external {} }"
        , "contract C { function g() external {} }"
        , "contract T { I public immutable i; constructor(I x) { i = x; }"
        , "  function invariant_ok() public pure returns (bool) { return true; } }" ]
      names (autoCampaigns defaultDeployConfig sp) @?=
        Right [("T[I=A]", Right ["A", "T"]), ("T[I=B]", Right ["B", "T"])]
  , testCase "sem contrato de teste, as raízes são os contratos de que ninguém depende" $ do
      sp <- program $ T.unlines $ header <>
        [ "contract A { function f() external {} }"
        , "contract B { A public immutable a; constructor(A x) { a = x; } function g() external {} }"
        , "contract D { function h() external {} }" ]
      names (autoCampaigns defaultDeployConfig sp) @?=
        Right [("B", Right ["A", "B"]), ("D", Right ["D"])]
  , testCase "uma instância por tipo" $ do
      sp <- program $ T.unlines $ header <>
        [ "contract A { function f() external {} }"
        , "contract B { A public immutable a; constructor(A x) { a = x; } function g() external {} }"
        , "contract T { constructor(A x, B y) {} function invariant_ok() public pure returns (bool) { return true; } }" ]
      Right [ac] <- pure (autoCampaigns defaultDeployConfig sp)
      Right (_, ds) <- pure (acResult ac)
      case ds of
        [a, b, t] -> do
          map depContract ds @?= ["A", "B", "T"]
          depArgs b @?= [address (depAddress a)]
          depArgs t @?= [address (depAddress a), address (depAddress b)]
        _ -> assertFailure (show (map depContract ds))
  , testCase "interface sem implementação é um erro da campanha" $ do
      sp <- program $ T.unlines $ header <>
        [ "interface I { function f() external; }"
        , "contract T { constructor(I x) {} function invariant_ok() public pure returns (bool) { return true; } }" ]
      case names (autoCampaigns defaultDeployConfig sp) of
        Right [("T", Left e)] -> assertBool e ("implements the interface I" `isInfixOf` e)
        r -> assertFailure (show r)
  , testCase "argumentos configurados, contrato pelo nome e skip" $ do
      sp <- program $ T.unlines $ header <>
        [ "interface I { function f() external; }"
        , "contract A { function f() external {} }"
        , "contract B { function f() external {} }"
        , "contract T { uint8 public immutable n; address public immutable who;"
        , "  constructor(I x, uint8 k, address w) payable { n = k; who = w; }"
        , "  function invariant_ok() public pure returns (bool) { return true; } }" ]
      let cfg = defaultDeployConfig
            { dcContracts = [ ("T", ContractConfig (Just "B, 7, actor2") (Just 5) False)
                            , ("A", ContractConfig Nothing Nothing True) ] }
      Right [ac] <- pure (autoCampaigns cfg sp)
      acName ac @?= "T"
      Right (c, ds) <- pure (acResult ac)
      map depContract ds @?= ["B", "T"]
      let t = last ds
      drop 1 (depArgs t) @?= [uint 7, address 0x20000]
      depValue t @?= 5
      depGenerated t @?= [False, False, False]
      etherBalance (depAddress t) (campaignWorld c) @?= 5
  , testCase "argumentos gerados são refeitos até a implantação dar certo" $ do
      sp <- program $ T.unlines $ header <>
        [ "contract P { uint256 public immutable d;"
        , "  constructor(uint256 x) { require(x > 5 && x < 1000); d = x; }"
        , "  function poke() public {} }" ]
      Right [ac] <- pure (autoCampaigns defaultDeployConfig {dcSeed = 4} sp)
      Right (c, [p]) <- pure (acResult ac)
      case depArgs p of
        [DVal (VInt x)] -> assertBool (show x) (x > 5 && x < 1000)
        as -> assertFailure (show as)
      depGenerated p @?= [True]
      case checkWithSeed 1 defaultConfig c of
        Passed {} -> pure ()
        _ -> assertFailure "a campanha deveria passar"
  , testCase "cada sequência tem argumentos próprios, nos mesmos endereços; os configurados ficam (ADR 0040)" $ do
      sp <- program $ T.unlines $ header <>
        [ "contract A { uint256 public immutable n; uint256 public immutable m;"
        , "  constructor(uint256 x, uint256 y) { require(x > 5); n = x; m = y; } function f() external {} }"
        , "contract B { A public immutable a; constructor(A x) { a = x; } function g() external {} }" ]
      let cfg = defaultDeployConfig {dcContracts = [("A", ContractConfig (Just "_, 7") Nothing False)]}
      Right [ac] <- pure (autoCampaigns cfg sp)
      Right (c, ds) <- pure (acResult ac)
      Just vs <- pure (campaignVariants c)
      assertBool "a primeira sequência usa a implantação da campanha" (maybe True (const False) (variantFor vs 1))
      let setups = [s | Just s <- map (variantFor vs) [2 .. 41]]
          argsOf s = map depArgs (deployedWith s ds)
          xs = [x | s <- setups, [DVal (VInt x), _] : _ <- [argsOf s]]
      length setups @?= 40
      assertBool "argumentos distintos" (length (nub xs) > 20)
      assertBool "a implantação reverteria" (all (> 5) xs)
      [as | s <- setups, [_, y] : as <- [argsOf s], y == uint 7] @?= replicate 40 (map depArgs (drop 1 ds))
      nub (map setupLabels setups) @?= [maybe [] setupLabels (campaignSetup c)]
      Right [fixed] <- pure (autoCampaigns cfg {dcVaryArgs = False} sp)
      Right (c', _) <- pure (acResult fixed)
      assertBool "vary-args = false" (maybe True (const False) (campaignVariants c'))
      Right [given] <- pure (autoCampaigns cfg {dcContracts = [("A", ContractConfig (Just "9, 7") Nothing False)]} sp)
      Right (c'', _) <- pure (acResult given)
      assertBool "sem argumento gerado, nada varia" (maybe True (const False) (campaignVariants c''))
  , testCase "um bug que depende do argumento do construtor: contraexemplo mínimo em 20 sementes" $ do
      src <- T.pack <$> readFile "../../tests/pbt/Commission.sol"
      sp <- program src
      forM_ [1 .. 20] $ \seed -> do
        Right [ac] <- pure (autoCampaigns defaultDeployConfig {dcSeed = seed} sp)
        Right (c, ds) <- pure (acResult ac)
        case checkWithSeed seed defaultConfig c of
          Failed _ cx _ -> do
            map depArgs (maybe id deployedWith (cxSetup cx) ds) @?= [[uint 20000]]
            [callArgs k | (StepCall k, _) <- cxSteps cx] @?= [[uint 1]]
            -- o mundo final é o da implantação do contraexemplo
            [getter (depAddress d) "feeBps" [] (finalWorld c cx) | d <- ds] @?= [Just (uint 20000)]
          _ -> assertFailure ("a semente " <> show seed <> " não achou o bug")
  , testCase "um argumento que viola o invariante já na implantação: sem passos, argumento mínimo" $ do
      sp <- program $ T.unlines $ header <>
        [ "contract F { uint16 public immutable fee; constructor(uint16 x) { fee = x; }"
        , "  function f() external {}"
        , "  function invariant_cap() public view returns (bool) { return fee <= 10_000; } }" ]
      forM_ [1 .. 20] $ \seed -> do
        Right [ac] <- pure (autoCampaigns defaultDeployConfig {dcSeed = seed} sp)
        Right (c, ds) <- pure (acResult ac)
        case checkWithSeed seed defaultConfig c of
          Failed _ cx _ -> do
            length (cxSteps cx) @?= 0
            map depArgs (maybe id deployedWith (cxSetup cx) ds) @?= [[uint 10001]]
          _ -> assertFailure ("a semente " <> show seed <> " não achou o bug")
  , testCase "ciclo nas dependências" $ do
      sp <- program $ T.unlines $ header <>
        [ "interface IB { function g() external; }"
        , "contract A { constructor(IB b) {} function f() external {} }"
        , "contract B { constructor(A a) {} function g() external {} }"
        , "contract T { constructor(A a) {} function invariant_ok() public pure returns (bool) { return true; } }" ]
      case names (autoCampaigns defaultDeployConfig sp) of
        Right [("T", Left e)] -> assertBool e ("implements" `isInfixOf` e || "cycle" `isInfixOf` e)
        r -> assertFailure (show r)
  , testCase "a configuração não pode citar um contrato que o arquivo não tem" $ do
      sp <- program $ T.unlines $ header <> ["contract A { function f() external {} }"]
      let cfg = defaultDeployConfig {dcContracts = [("Z", ContractConfig Nothing Nothing False)]}
      assertBool "erro" (isLeft (names (autoCampaigns cfg sp)))
  ]
