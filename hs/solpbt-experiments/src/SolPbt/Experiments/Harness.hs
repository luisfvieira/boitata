-- | O harness das outras ferramentas (F11c, ADR 0029): Echidna, Medusa e
-- Foundry rodam a mesma campanha que o solpbt, a partir do roteiro da
-- convenção de implantação ('SolPbt.PBT.Deploy').
--
-- O MiniSol não cria contratos a partir de contratos, e o contrato de teste
-- recebe os alvos pelo construtor; as três ferramentas implantam um contrato
-- sem argumentos. O harness (Solidity completo, fora do MiniSol, só para a
-- comparação) é esse contrato:
--
-- * o construtor refaz as implantações do roteiro, cada uma com
--   @prank@ do mesmo remetente (o primeiro ator), na mesma ordem e com os
--   mesmos argumentos, inclusive o atacante gerado;
--
-- * para cada função externa de cada alvo (as que as sequências do solpbt
--   chamam) e para cada envio de ether a um alvo com @receive@, o harness
--   tem uma função que repassa a chamada com @prank@ do remetente e o mesmo
--   valor. Assim as três ferramentas sorteiam entre as mesmas funções que o
--   solpbt;
--
-- * um @Panic(0x01)@ (um @assert@) num alvo fica registrado, e as
--   propriedades do harness (@invariant_*@, devolvendo @bool@) repassam as
--   @invariant_*@ dos alvos e conferem que nenhum @assert@ falhou. Echidna e
--   Medusa as conferem no modo de propriedades, e o Foundry por uma função
--   @invariant_solpbt@ que as junta.
module SolPbt.Experiments.Harness
  ( HarnessConfig (..)
  , harnessFiles
  , renderJson
  , Json (..)
  ) where

import Data.Char (isAlphaNum, isAscii)
import Data.List (intercalate, nub)
import Numeric (showHex)
import qualified Data.Text as T
import SolPbt.Core.World
import SolPbt.PBT
import SolPbt.PBT.Abi (canonicalType)
import SolPbt.Syntax (renderProgram)

data HarnessConfig = HarnessConfig
  { hcCalls :: Int        -- ^ chamadas por campanha (Echidna e Medusa: testLimit)
  , hcMaxLength :: Int    -- ^ passos por sequência
  }

-- | Um JSON mínimo, para os arquivos de configuração e os metadados.
data Json = JStr String | JInt Integer | JBool Bool | JArr [Json] | JObj [(String, Json)]

renderJson :: Json -> String
renderJson = go 0
  where
    go :: Int -> Json -> String
    go i j = case j of
      JStr s -> str s
      JInt n -> show n
      JBool b -> if b then "true" else "false"
      JArr [] -> "[]"
      JArr xs -> "[\n" <> intercalate ",\n" [pad (i + 1) <> go (i + 1) x | x <- xs] <> "\n" <> pad i <> "]"
      JObj [] -> "{}"
      JObj kvs -> "{\n" <> intercalate ",\n" [pad (i + 1) <> str k <> ": " <> go (i + 1) v | (k, v) <- kvs]
                    <> "\n" <> pad i <> "}"
    pad i = replicate (2 * i) ' '
    str s = "\"" <> concatMap esc s <> "\""
    esc '"' = "\\\""
    esc '\\' = "\\\\"
    esc '\n' = "\\n"
    esc c = [c]

-- | Os arquivos do harness, relativos ao diretório das ferramentas:
-- @Tools.sol@ (o programa com o atacante), @Harness.sol@, a configuração do
-- Echidna e do Medusa e o projeto Foundry.
harnessFiles :: HarnessConfig -> Campaign -> Either String [(FilePath, String)]
harnessFiles hc c = do
  s <- maybe (Left "a campanha não tem roteiro") Right (campaignSetup c)
  let w = setupWorld s
      sp = setupProgram s
      actors = campaignActors c
      labels = setupLabels s
      deploys = [(from, at, cn, args, v) | SetupDeploy from at cn args v <- setupSteps s]
      varOf a = case lookup a labels of
        Just l -> "d_" <> sanitize l
        Nothing -> "d_" <> renderAddress a
      deployValue = sum [v | (_, _, _, _, v) <- deploys]
      actorBalance = maximum (0 : [n | SetupDeal a n <- setupSteps s, a `elem` actors])
      deployer = case actors of
        a : _ -> a
        [] -> 0
      deployedAddrs = [at | (_, at, _, _, _) <- deploys]
      addrE a
        | a `elem` deployedAddrs = varOf a
        | a == 0 = "address(0)"
        | otherwise = "address(uint160(" <> hexAddr a <> "))"
  deployLines <- traverse (deployLine w addrE varOf) deploys
  entries <- targetEntries w (campaignTargets c)
  let plain = [e | e <- entries, entryRole (entrySig e) == PlainEntry]
      props = [e | e <- entries, entryRole (entrySig e) == PropertyEntry]
      invs = [e | e <- entries, entryRole (entrySig e) == InvariantEntry]
      sends = sendTargets w (campaignTargets c)
  case props of
    e : _ -> Left ("property_* com argumentos não tem forma no harness: " <> entryContract e <> "."
                   <> entryName (entrySig e))
    [] -> pure ()
  let wrappers = uniqueNames (concatMap (wrapper varOf) plain <> map (sendWrapper varOf) sends)
      skipped = [entryContract e <> "." <> entryName (entrySig e) | e <- plain, null (wrapper varOf e)]
      invNames = uniqueNames [ (sanitize (entryContract e) <> "_" <> drop (length "invariant_") (entryName (entrySig e)), e)
                             | e <- invs ]
      harness = harnessSol deployLines wrappers invNames varOf
      tools = T.unpack (renderProgram sp)
  pure
    [ ("Tools.sol", tools)
    , ("Harness.sol", harness)
    , ("echidna.yaml", echidnaYaml hc deployer actors actorBalance deployValue)
    , ("medusa.json", renderJson (medusaJson hc deployer actors deployValue) <> "\n")
    , ("foundry.toml", foundryToml hc)
    , ("test/Solpbt.t.sol", foundryTest actors actorBalance deployValue (map fst invNames))
    , ("harness.json", renderJson (JObj
        [ ("functions", JInt (fromIntegral (length wrappers)))
        , ("invariants", JArr [JStr (entryContract e <> "." <> entryName (entrySig e)) | e <- invs])
        , ("skipped", JArr (map JStr skipped)) ]) <> "\n") ]

-- | Nomes únicos: o segundo com o mesmo nome ganha um sufixo.
uniqueNames :: [(String, a)] -> [(String, a)]
uniqueNames = go []
  where
    go _ [] = []
    go seen ((n, x) : rest) =
      let n' = head' [m | m <- n : [n <> "_" <> show i | i <- [2 :: Int ..]], m `notElem` seen]
      in (n', x) : go (n' : seen) rest
    head' (y : _) = y
    head' [] = ""

sanitize :: String -> String
sanitize = map (\ch -> if isAscii ch && (isAlphaNum ch || ch == '_') then ch else '_')

-- | A implantação de um contrato do roteiro no construtor do harness.
deployLine :: World -> (Address -> String) -> (Address -> String) -> (Address, Address, String, [Dval], Integer)
           -> Either String (Address, String, [String])
deployLine w addrE varOf (from, at, cn, args, v) = do
  ct <- maybe (Left ("contrato desconhecido: " <> cn)) Right (findContract cn w)
  let tys = constructorParams ct
  as <- traverse (uncurry (solValue addrE)) (zip tys args)
  let value = if v > 0 then "{value: " <> show v <> "}" else ""
  pure ( at
       , varOf at
       , [ "vm.prank(" <> lit from <> ");"
         , varOf at <> " = address(new " <> cn <> value <> "(" <> intercalate ", " as <> "));" ] )
  where
    lit a = "address(uint160(0x" <> showHex a "" <> "))"

-- | Um argumento de construtor como expressão Solidity. Os endereços de
-- contratos já implantados usam as variáveis do harness (o construtor só
-- recebe endereços de contratos implantados antes).
solValue :: (Address -> String) -> Ty -> Dval -> Either String String
solValue addr t d = case (t, d) of
  (TMem t', _) -> solValue addr t' d
  (TBool, DVal (VBool b)) -> Right (if b then "true" else "false")
  (TUint _, DVal (VInt z)) -> Right (show z)
  (TInt _, DVal (VInt z)) -> Right (if z < 0 then "(" <> show z <> ")" else show z)
  (TBytes m, DVal (VInt z)) ->
    let h = showHex z ""
    in Right ("bytes" <> show m <> "(hex\"" <> replicate (fromInteger (2 * m) - length h) '0' <> h <> "\")")
  (TAddress, DVal (VInt a)) -> Right (addr a)
  (TAddrPay, DVal (VInt a)) -> Right ("payable(" <> addr a <> ")")
  (TContract k, DVal (VInt a)) -> Right (k <> "(payable(" <> addr a <> "))")
  _ -> Left "argumento de construtor sem forma no harness (arrays e structs)"

-- | A função do harness que repassa uma função de um alvo, ou nada se um
-- parâmetro não tem tipo ABI simples (structs).
wrapper :: (Address -> String) -> Entry -> [(String, String)]
wrapper varOf e =
  case traverse paramType ps of
    Nothing -> []
    Just ts ->
      let sig = entryName s <> "(" <> intercalate "," canon <> ")"
          canon = [c | Just c <- map canonicalType ps]
          params = [ty <> " p" <> show i | (i, ty) <- zip [0 :: Int ..] ts]
          args = ["p" <> show i | i <- [0 .. length ts - 1]]
          payable = entryMutability s == Payable
          name = sanitize (drop 2 (varOf (entryAddress e))) <> "_" <> sanitize (entryName s)
          body =
            [ "    function " <> name <> "(" <> intercalate ", " params <> ") public" <> (if payable then " payable" else "") <> " {"
            , "        vm.prank(msg.sender);"
            , "        (bool ok, bytes memory ret) = " <> varOf (entryAddress e) <> ".call"
                <> (if payable then "{value: msg.value}" else "")
                <> "(abi.encodeWithSignature(" <> intercalate ", " (show sig : args) <> "));"
            , "        _solpbtResult(ok, ret);"
            , "    }" ]
      in [(name, unlines body)]
  where
    s = entrySig e
    ps = entryParams s
    paramType t = case t of
      TMem t' -> memType t'
      _ -> scalar t
    memType t = case t of
      TDArray et -> (<> "[] memory") <$> scalar et
      TArray et n -> (<> ("[" <> show n <> "] memory")) <$> scalar et
      _ -> scalar t
    scalar t = case t of
      TBool -> Just "bool"
      TUint n -> Just ("uint" <> show n)
      TInt n -> Just ("int" <> show n)
      TBytes m -> Just ("bytes" <> show m)
      TAddress -> Just "address"
      TAddrPay -> Just "address"
      TContract _ -> Just "address"
      TEnum _ _ -> Just "uint8"
      TDArray et -> (<> "[] memory") <$> scalar et
      _ -> Nothing

-- | O envio de ether (dados vazios) a um alvo com @receive@ ou @fallback@.
sendWrapper :: (Address -> String) -> SendTarget -> (String, String)
sendWrapper varOf st =
  let v = varOf (sendAddress st)
      name = sanitize (drop 2 v) <> "_send"
      payable = sendPayable st
  in ( name
     , unlines
         [ "    function " <> name <> "() public" <> (if payable then " payable" else "") <> " {"
         , "        vm.prank(msg.sender);"
         , "        (bool ok, bytes memory ret) = " <> v <> ".call" <> (if payable then "{value: msg.value}" else "") <> "(\"\");"
         , "        _solpbtResult(ok, ret);"
         , "    }" ] )

harnessSol :: [(Address, String, [String])] -> [(String, String)] -> [(String, Entry)]
           -> (Address -> String) -> String
harnessSol deploys wrappers invs varOf = unlines $
  [ "// SPDX-License-Identifier: UNLICENSED"
  , "pragma solidity ^0.8.27;"
  , ""
  , "// Harness gerado pelo solpbt-exp (F11c, ADR 0029): refaz a implantação da campanha e"
  , "// repassa as funções dos alvos, para que Echidna, Medusa e Foundry rodem a mesma campanha."
  , "import \"./Tools.sol\";"
  , ""
  , "interface SolpbtHevm {"
  , "    function prank(address) external;"
  , "}"
  , ""
  , "contract SolpbtHarness {"
  , "    SolpbtHevm private constant vm = SolpbtHevm(address(uint160(uint256(keccak256(\"hevm cheat code\")))));"
  , "    bool private solpbtAssertFailed;" ]
  <> [ "    address private " <> v <> ";" | v <- nub [v | (_, v, _) <- deploys] ]
  <> [ ""
     , "    constructor() payable {" ]
  <> [ "        " <> l | (_, _, ls) <- deploys, l <- ls ]
  <> [ "    }"
     , ""
     , "    /// Registra um Panic(0x01) (assert) devolvido por um alvo."
     , "    function _solpbtResult(bool ok, bytes memory ret) private {"
     , "        if (!ok && ret.length == 36 && bytes4(ret) == bytes4(0x4e487b71)) {"
     , "            uint256 code;"
     , "            assembly { code := mload(add(ret, 36)) }"
     , "            if (code == 1) solpbtAssertFailed = true;"
     , "        }"
     , "    }"
     , ""
     , "    function invariant_solpbtNoAssertFailure() public view returns (bool) {"
     , "        return !solpbtAssertFailed;"
     , "    }" ]
  <> concat [ ["", invariantFun n e] | (n, e) <- invs ]
  <> concat [ ["", init' body] | (_, body) <- wrappers ]
  <> [ "}" ]
  where
    init' = reverse . drop 1 . reverse  -- tira a última quebra de linha
    invariantFun n e =
      let target = entryContract e <> "(payable(" <> varOf (entryAddress e) <> "))"
          f = entryName (entrySig e)
      in if null (entryReturns (entrySig e))
           then "    function invariant_" <> n <> "() public view returns (bool) {\n"
                <> "        try " <> target <> "." <> f <> "() { return true; } catch { return false; }\n    }"
           else "    function invariant_" <> n <> "() public view returns (bool) {\n"
                <> "        try " <> target <> "." <> f <> "() returns (bool r) { return r; } catch { return false; }\n    }"

hexAddr :: Address -> String
hexAddr a = "0x" <> showHex a ""

echidnaYaml :: HarnessConfig -> Address -> [Address] -> Integer -> Integer -> String
echidnaYaml hc deployer actors balance value = unlines
  [ "# Gerado pelo solpbt-exp (F11c, ADR 0029)."
  , "testMode: property"
  , "prefix: \"invariant_\""
  , "testLimit: " <> show (hcCalls hc)
  , "seqLen: " <> show (hcMaxLength hc)
  , "workers: 1"
  , "stopOnFail: true"
  , "deployer: \"" <> hexAddr deployer <> "\""
  , "sender: [" <> intercalate ", " ["\"" <> hexAddr a <> "\"" | a <- actors] <> "]"
  , "balanceAddr: " <> show balance
  , "balanceContract: " <> show value
  , "maxValue: " <> show balance
  ]

medusaJson :: HarnessConfig -> Address -> [Address] -> Integer -> Json
medusaJson hc deployer actors value = JObj
  [ ("fuzzing", JObj
      [ ("workers", JInt 1)
      , ("workerResetLimit", JInt 50)
      , ("timeout", JInt 0)
      , ("testLimit", JInt (fromIntegral (hcCalls hc)))
      , ("shrinkLimit", JInt 5000)
      , ("callSequenceLength", JInt (fromIntegral (hcMaxLength hc)))
      , ("corpusDirectory", JStr "")
      , ("coverageEnabled", JBool True)
      , ("coverageFormats", JArr [])
      , ("targetContracts", JArr [JStr "SolpbtHarness"])
      , ("targetContractsBalances", JArr [JStr (hexAddr value) | value > 0])
      , ("deployerAddress", JStr (hexAddr deployer))
      , ("senderAddresses", JArr [JStr (hexAddr a) | a <- actors])
      , ("blockNumberDelayMax", JInt 60480)
      , ("blockTimestampDelayMax", JInt 604800)
      , ("transactionGasLimit", JInt 12500000)
      , ("testing", JObj
          [ ("stopOnFailedTest", JBool True)
          , ("stopOnFailedContractMatching", JBool False)
          , ("stopOnNoTests", JBool True)
          , ("testAllContracts", JBool False)
          , ("testViewMethods", JBool False)
          , ("verbosity", JInt 1)
          , ("assertionTesting", JObj [("enabled", JBool False)])
          , ("propertyTesting", JObj [("enabled", JBool True), ("testPrefixes", JArr [JStr "invariant_"])])
          , ("optimizationTesting", JObj [("enabled", JBool False), ("testPrefixes", JArr [JStr "optimize_"])]) ])
      , ("chainConfig", JObj
          [ ("codeSizeCheckDisabled", JBool True)
          , ("cheatCodes", JObj [("cheatCodesEnabled", JBool True), ("enableFFI", JBool False)])
          , ("skipAccountChecks", JBool True) ]) ])
  , ("compilation", JObj
      [ ("platform", JStr "crytic-compile")
      , ("platformConfig", JObj
          [ ("target", JStr "Harness.sol")
          , ("solcVersion", JStr "")
          , ("exportDirectory", JStr "")
          , ("args", JArr []) ]) ])
  , ("slither", JObj [("useSlither", JBool True), ("cachePath", JStr ""), ("args", JArr [])])
  , ("logging", JObj [("level", JStr "info"), ("logDirectory", JStr ""), ("noColor", JBool True)]) ]

foundryToml :: HarnessConfig -> String
foundryToml hc = unlines
  [ "# Gerado pelo solpbt-exp (F11c, ADR 0029)."
  , "[profile.default]"
  , "src = \".\""
  , "test = \"test\""
  , "out = \"out\""
  , "cache_path = \"cache\""
  , "libs = []"
  , "solc_version = \"0.8.39\""
  , ""
  , "[profile.default.invariant]"
  , "runs = " <> show ((hcCalls hc + hcMaxLength hc - 1) `div` hcMaxLength hc)
  , "depth = " <> show (hcMaxLength hc)
  , "fail_on_revert = false" ]

foundryTest :: [Address] -> Integer -> Integer -> [String] -> String
foundryTest actors balance value invs = unlines $
  [ "// SPDX-License-Identifier: UNLICENSED"
  , "pragma solidity ^0.8.27;"
  , ""
  , "// Gerado pelo solpbt-exp (F11c, ADR 0029): uma campanha de invariantes do Foundry sobre o"
  , "// harness, com os atores do solpbt como remetentes."
  , "import \"../Harness.sol\";"
  , ""
  , "interface SolpbtVm {"
  , "    function deal(address, uint256) external;"
  , "}"
  , ""
  , "contract SolpbtInvariants {"
  , "    SolpbtVm private constant vm = SolpbtVm(address(uint160(uint256(keccak256(\"hevm cheat code\")))));"
  , "    SolpbtHarness private harness;"
  , ""
  , "    function setUp() public {" ]
  <> [ "        vm.deal(address(uint160(" <> hexAddr a <> ")), " <> show balance <> ");" | a <- actors ]
  <> [ "        vm.deal(address(this), " <> show value <> ");" | value > 0 ]
  <> [ "        harness = new SolpbtHarness" <> (if value > 0 then "{value: " <> show value <> "}" else "") <> "();"
     , "    }"
     , ""
     , "    function targetContracts() public view returns (address[] memory a) {"
     , "        a = new address[](1);"
     , "        a[0] = address(harness);"
     , "    }"
     , ""
     , "    function targetSenders() public pure returns (address[] memory a) {"
     , "        a = new address[](" <> show (length actors) <> ");" ]
  <> [ "        a[" <> show i <> "] = address(uint160(" <> hexAddr x <> "));" | (i, x) <- zip [0 :: Int ..] actors ]
  <> [ "    }"
     , ""
     , "    /// Todas as propriedades numa campanha só (no Foundry, cada invariant_* é uma campanha)."
     , "    function invariant_solpbt() public view {"
     , "        require(harness.invariant_solpbtNoAssertFailure(), \"invariant_solpbtNoAssertFailure\");" ]
  <> [ "        require(harness.invariant_" <> n <> "(), \"invariant_" <> n <> "\");" | n <- invs ]
  <> [ "    }"
     , "}" ]
