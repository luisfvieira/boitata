-- | Exportação de um contraexemplo como teste Foundry (ADR 0023).
--
-- O teste refaz o roteiro da campanha ('SolPbt.PBT.Setup') no @setUp@ e os
-- passos do contraexemplo em @test_counterexample@, e termina conferindo a
-- propriedade que falhou: o teste falha enquanto o bug existir. Ele não
-- depende do forge-std: declara só os cheatcodes que usa (@prank@, @deal@,
-- @etch@, @warp@, @roll@, @prevrandao@).
--
-- Os contratos são implantados nos mesmos endereços que o interpretador
-- usou, como o @deployCodeTo@ do forge-std: o código de criação (com os
-- argumentos) é posto no endereço, executado por uma chamada do remetente e
-- trocado pelo código que o construtor devolve. Assim, endereços que
-- aparecem nos argumentos e no estado são os mesmos nas duas execuções.
--
-- No modo estrito, cada passo também compara o resultado com o do
-- interpretador (sucesso e dados de retorno ou de revert, codificados com
-- "SolPbt.PBT.Abi"); uma diferença reverte com @SolpbtStepDiffers@. É o
-- modo usado para confirmar no EVM os contraexemplos dos testes
-- (@tests/pbt@).
module SolPbt.PBT.Foundry
  ( ExportConfig (..)
  , ExportSource (..)
  , defaultExport
  , exportFoundry
  ) where

import Data.Char (isAlphaNum, isAscii, isDigit, isPrint, ord)
import Data.List (find, intercalate, isPrefixOf)
import Data.Word (Word8)
import qualified Data.Text as T
import Numeric (showHex)
import SolPbt.Core.Interp (Scontract (..))
import SolPbt.Core.World
import SolPbt.PBT
import SolPbt.PBT.Abi
import SolPbt.Syntax (renderProgram)

-- | De onde vêm os contratos do teste.
data ExportSource
  = InlineProgram
    -- ^ o programa da campanha, impresso pelo pretty-printer (F6) no próprio teste
  | ImportFiles [FilePath]
    -- ^ @import@ dos arquivos dados (caminhos como o Foundry os resolve); os
    -- contratos gerados (o atacante) são impressos no teste
  deriving (Eq, Show)

data ExportConfig = ExportConfig
  { exportSource :: ExportSource
  , exportName :: String        -- ^ nome do contrato de teste
  , exportStrict :: Bool        -- ^ comparar o resultado de cada passo com o interpretador
  }

defaultExport :: ExportConfig
defaultExport = ExportConfig InlineProgram "SolpbtCounterexample" False

-- | O teste Foundry de um relatório 'Failed'. 'Left' se o relatório não é
-- uma falha, se a campanha não tem roteiro ('fromSetup') ou se um valor não
-- tem forma Solidity.
exportFoundry :: ExportConfig -> Campaign -> Report -> Either String String
exportFoundry cfg c r = case r of
  Failed seed cx _ -> do
    s <- maybe (Left "a campanha não tem roteiro (use fromSetup)") Right (campaignSetup c)
    body <- testContract cfg c s cx
    let header = [ "// SPDX-License-Identifier: UNLICENSED"
                 , "pragma solidity ^0.8.27;"
                 , "" ]
        imports = case exportSource cfg of
          InlineProgram -> []
          ImportFiles fs -> ["import " <> strLit f <> ";" | f <- fs] <> [""]
        printed = case exportSource cfg of
          InlineProgram -> programText (setupProgram s)
          ImportFiles _ -> programText [k | k@(MkSContract n _ _ _ _ _ _ _ _ _ _ _) <- setupProgram s
                                          , n `elem` setupGenerated s]
        comment =
          [ "/// Contraexemplo encontrado pelo solpbt (semente " <> show seed <> ", sequência "
              <> show (cxRun cx) <> "): " <> renderFailure (cxFailure cx) <> "." ]
    pure (unlines (header <> imports <> vmInterface <> [""] <> printed <> comment <> body))
  _ -> Left "o relatório não é uma falha"

-- | Os contratos impressos, sem o cabeçalho (licença e pragma).
programText :: [Scontract] -> [String]
programText [] = []
programText cs = drop 2 (dropWhile (not . ("pragma" `isPrefixOf`)) ls) <> [""]
  where
    ls = lines (T.unpack (renderProgram cs))

vmInterface :: [String]
vmInterface =
  [ "interface SolpbtVm {"
  , "    function prank(address) external;"
  , "    function deal(address, uint256) external;"
  , "    function etch(address, bytes calldata) external;"
  , "    function warp(uint256) external;"
  , "    function roll(uint256) external;"
  , "    function prevrandao(bytes32) external;"
  , "}" ]

-- | Contexto da impressão: nomes dos endereços e o mundo (para os tipos).
data Ctx = Ctx
  { ctxNames :: [(Address, String)]
  , ctxWorld :: World
  , ctxLabels :: Labels
  }

addrExpr :: Ctx -> Address -> String
addrExpr ctx a = maybe (solAddress a) id (lookup a (ctxNames ctx))

-- | @C(payable(x))@: a conversão de um endereço para um tipo de contrato.
instanceExpr :: Ctx -> String -> Address -> String
instanceExpr ctx cn a = cn <> "(payable(" <> addrExpr ctx a <> "))"

testContract :: ExportConfig -> Campaign -> Setup -> Counterexample -> Either String [String]
testContract cfg c s cx = do
  let w0 = campaignWorld c
      contractNames = [n | MkSContract n _ _ _ _ _ _ _ _ _ _ _ <- setupProgram s]
      names = assignNames (contractNames <> [exportName cfg]) (campaignLabels c)
      ctx = Ctx names w0 (campaignLabels c)
      observer = case campaignActors c of
        a : _ -> a
        [] -> 0
      steps = cxSteps cx
      usesOk = any (needsResult . fst) steps
      needsResult st = case st of
        StepCall _ -> True
        StepSend {} -> True
        _ -> False
  setupLines <- concat <$> traverse (setupStep ctx) (setupSteps s)
  stepLines <- concat <$> traverse (uncurry (stepLines' ctx)) (zip [1 ..] steps)
  let (final, checkBody) =
        finalCheck ctx (campaignInvariants c) (finalWorld c cx) observer (length steps) (cxFailure cx)
  let setupUsesOk = any isCallStep (setupSteps s)
      isCallStep st = case st of
        SetupCall {} -> True
        SetupSend {} -> True
        _ -> False
      constants =
        [ "    SolpbtVm private constant vm = SolpbtVm(address(uint160(uint256(keccak256(\"hevm cheat code\")))));" ]
        <> [ "    address private constant " <> n <> " = " <> solAddress a <> ";" | (a, n) <- names ]
  pure $
    [ "contract " <> exportName cfg <> " {" ]
    <> constants
    <> [ "" | exportStrict cfg ]
    <> [ "    error SolpbtStepDiffers(uint256 step, bool ok, bytes ret);" | exportStrict cfg ]
    <> [ ""
       , "    function setUp() public {" ]
    <> [ "        bool ok;" | setupUsesOk ]
    <> setupLines
    <> [ "    }"
       , ""
       , "    function test_counterexample() public {" ]
    <> (if usesOk || checkBody /= Nothing then ["        bool ok;", "        bytes memory ret;"] else [])
    <> stepLines
    <> final
    <> [ "    }" ]
    <> maybe [] (\b ->
         [ ""
         , "    /// A propriedade violada no fim do contraexemplo (um revert também a viola)."
         , "    function solpbtCheck() external returns (bool) " <> "{" ]
         <> b
         <> [ "    }" ]) checkBody
    <> [ ""
       , "    function _deploy(address from, address where, bytes memory init, uint256 value) private {"
       , "        vm.etch(where, init);"
       , "        vm.prank(from);"
       , "        (bool ok, bytes memory runtime) = where.call{value: value}(\"\");"
       , "        require(ok, \"solpbt: falha na implanta\\u00e7\\u00e3o\");"
       , "        vm.etch(where, runtime);"
       , "    }" ]
    <> (if exportStrict cfg
          then [ ""
               , "    function _check(uint256 step, bool ok, bytes memory ret, bool wantOk, bytes memory want) private pure {"
               , "        if (ok != wantOk || keccak256(ret) != keccak256(want)) revert SolpbtStepDiffers(step, ok, ret);"
               , "    }" ]
          else [])
    <> [ "}" ]
  where
    stepLines' ctx i (st, o) = stepCode cfg ctx (campaignLabels c) i st o

-- * Nomes

-- | Identificadores Solidity para os endereços com rótulo: o rótulo
-- saneado, sem colidir com palavras reservadas, nomes de contratos, os nomes
-- do teste nem outro rótulo.
assignNames :: [String] -> Labels -> [(Address, String)]
assignNames reserved = go []
  where
    go acc [] = reverse acc
    go acc ((a, l) : rest)
      | a `elem` map fst acc = go acc rest
      | otherwise = go ((a, fresh (map snd acc) (sanitize l)) : acc) rest
    fresh used n = head' [x | x <- n : [n <> "_" <> show i | i <- [2 :: Int ..]], ok used x]
    ok used x = x `notElem` used && x `notElem` reserved && x `notElem` keywords
    head' (x : _) = x
    head' [] = "addr"
    sanitize l =
      let t = map (\ch -> if isAscii ch && (isAlphaNum ch || ch == '_') then ch else '_') l
      in case t of
           [] -> "addr"
           ch : _ | isDigit ch -> "a_" <> t
           _ -> t

keywords :: [String]
keywords = words
  "abstract address after alias anonymous apply as assembly auto bool break byte bytes calldata \
  \case catch constant constructor continue contract copyof default define delete do else emit \
  \enum error event external fallback false final for function gwei hex if immutable implements \
  \import in indexed inline interface internal is let library macro mapping match memory modifier \
  \mutable new null of override partial payable pragma private promise public pure receive \
  \reference relocatable return returns revert sealed seconds sizeof static storage string struct \
  \super supports switch this throw true try type typedef typeof unchecked unicode using var view \
  \virtual wei while block msg tx abi now vm ok ret setUp test_counterexample _deploy _check \
  \require assert selfdestruct keccak256 sha256 ripemd160 ecrecover addmod mulmod gasleft blockhash \
  \int uint ether days hours minutes weeks years at layout transient solpbtCheck"

-- * Valores

-- | Um argumento como expressão Solidity, de acordo com o tipo do parâmetro
-- de uma função do contrato @cn@; 'Nothing' para arrays e structs (a
-- chamada usa então os dados codificados).
solArg :: Ctx -> String -> Ty -> Dval -> Maybe String
solArg ctx cn t d = case (t, d) of
  (TMem t', _) -> solArg ctx cn t' d
  (TBool, DVal (VBool b)) -> Just (if b then "true" else "false")
  (TUint n, DVal (VInt z))
    | z == 2 ^ n - 1 -> Just ("type(uint" <> show n <> ").max")
    | otherwise -> Just (show z)
  (TInt n, DVal (VInt z))
    | z == -(2 ^ (n - 1)) -> Just ("type(int" <> show n <> ").min")
    | otherwise -> Just (show z)
  (TBytes m, DVal (VInt z)) -> Just ("bytes" <> show m <> "(uint" <> show (8 * m) <> "(0x" <> showHex z "" <> "))")
  (TAddress, DVal (VInt a)) -> Just (addrExpr ctx a)
  (TAddrPay, DVal (VInt a)) -> Just ("payable(" <> addrExpr ctx a <> ")")
  (TContract k, DVal (VInt a)) -> Just (instanceExpr ctx k a)
  (TEnum e _, DVal (VInt z)) -> Just (cn <> "." <> e <> "(" <> show z <> ")")
  _ -> Nothing

-- | Os dados de uma chamada à função @f@ do contrato @cn@.
callData :: Ctx -> String -> EntrySig -> [Dval] -> Either String String
callData ctx cn sig args = case traverse (uncurry (solArg ctx cn)) (zip (entryParams sig) args) of
  Just as | length as == length args ->
    Right ("abi.encodeCall(" <> cn <> "." <> entryName sig <> ", (" <> intercalate ", " as <> "))")
  _ -> case abiEncode (entryParams sig) args of
    Just bs -> Right ("bytes.concat(" <> cn <> "." <> entryName sig <> ".selector, hex\"" <> hexBytes bs <> "\")")
    Nothing -> Left ("argumentos sem codificação ABI em " <> cn <> "." <> entryName sig)

valueOpt :: Integer -> String
valueOpt 0 = ""
valueOpt v = "{value: " <> show v <> "}"

-- * Roteiro

setupStep :: Ctx -> SetupStep -> Either String [String]
setupStep ctx st = case st of
  SetupBlock t n r ->
    Right [ ind ("vm.warp(" <> show t <> ");"), ind ("vm.roll(" <> show n <> ");")
          , ind ("vm.prevrandao(bytes32(uint256(" <> show r <> ")));") ]
  SetupDeal a n -> Right [ind ("vm.deal(" <> addrExpr ctx a <> ", " <> show n <> ");")]
  SetupDeploy from at cn args v -> do
    ct <- maybe (Left ("contrato desconhecido: " <> cn)) Right (findContract cn (ctxWorld ctx))
    initCode <- case args of
      [] -> Right ("type(" <> cn <> ").creationCode")
      _ -> case abiEncode (constructorParams ct) args of
        Just bs -> Right ("bytes.concat(type(" <> cn <> ").creationCode, hex\"" <> hexBytes bs <> "\")")
        Nothing -> Left ("argumentos do construtor de " <> cn <> " sem codificação ABI")
    Right [ ind ("// " <> cn <> "(" <> intercalate ", " (zipWith (renderArg (ctxLabels ctx)) (constructorParams ct) args) <> ")" <> valueNote v)
          , ind ("_deploy(" <> addrExpr ctx from <> ", " <> addrExpr ctx at <> ", " <> initCode <> ", " <> show v <> ");") ]
  SetupCall from to f args v -> do
    (cn, sig) <- entryAt ctx to f
    dat <- callData ctx cn sig args
    Right [ ind ("vm.prank(" <> addrExpr ctx from <> ");")
          , ind ("(ok, ) = " <> addrExpr ctx to <> ".call" <> valueOpt v <> "(" <> dat <> ");")
          , ind ("require(ok, " <> strLit ("solpbt: chamada do preparo: " <> f) <> ");") ]
  SetupSend from to v ->
    Right [ ind ("vm.prank(" <> addrExpr ctx from <> ");")
          , ind ("(ok, ) = " <> addrExpr ctx to <> ".call" <> valueOpt v <> "(\"\");")
          , ind "require(ok, \"solpbt: envio do preparo\");" ]
  where
    valueNote 0 = ""
    valueNote v = " com " <> show v <> " wei"

entryAt :: Ctx -> Address -> String -> Either String (String, EntrySig)
entryAt ctx a f = do
  cn <- maybe (Left ("sem contrato em " <> renderAddress a)) Right (codeAt a (ctxWorld ctx))
  ct <- maybe (Left ("contrato desconhecido: " <> cn)) Right (findContract cn (ctxWorld ctx))
  case find (\s -> entryName s == f && entryKind s == FunctionEntry) (externalInterface ct) of
    Just s -> Right (cn, s)
    Nothing -> Left (cn <> " não tem a função " <> f)

-- * Passos

stepCode :: ExportConfig -> Ctx -> Labels -> Int -> Step -> Outcome -> Either String [String]
stepCode cfg ctx ls i st o = do
  body <- case st of
    StepCall (Call from e args v) -> do
      dat <- callData ctx (entryContract e) (entrySig e) args
      expected <- expectation (entryReturns (entrySig e))
      Right ( [ ind ("vm.prank(" <> addrExpr ctx from <> ");")
              , ind ("(ok, ret) = " <> addrExpr ctx (entryAddress e) <> ".call" <> valueOpt v <> "(" <> dat <> ");") ]
              <> expected )
    StepSend from t v -> do
      expected <- expectation []
      Right ( [ ind ("vm.prank(" <> addrExpr ctx from <> ");")
              , ind ("(ok, ret) = " <> addrExpr ctx (sendAddress t) <> ".call" <> valueOpt v <> "(\"\");") ]
              <> expected )
    StepWarp d -> Right [ind ("vm.warp(block.timestamp + " <> show d <> ");")]
    StepRoll d -> Right [ind ("vm.roll(block.number + " <> show d <> ");")]
    StepRandao r -> Right [ind ("vm.prevrandao(bytes32(uint256(" <> show r <> ")));")]
  Right (ind ("// " <> show i <> ". " <> renderStep ls st <> "  ⇒ " <> renderOutcome o) : body)
  where
    expectation rets
      | not (exportStrict cfg) = Right []
      | otherwise = case o of
          Success rs -> case abiEncode rets rs of
            Just bs -> Right [checkLine "true" (hexLit bs)]
            Nothing -> Left ("resultado sem codificação ABI no passo " <> show i)
          Reverted rv -> case revertData rv of
            Just (RawData bs) -> Right [checkLine "false" (hexLit bs)]
            Just (SelectorData sig bs) ->
              Right [checkLine "false" ("bytes.concat(bytes4(keccak256(" <> strLit sig <> ")), " <> hexLit bs <> ")")]
            Nothing -> Left ("revert sem codificação ABI no passo " <> show i)
          Invalid -> Right [checkLine "false" "\"\""]
          OutOfFuel -> Right [ind "// o interpretador esgotou o fuel: resultado não conferido"]
    checkLine okv want = ind ("_check(" <> show i <> ", ok, ret, " <> okv <> ", " <> want <> ");")

hexLit :: [Word8] -> String
hexLit [] = "\"\""
hexLit bs = "hex\"" <> hexBytes bs <> "\""

-- | A conferência final: a propriedade que o contraexemplo viola. Os
-- invariantes são conferidos por uma chamada a @solpbtCheck@ (um revert
-- também os viola, como numa função @invariant_*@); devolve as linhas do
-- teste e o corpo de @solpbtCheck@, se houver.
finalCheck :: Ctx -> [Invariant] -> World -> Address -> Int -> Failure -> ([String], Maybe [String])
finalCheck ctx invs wFinal observer n f = case f of
  InvariantBroken name -> case find ((== name) . invariantName) invs of
    Just (Invariant _ _ (Just sol)) -> viaCheck name [ind ("return " <> sol wFinal <> ";")]
    _ -> ( [ ind ("// aqui o invariante Haskell \"" <> name <> "\" é falso; ele não tem forma Solidity")
           , ind "// (invariantSolidity), então o teste só reproduz a sequência" ]
         , Nothing )
  SolidityInvariantBroken a cn fn ->
    viaCheck (cn <> "." <> fn <> "()")
      [ ind ("vm.prank(" <> addrExpr ctx observer <> ");")
      , ind ("return " <> instanceExpr ctx cn a <> "." <> fn <> "();") ]
  PropertyFalsified cn fn ->
    ( [ ind ("require(!ok || abi.decode(ret, (bool)), " <> strLit ("solpbt: propriedade falsa: " <> cn <> "." <> fn) <> ");") ]
    , Nothing )
  PanicRaised code ->
    ( [ ind ("require(ok || keccak256(ret) != keccak256(abi.encodeWithSignature(\"Panic(uint256)\", uint256("
             <> show code <> "))), " <> strLit ("solpbt: Panic(0x" <> showHex code "" <> ") no passo " <> show n) <> ");") ]
    , Nothing )
  where
    viaCheck name body =
      ( [ ind "(ok, ret) = address(this).call(abi.encodeCall(this.solpbtCheck, ()));"
        , ind ("require(ok && abi.decode(ret, (bool)), " <> strLit ("solpbt: invariante quebrado: " <> name) <> ");") ]
      , Just body )

ind :: String -> String
ind = ("        " <>)

-- | Um literal de string Solidity: ASCII imprimível, com escapes para o resto.
strLit :: String -> String
strLit s = "\"" <> concatMap esc s <> "\""
  where
    esc '"' = "\\\""
    esc '\\' = "\\\\"
    esc ch
      | isAscii ch && isPrint ch = [ch]
      | ord ch < 0x10000 = "\\u" <> pad4 (showHex (ord ch) "")
      | otherwise = "?"
    pad4 x = replicate (4 - length x) '0' <> x
