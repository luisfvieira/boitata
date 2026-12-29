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
-- "SolPbt.PBT.Abi") e os logs com os eventos que o interpretador emitiu; uma
-- diferença reverte com @BoitataStepDiffers@ ou @BoitataLogDiffers@. É o
-- modo usado para confirmar no EVM os contraexemplos dos testes
-- (@tests/pbt@).
--
-- 'exportReplay' escreve, para o teste diferencial (F9, ADR 0024), um teste
-- que refaz uma sequência qualquer no modo estrito e confere no fim os
-- saldos e os getters dos alvos: ele passa se o EVM concorda com o
-- interpretador em tudo.
module SolPbt.PBT.Foundry
  ( ExportConfig (..)
  , ExportSource (..)
  , defaultExport
  , exportFoundry
  , exportReplay
  , getterProbes
  ) where

import Data.Char (isAlphaNum, isAscii, isDigit, isPrint, ord)
import Data.List (find, intercalate, isPrefixOf, nub)
import Data.Word (Word8)
import qualified Data.Text as T
import Numeric (showHex)
import SolPbt.Core.Interp (Scontract (..), Sprogram (..), Svar_decl (..), baseName, contractsOf, programOf)
import SolPbt.Core.Utf8 (decodeUtf8, renderStringLit)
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
defaultExport = ExportConfig InlineProgram "BoitataCounterexample" False

-- | O teste Foundry de um relatório 'Failed'. 'Left' se o relatório não é
-- uma falha, se a campanha não tem roteiro ('fromSetup') ou se um valor não
-- tem forma Solidity.
exportFoundry :: ExportConfig -> Campaign -> Report -> Either String String
exportFoundry cfg c0 r = case r of
  Failed seed cx _ -> do
    let c = counterexampleCampaign c0 cx
    s <- maybe (Left "a campanha não tem roteiro (use fromSetup)") Right (campaignSetup c)
    let ctx = mkCtx cfg c s
        observer = case campaignActors c of
          a : _ -> a
          [] -> 0
        steps = withEvents (campaignWorld c) (map fst (cxSteps cx))
        (final, checkBody) =
          finalCheck ctx (campaignInvariants c) (finalWorld c cx) observer (length steps) (cxFailure cx)
        comment =
          [ "/// Contraexemplo encontrado pelo Boitatá (semente " <> show seed <> ", sequência "
              <> show (cxRun cx) <> "): " <> renderFailure (cxFailure cx) <> "." ]
    body <- testContract cfg c s ctx "test_counterexample" steps final checkBody
    pure (fileText cfg s comment body)
  _ -> Left "o relatório não é uma falha"

-- | Um teste que refaz os passos dados a partir do mundo inicial da campanha,
-- sempre no modo estrito, e termina conferindo os saldos dos atores e dos
-- alvos e os getters dos alvos ('getterProbes'), cada um como um passo com o
-- resultado do interpretador. O teste passa se o EVM concorda com o
-- interpretador em todos os passos (teste diferencial, ADR 0024).
exportReplay :: ExportConfig -> Campaign -> [Step] -> Either String String
exportReplay cfg0 c xs = do
  s <- maybe (Left "a campanha não tem roteiro (use fromSetup)") Right (campaignSetup c)
  let cfg = cfg0 {exportStrict = True}
      ctx = mkCtx cfg c s
      steps = withEvents (campaignWorld c) xs
      wEnd = foldl (\w x -> snd (runStep x w)) (campaignWorld c) xs
      probes = withEvents wEnd (getterProbes wEnd (campaignTargets c) (campaignActors c) xs)
      accounts = nub (campaignActors c <> campaignTargets c)
      balances =
        [ ind "// saldos no fim da sequência" ]
        <> [ ind ("_balance(" <> addrExpr ctx a <> ", " <> show (etherBalance a wEnd) <> ");") | a <- accounts ]
      numbered = steps <> probes
      comment =
        [ "/// Teste diferencial do Boitatá: " <> show (length steps) <> " passos e "
            <> show (length probes) <> " leituras de getters, cada um com o resultado do interpretador." ]
  body <- testContract cfg c s ctx "test_replay" numbered balances Nothing
  pure (fileText cfg s comment body)

-- | Os passos com o resultado e os eventos de cada um, a partir do mundo dado.
withEvents :: World -> [Step] -> [(Step, Outcome, [Event])]
withEvents _ [] = []
withEvents w (x : xs) =
  let (o, w') = runStep x w
      evs = case x of
        StepCall _ -> lastEvents w'
        StepSend {} -> lastEvents w'
        _ -> []
  in (x, o, evs) : withEvents w' xs

-- | Leituras dos getters dos alvos no mundo dado, como chamadas do primeiro
-- ator: cada getter com até 12 combinações de chaves (endereços dos atores e
-- dos alvos, inteiros pequenos e os usados nos passos).
getterProbes :: World -> [Address] -> [Address] -> [Step] -> [Step]
getterProbes w targets actors xs =
  [ StepCall (Call reader (Entry a n sig) args 0)
  | a <- targets
  , Just n <- [codeAt a w]
  , Just ct <- [findContract n w]
  , sig <- externalInterface ct
  , entryKind sig == GetterEntry
  , args <- take 12 (mapM keysFor (entryParams sig)) ]
  where
    reader = case actors of
      r : _ -> r
      [] -> 0
    used = take 4 (nub [z | StepCall cl <- xs, DVal (VInt z) <- callArgs cl, z >= 0, z < 2 ^ (64 :: Int)])
    keysFor t = case t of
      TMem t' -> keysFor t'
      TBool -> [DVal (VBool False), DVal (VBool True)]
      TAddress -> addrs
      TAddrPay -> addrs
      TContract _ -> addrs
      TUint n -> [DVal (VInt z) | z <- nub ([0, 1, 2] <> used), z < 2 ^ n]
      TInt n -> [DVal (VInt z) | z <- nub ([0, 1, -1] <> used), z < 2 ^ (n - 1)]
      TBytes m -> [DVal (VInt z) | z <- [0, 1], z < 2 ^ (8 * m)]
      TEnum _ k -> [DVal (VInt z) | z <- [0 .. min 1 (k - 1)]]
      TString -> map (DVal . VStr) ("" : take 3 strs)
      _ -> []
    strs = nub [x | StepCall cl <- xs, DVal (VStr x) <- callArgs cl, not (null x)]
    addrs = map (DVal . VInt) (nub (actors <> targets))

-- | O arquivo do teste: cabeçalho, @import@s ou o programa impresso, a
-- interface dos cheatcodes e o contrato de teste.
fileText :: ExportConfig -> Setup -> [String] -> [String] -> String
fileText cfg s comment body = unlines (header <> imports <> vmInterface (exportStrict cfg) <> [""] <> printed <> comment <> body)
  where
    header = [ "// SPDX-License-Identifier: UNLICENSED"
             , "pragma solidity ^0.8.27;"
             , "" ]
    imports = case exportSource cfg of
      InlineProgram -> []
      ImportFiles fs -> ["import " <> strLit f <> ";" | f <- fs] <> [""]
    printed = case exportSource cfg of
      InlineProgram -> programText (setupProgram s)
      ImportFiles _ -> programText (programOf [ k | k@(MkSContract n _ _ _ _ _ _ _ _ _ _ _) <- contractsOf (setupProgram s)
                                                 , n `elem` setupGenerated s ])

-- | O programa impresso, sem o cabeçalho (licença e pragma).
programText :: Sprogram -> [String]
programText (MkSProgram [] [] [] [] []) = []
programText p = drop 2 (dropWhile (not . ("pragma" `isPrefixOf`)) ls) <> [""]
  where
    ls = lines (T.unpack (renderProgram p))

vmInterface :: Bool -> [String]
vmInterface strict =
  [ "interface BoitataVm {" ]
  <> [ "    struct Log { bytes32[] topics; bytes data; address emitter; }" | strict ]
  <> [ "    function prank(address) external;"
     , "    function deal(address, uint256) external;"
     , "    function etch(address, bytes calldata) external;"
     , "    function warp(uint256) external;"
     , "    function roll(uint256) external;"
     , "    function prevrandao(bytes32) external;" ]
  <> [ "    function recordLogs() external;" | strict ]
  <> [ "    function getRecordedLogs() external returns (Log[] memory);" | strict ]
  <> [ "}" ]

-- | Contexto da impressão: nomes dos endereços e o mundo (para os tipos).
data Ctx = Ctx
  { ctxNames :: [(Address, String)]
  , ctxWorld :: World
  , ctxLabels :: Labels
  , ctxVariables :: [(String, String)]
    -- ^ contrato e nome das variáveis declaradas (estado, constantes e
    -- imutáveis): os getters delas não são membros do tipo do contrato
  }

addrExpr :: Ctx -> Address -> String
addrExpr ctx a = maybe (solAddress a) id (lookup a (ctxNames ctx))

-- | @C(payable(x))@: a conversão de um endereço para um tipo de contrato.
instanceExpr :: Ctx -> String -> Address -> String
instanceExpr ctx cn a = cn <> "(payable(" <> addrExpr ctx a <> "))"

mkCtx :: ExportConfig -> Campaign -> Setup -> Ctx
mkCtx cfg c s =
  let contractNames = [n | MkSContract n _ _ _ _ _ _ _ _ _ _ _ <- contractsOf (setupProgram s)]
      names = assignNames (contractNames <> [exportName cfg]) (campaignLabels c)
      vars = [(n, v) | MkSContract n _ _ vs _ _ _ _ _ _ _ _ <- contractsOf (setupProgram s), MkSVar v _ _ _ _ <- vs]
  in Ctx names (campaignWorld c) (campaignLabels c) vars

-- | O contrato de teste: o roteiro no @setUp@ e, na função @testName@, os
-- passos numerados seguidos das linhas finais; @checkBody@ é o corpo de
-- @boitataCheck@, se houver.
testContract :: ExportConfig -> Campaign -> Setup -> Ctx -> String -> [(Step, Outcome, [Event])]
             -> [String] -> Maybe [String] -> Either String [String]
testContract cfg c s ctx testName steps final checkBody = do
  let names = ctxNames ctx
      strict = exportStrict cfg
      usesOk = any (needsResult . fst3) steps
      usesLogs = strict && usesOk
      fst3 (x, _, _) = x
      needsResult st = case st of
        StepCall _ -> True
        StepSend {} -> True
        _ -> False
  setupLines <- concat <$> traverse (setupStep ctx) (setupSteps s)
  stepLines <- concat <$> traverse (\(i, (st, o, evs)) -> stepCode cfg ctx (campaignLabels c) i st o evs) (zip [1 ..] steps)
  let setupUsesOk = any isCallStep (setupSteps s)
      isCallStep st = case st of
        SetupCall {} -> True
        SetupSend {} -> True
        _ -> False
      constants =
        [ "    BoitataVm private constant vm = BoitataVm(address(uint160(uint256(keccak256(\"hevm cheat code\")))));" ]
        <> [ "    address private constant " <> n <> " = " <> solAddress a <> ";" | (a, n) <- names ]
  pure $
    [ "contract " <> exportName cfg <> " {" ]
    <> constants
    <> (if strict
          then [ ""
               , "    error BoitataStepDiffers(uint256 step, bool ok, bytes ret);"
               , "    error BoitataLogCountDiffers(uint256 step, uint256 count);"
               , "    error BoitataLogDiffers(uint256 step, uint256 index);"
               , "    error BoitataBalanceDiffers(address account, uint256 balance);" ]
          else [])
    <> [ ""
       , "    function setUp() public {" ]
    <> [ "        bool ok;" | setupUsesOk ]
    <> setupLines
    <> [ "    }"
       , ""
       , "    function " <> testName <> "() public {" ]
    <> (if usesOk || checkBody /= Nothing then ["        bool ok;", "        bytes memory ret;"] else [])
    <> [ "        BoitataVm.Log[] memory logs;" | usesLogs ]
    <> stepLines
    <> final
    <> [ "    }" ]
    <> maybe [] (\b ->
         [ ""
         , "    /// A propriedade violada no fim do contraexemplo (um revert também a viola)."
         , "    function boitataCheck() external returns (bool) " <> "{" ]
         <> b
         <> [ "    }" ]) checkBody
    <> [ ""
       , "    function _deploy(address from, address where, bytes memory init, uint256 value) private {"
       , "        vm.etch(where, init);"
       , "        vm.prank(from);"
       , "        (bool ok, bytes memory runtime) = where.call{value: value}(\"\");"
       , "        require(ok, \"boitata: falha na implanta\\u00e7\\u00e3o\");"
       , "        vm.etch(where, runtime);"
       , "    }" ]
    <> (if strict
          then [ ""
               , "    function _check(uint256 step, bool ok, bytes memory ret, bool wantOk, bytes memory want) private pure {"
               , "        if (ok != wantOk || keccak256(ret) != keccak256(want)) revert BoitataStepDiffers(step, ok, ret);"
               , "    }"
               , ""
               , "    function _logCount(uint256 step, BoitataVm.Log[] memory logs, uint256 n) private pure {"
               , "        if (logs.length != n) revert BoitataLogCountDiffers(step, logs.length);"
               , "    }"
               , ""
               , "    function _log(uint256 step, uint256 k, BoitataVm.Log memory l, address emitter, bytes32[] memory topics, bytes memory data) private pure {"
               , "        if (l.emitter != emitter || keccak256(abi.encode(l.topics)) != keccak256(abi.encode(topics))"
               , "            || keccak256(l.data) != keccak256(data)) revert BoitataLogDiffers(step, k);"
               , "    }"
               , ""
               , "    function _balance(address account, uint256 want) private view {"
               , "        if (account.balance != want) revert BoitataBalanceDiffers(account, account.balance);"
               , "    }" ]
               <> concatMap topicsHelper [1 .. 4]
          else [])
    <> [ "}" ]
  where
    topicsHelper :: Int -> [String]
    topicsHelper k =
      [ ""
      , "    function _topics(" <> intercalate ", " ["bytes32 t" <> show i | i <- [0 .. k - 1]]
          <> ") private pure returns (bytes32[] memory ts) {"
      , "        ts = new bytes32[](" <> show k <> ");" ]
      <> [ "        ts[" <> show i <> "] = t" <> show i <> ";" | i <- [0 .. k - 1] ]
      <> [ "    }" ]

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
  \int uint ether days hours minutes weeks years at layout transient boitataCheck logs test_replay _log _logCount _balance _topics"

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
  (TBytes m, DVal (VInt z)) ->
    let h = showHex z ""
    in Just ("bytes" <> show m <> "(hex\"" <> replicate (fromInteger (2 * m) - length h) '0' <> h <> "\")")
  (TAddress, DVal (VInt a)) -> Just (addrExpr ctx a)
  (TAddrPay, DVal (VInt a)) -> Just ("payable(" <> addrExpr ctx a <> ")")
  (TContract k, DVal (VInt a)) -> Just (instanceExpr ctx k a)
  -- O nome do enum é canônico: @C.E@, ou @E@ de nível de arquivo (ADR 0033).
  (TEnum e _, DVal (VInt z)) -> Just (e <> "(" <> show z <> ")")
  -- Um literal só converte para @string@ se for UTF-8 válido; os demais bytes
  -- vão nos dados codificados.
  (TString, DVal (VStr x)) | Just _ <- decodeUtf8 x -> Just (renderStringLit x)
  _ -> Nothing

-- | Os dados de uma chamada à função @f@ do contrato @cn@. Um getter não é
-- membro do tipo do contrato no Solidity (@C.x@ não existe), então a chamada
-- a ele usa a assinatura canônica.
callData :: Ctx -> String -> EntrySig -> [Dval] -> Either String String
callData ctx cn sig args = case traverse (uncurry (solArg ctx cn)) (zip (entryParams sig) args) of
  Just as | length as == length args -> case kind of
    FunctionEntry ->
      Right ("abi.encodeCall(" <> cn <> "." <> entryName sig <> ", (" <> intercalate ", " as <> "))")
    GetterEntry -> do
      canon <- signature
      Right ("abi.encodeWithSignature(" <> intercalate ", " (strLit canon : as) <> ")")
  _ -> case abiEncode (entryParams sig) args of
    Just bs -> case kind of
      FunctionEntry -> Right ("bytes.concat(" <> cn <> "." <> entryName sig <> ".selector, hex\"" <> hexBytes bs <> "\")")
      GetterEntry -> do
        canon <- signature
        Right ("bytes.concat(bytes4(keccak256(" <> strLit canon <> ")), hex\"" <> hexBytes bs <> "\")")
    Nothing -> Left ("argumentos sem codificação ABI em " <> cn <> "." <> entryName sig)
  where
    kind
      | (cn, entryName sig) `elem` ctxVariables ctx = GetterEntry
      | otherwise = entryKind sig
    signature = case traverse canonicalType (entryParams sig) of
      Just ts -> Right (entryName sig <> "(" <> intercalate "," ts <> ")")
      Nothing -> Left ("getter sem assinatura canônica: " <> cn <> "." <> entryName sig)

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
          , ind ("require(ok, " <> strLit ("boitata: chamada do preparo: " <> f) <> ");") ]
  SetupSend from to v ->
    Right [ ind ("vm.prank(" <> addrExpr ctx from <> ");")
          , ind ("(ok, ) = " <> addrExpr ctx to <> ".call" <> valueOpt v <> "(\"\");")
          , ind "require(ok, \"boitata: envio do preparo\");" ]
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

stepCode :: ExportConfig -> Ctx -> Labels -> Int -> Step -> Outcome -> [Event] -> Either String [String]
stepCode cfg ctx ls i st o evs = do
  body <- case st of
    StepCall (Call from e args v) -> do
      dat <- callData ctx (entryContract e) (entrySig e) args
      expected <- expectation (entryReturns (entrySig e))
      logLines <- logChecks
      Right ( record
              <> [ ind ("vm.prank(" <> addrExpr ctx from <> ");")
                 , ind ("(ok, ret) = " <> addrExpr ctx (entryAddress e) <> ".call" <> valueOpt v <> "(" <> dat <> ");") ]
              <> expected <> logLines )
    StepSend from t v -> do
      expected <- expectation []
      logLines <- logChecks
      Right ( record
              <> [ ind ("vm.prank(" <> addrExpr ctx from <> ");")
                 , ind ("(ok, ret) = " <> addrExpr ctx (sendAddress t) <> ".call" <> valueOpt v <> "(\"\");") ]
              <> expected <> logLines )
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
    strict = exportStrict cfg && o /= OutOfFuel
    record = [ind "vm.recordLogs();" | strict]
    logChecks
      | not strict = Right []
      | otherwise = do
          ls' <- traverse (uncurry logCheck) (zip [0 :: Int ..] evs)
          Right ( [ ind "logs = vm.getRecordedLogs();"
                  , ind ("_logCount(" <> show i <> ", logs, " <> show (length evs) <> ");") ]
                  <> ls' )
    logCheck k (Event emitter n ds) = do
      cn <- maybe (Left ("sem contrato em " <> renderAddress emitter)) Right (codeAt emitter (ctxWorld ctx))
      ct <- maybe (Left ("contrato desconhecido: " <> cn)) Right (findContract cn (ctxWorld ctx))
      (sig, topics, dat) <- case nub [enc | (n', ps) <- contractEvents ct, n' == n, Just enc <- [eventEncoding (baseName n) ps ds]] of
        [enc] -> Right enc
        [] -> Left ("evento sem codificação ABI no passo " <> show i <> ": " <> cn <> "." <> n)
        _ -> Left ("evento ambíguo no passo " <> show i <> ": " <> cn <> "." <> n)
      let topicExpr t = case t of
            TopicWord bs -> "bytes32(hex\"" <> hexBytes bs <> "\")"
            TopicHash bs -> "keccak256(" <> hexLit bs <> ")"
          allTopics = ("keccak256(" <> strLit sig <> ")") : map topicExpr topics
      Right (ind ("_log(" <> show i <> ", " <> show k <> ", logs[" <> show k <> "], " <> addrExpr ctx emitter
                  <> ", _topics(" <> intercalate ", " allTopics <> "), " <> hexLit dat <> ");"))

hexLit :: [Word8] -> String
hexLit [] = "\"\""
hexLit bs = "hex\"" <> hexBytes bs <> "\""

-- | A conferência final: a propriedade que o contraexemplo viola. Os
-- invariantes são conferidos por uma chamada a @boitataCheck@ (um revert
-- também os viola, como numa função @invariant_*@); devolve as linhas do
-- teste e o corpo de @boitataCheck@, se houver.
finalCheck :: Ctx -> [Invariant] -> World -> Address -> Int -> Failure -> ([String], Maybe [String])
finalCheck ctx invs wFinal observer n f = case f of
  InvariantBroken name -> case find ((== name) . invariantName) invs of
    Just (Invariant _ _ (Just sol)) -> viaCheck name [ind ("return " <> sol wFinal <> ";")]
    _ -> ( [ ind ("// aqui o invariante Haskell \"" <> name <> "\" é falso; ele não tem forma Solidity")
           , ind "// (invariantSolidity), então o teste só reproduz a sequência" ]
         , Nothing )
  SolidityInvariantBroken a cn fn ->
    viaCheck (cn <> "." <> fn <> "()") $
      ind ("vm.prank(" <> addrExpr ctx observer <> ");")
      : if returnsNothing cn fn
          -- sem retorno (como no Foundry): o invariante só falha revertendo
          then [ind (instanceExpr ctx cn a <> "." <> fn <> "();"), ind "return true;"]
          else [ind ("return " <> instanceExpr ctx cn a <> "." <> fn <> "();")]
  PropertyFalsified cn fn ->
    ( [ ind ("require(!ok || abi.decode(ret, (bool)), " <> strLit ("boitata: propriedade falsa: " <> cn <> "." <> fn) <> ");") ]
    , Nothing )
  PanicRaised code ->
    ( [ ind ("require(ok || keccak256(ret) != keccak256(abi.encodeWithSignature(\"Panic(uint256)\", uint256("
             <> show code <> "))), " <> strLit ("boitata: Panic(0x" <> showHex code "" <> ") no passo " <> show n) <> ");") ]
    , Nothing )
  where
    returnsNothing cn fn = case findContract cn (ctxWorld ctx) of
      Just ct -> any (\sg -> entryName sg == fn && null (entryReturns sg)) (externalInterface ct)
      Nothing -> False
    viaCheck name body =
      ( [ ind "(ok, ret) = address(this).call(abi.encodeCall(this.boitataCheck, ()));"
        , ind ("require(ok && abi.decode(ret, (bool)), " <> strLit ("boitata: invariante quebrado: " <> name) <> ");") ]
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
