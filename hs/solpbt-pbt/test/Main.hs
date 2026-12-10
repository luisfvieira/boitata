module Main (main) where

import Data.List (isInfixOf)
import EdslExamples (exampleTests)
import F8 (f8Tests)
import SolPbt.Core.Build
import SolPbt.Core.Examples
import SolPbt.Core.Interp (Scontract (..), Sfun_decl (..), Sprogram, contractsOf, programOf)
import SolPbt.Core.World
import SolPbt.PBT
import SolPbt.PBT.Gen (GenEnv (..), genUint, genValue, uintEdges)
import SolPbt.PBT.Shrink (shrinkSequence, shrinkValue)
import Test.Tasty
import Test.QuickCheck.Gen (unGen)
import Test.QuickCheck.Random (mkQCGen)
import Test.Tasty.HUnit hiding (assert)

main :: IO ()
main = defaultMain $ testGroup "solpbt-pbt (F8: motor PBT)"
  [ testGroup "MyTokenM1" tokenTests
  , testGroup "assert" assertTests
  , testGroup "motor" engineTests
  , testGroup "valores profundos (ADR 0013)" deepTests
  , testGroup "eventos (ADR 0014)" eventTests
  , testGroup "constantes e imutáveis (ADR 0015)" constTests
  , testGroup "modificadores (ADR 0016)" modTests
  , testGroup "ether e payable (ADR 0017)" etherTests
  , testGroup "chamadas externas (ADR 0018)" extCallTests
  , testGroup "receive e chamada de baixo nível (ADR 0019)" bankTests
  , exampleTests
  , f8Tests
  ]

-- * Atores e campanhas

alice, bob, carol :: Address
alice = 0xA11CE
bob = 0xB0B
carol = 0xCA201

actors :: [Address]
actors = [alice, bob, carol]

labels :: Labels
labels = [(alice, "alice"), (bob, "bob"), (carol, "carol")]

-- | Implanta o contrato (sozinho no programa) com o remetente alice.
deployAlone :: Contract -> String -> [Dval] -> (Address, World)
deployAlone c name args = case newWorld [c] of
  Left e -> error (renderTypeError e)
  Right w0 -> case deploy alice name args w0 of
    (Success [], a, w) -> (a, w)
    (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)

-- | Campanha do token implantado por alice com 100 tokens e o invariante
-- "soma de balanceOf = totalSupply".
tokenCampaign :: Contract -> String -> Campaign
tokenCampaign c name =
  let (tok, w) = deployAlone c name [uint 100]
  in (campaign w [tok] actors [supplyInvariant tok]) {campaignLabels = labels <> [(tok, "token")]}

supplyInvariant :: Address -> Invariant
supplyInvariant tok = invariant "soma de balanceOf = totalSupply" $ \w ->
  case (sumOfMapping tok "balanceOf" w, getter tok "totalSupply" [] w) of
    (Just s, Just (DVal (VInt t))) -> s == t
    _ -> False

-- | As chamadas do contraexemplo; falha se ele tem outros passos (envios ou
-- mudanças do bloco), que nestes testes o shrinking sempre remove.
steps :: Report -> [(Call, Outcome)]
steps (Failed _ cx _) = map asCall (cxSteps cx)
  where
    asCall (StepCall c, o) = (c, o)
    asCall (s, _) = error ("passo inesperado no contraexemplo: " <> show s)
steps _ = []

failure :: Report -> Maybe Failure
failure (Failed _ cx _) = Just (cxFailure cx)
failure _ = Nothing

-- | Chamada sem o endereço do alvo: remetente, função e argumentos.
shape :: Call -> (Address, String, [Dval])
shape c = (callSender c, callEntryName c, callArgs c)

token :: Campaign -> Address
token c = case campaignTargets c of
  [t] -> t
  _ -> error "uma campanha de token tem um alvo"

seeds :: [Int]
seeds = [1 .. 10]

-- * MyTokenM1

tokenTests :: [TestTree]
tokenTests =
  [ testCase "correto: 500 sequências sem falha" $ do
      let r = checkWithSeed 7 defaultConfig (tokenCampaign myTokenM1 "MyTokenM1")
      assertBool (renderReport r) (isPassed r)
      case r of
        Passed _ runs calls reverted -> do
          runs @?= 500
          assertBool "gerou chamadas" (calls > 1000)
          assertBool "nem tudo reverte" (reverted < calls)
        _ -> pure ()
  , testCase "transferência para si mesmo: contraexemplo mínimo em todas as sementes" $
      mapM_ (\s -> do
        let r = checkWithSeed s defaultConfig selfCampaign
        failure r @?= Just (InvariantBroken "soma de balanceOf = totalSupply")
        map (shape . fst) (steps r) @?= [(alice, "transfer", [(DVal (VInt alice)), (DVal (VInt 1))])])
        seeds
  , testCase "transferência para si mesmo: relatório" $ do
      let txt = renderReport (checkWithSeed 1 defaultConfig selfCampaign)
      assertBool txt ("FALHOU" `isInfixOf` txt)
      assertBool txt ("invariante quebrado: soma de balanceOf = totalSupply" `isInfixOf` txt)
      assertBool txt ("alice → MyTokenM1SelfTransfer(token).transfer(alice, 1)  ⇒ ok (true)"
                      `isInfixOf` txt)
  , testCase "transferência para si mesmo: estado depois do contraexemplo (ver ExamplesM1.t.sol)" $ do
      let c = selfCampaign
          tok = token c
          (rs, w) = runSequence [CallTx alice tok "transfer" [address alice, uint 1]]
                      (campaignWorld c)
      map snd rs @?= [Success [(DVal (VBool True))]]
      getter tok "balanceOf" [address alice] w @?= Just (DVal (VInt 101))
      getter tok "totalSupply" [] w @?= Just (DVal (VInt 100))
  , testCase "unchecked: contraexemplo de uma transferência acima do saldo" $
      mapM_ (\s -> do
        let r = checkWithSeed s defaultConfig uncheckedCampaign
        failure r @?= Just (InvariantBroken "soma de balanceOf = totalSupply")
        case map (shape . fst) (steps r) of
          [(from, "transfer", [_, (DVal (VInt v))])] ->
            v @?= (if from == alice then 101 else 1)
          other -> assertFailure ("semente " <> show s <> ": " <> show other))
        seeds
  , testCase "unchecked: o contraexemplo esperado, reexecutado (ver ExamplesM1.t.sol)" $ do
      let c = uncheckedCampaign
          tok = token c
          (_, w) = runSequence [CallTx alice tok "transfer" [address bob, uint 101]]
                     (campaignWorld c)
      getter tok "balanceOf" [address alice] w @?= Just (DVal (VInt (2 ^ (256 :: Int) - 1)))
      getter tok "balanceOf" [address bob] w @?= Just (DVal (VInt 101))
      getter tok "totalSupply" [] w @?= Just (DVal (VInt 100))
  ]
  where
    selfCampaign = tokenCampaign myTokenM1SelfTransfer "MyTokenM1SelfTransfer"
    uncheckedCampaign = tokenCampaign myTokenM1Unchecked "MyTokenM1Unchecked"

-- * assert

-- | @step()@ incrementa um contador e afirma que ele fica abaixo de 3;
-- @reset()@ e @noise(uint256)@ são distrações.
counter :: Contract
counter = elaborated $ contract "Counter"
  [ stateVar Public uint256 "count" Nothing
  , stateVar Public uint256 "other" Nothing
  ]
  [ fun "step" [] [] Public Nonpayable
      [ st "count" +=: lit 1
      , assert (lt (st "count") (lit 3))
      ]
  , fun "reset" [] [] Public Nonpayable [st "count" =: lit 0]
  , fun "noise" [("x", uint256)] [] Public Nonpayable [st "other" +=: var "x"]
  ]
  Nothing

-- | Só acumula: um estouro checked (@Panic(0x11)@) é o único jeito de falhar.
accumulator :: Contract
accumulator = elaborated $ contract "Accumulator"
  [stateVar Public uint256 "total" Nothing]
  [fun "add" [("x", uint256)] [] Public Nonpayable [st "total" +=: var "x"]]
  Nothing

assertTests :: [TestTree]
assertTests =
  [ testCase "Panic(0x01) encontrado e reduzido a três chamadas de step" $
      mapM_ (\s -> do
        let r = checkWithSeed s defaultConfig counterCampaign
        failure r @?= Just (PanicRaised 0x01)
        map (callEntryName . fst) (steps r) @?= ["step", "step", "step"]
        map snd (take 2 (steps r)) @?= [Success [], Success []])
        seeds
  , testCase "Panic(0x11) (estouro checked) não conta como falha por padrão" $ do
      let r = checkWithSeed 3 defaultConfig {cfgFailOnPanic = [0x01]} noiseOnly
      assertBool (renderReport r) (isPassed r)
  , testCase "Panic(0x11) conta quando configurado" $ do
      let r = checkWithSeed 3 defaultConfig {cfgFailOnPanic = [0x11]} noiseOnly
      failure r @?= Just (PanicRaised 0x11)
      assertBool (show (map (shape . fst) (steps r))) (length (steps r) <= 2)
  ]
  where
    counterCampaign = let (a, w) = deployAlone counter "Counter" [] in campaign w [a] actors []
    noiseOnly = let (a, w) = deployAlone accumulator "Accumulator" [] in campaign w [a] actors []

-- * Motor

engineTests :: [TestTree]
engineTests =
  [ testCase "determinístico: mesma semente, mesmo relatório" $ do
      let c = tokenCampaign myTokenM1SelfTransfer "MyTokenM1SelfTransfer"
      renderReport (checkWithSeed 42 defaultConfig c)
        @?= renderReport (checkWithSeed 42 defaultConfig c)
  , testCase "invariante falso já no estado inicial: contraexemplo vazio" $ do
      let c = (tokenCampaign myTokenM1 "MyTokenM1")
                {campaignInvariants = [invariant "nunca" (const False)]}
      failure (checkWithSeed 1 defaultConfig c) @?= Just (InvariantBroken "nunca")
      steps (checkWithSeed 1 defaultConfig c) @?= []
  , testCase "campanha sem atores é rejeitada" $ do
      let c = (tokenCampaign myTokenM1 "MyTokenM1") {campaignActors = []}
      assertBool "SetupError" (isSetupError (checkWithSeed 1 defaultConfig c))
  , testCase "alvo sem código é rejeitado" $ do
      let c = (tokenCampaign myTokenM1 "MyTokenM1") {campaignTargets = [0xDEAD]}
      assertBool "SetupError" (isSetupError (checkWithSeed 1 defaultConfig c))
  , testCase "bordas de uint8" $
      uintEdges 8 @?= [0, 1, 2, 127, 128, 254, 255]
  , testCase "shrink de endereço: só atores anteriores" $ do
      shrinkValue actors TAddress (DVal (VInt carol)) @?= [(DVal (VInt alice)), (DVal (VInt bob))]
      shrinkValue actors TAddress (DVal (VInt alice)) @?= []
      shrinkValue actors TAddress (DVal (VInt 0)) @?= map (DVal . VInt) actors
  , testCase "shrink de uint e bool" $ do
      shrinkValue actors (TUint 256) (DVal (VInt 0)) @?= []
      take 1 (shrinkValue actors (TUint 256) (DVal (VInt 1000))) @?= [(DVal (VInt 0))]
      shrinkValue actors TBool (DVal (VBool True)) @?= [(DVal (VBool False))]
  , testCase "renderArg: máximo do tipo e address(0)" $ do
      renderArg labels (TUint 256) (DVal (VInt (2 ^ (256 :: Int) - 1))) @?= "type(uint256).max"
      renderArg labels TAddress (DVal (VInt 0)) @?= "address(0)"
      renderArg labels TAddress (DVal (VInt bob)) @?= "bob"
  , testCase "mutabilidade: funções view também são chamadas" $ do
      let c = contract "V" [] [fun "peek" [] [] Public View []] Nothing
      case newWorldFromSource (programOf [c]) of
        Left e -> assertFailure (renderTypeError e)
        Right w0 -> case deploy alice "V" [] w0 of
          (Success [], a, w) ->
            assertBool "passa" (isPassed (checkWithSeed 1 defaultConfig (campaign w [a] actors [])))
          (o, _, _) -> assertFailure (renderOutcome o)
  ]
  where
    isSetupError (SetupError _) = True
    isSetupError _ = False

-- * Valores profundos

-- | Um lote de pagamentos com um bug: @paid@ só conta o primeiro pagamento.
batch :: Contract
batch = elaborated $ contractT "Batch"
  [struct "Payment" [("to", addressT), ("amount", uintN 64)]] []
  [ stateVar Public (mapping addressT (uintN 64)) "balanceOf" Nothing
  , stateVar Public (uintN 64) "paid" Nothing
  ]
  [ fun "payBatch" [("ps", memory (dynArray (named "Payment")))] [] Public Nonpayable
      [ decl uint256 "i" (lit 0)
      , while (lt (var "i") (lengthE (var "ps")))
          [ st "balanceOf" ! field (var "ps" ! var "i") "to" +=: field (var "ps" ! var "i") "amount"
          , var "i" +=: lit 1
          ]
      , ifThen (gt (lengthE (var "ps")) (lit 0))
          [st "paid" +=: field (var "ps" ! lit 0) "amount"]
      ]
  ]
  Nothing

batchCampaign :: Campaign
batchCampaign =
  let (a, w) = deployAlone batch "Batch" []
      inv = invariant "soma de balanceOf = paid" $ \v ->
        case (sumOfMapping a "balanceOf" v, getter a "paid" [] v) of
          (Just t, Just (DVal (VInt p))) -> t == p
          _ -> False
  in (campaign w [a] actors [inv]) {campaignLabels = labels <> [(a, "batch")]}

deepTests :: [TestTree]
deepTests =
  [ testCase "valores gerados passam pela validação da ABI (nunca revertem sem dados)" $ do
      let (a, w) = deployAlone payroll "Payroll" [structV [address alice, uint 5]]
          env = GenEnv actors [a] [] [] False 0 []
          gen t = unGen (genValue env t)
          payments = TMem (TDArray (TStruct "Payment" [TAddress, TUint 64]))
          picks = (TMem (TDArray (TUint 64)), TMem (TArray (TUint 8) 2))
          outcomes = [ fst (call alice a "payBatch" [gen payments (mkQCGen k) 10] w) | k <- [1 .. 100] ]
            <> [ query alice a "pick" [gen (fst picks) (mkQCGen k) 10, gen (snd picks) (mkQCGen (k + 1)) 10] w
               | k <- [1 .. 100] ]
      assertBool "nenhum RevertEmpty" (all (/= Reverted RevertEmpty) outcomes)
      assertBool "algum sucesso" (any isSuccess outcomes)
  , testCase "o contraexemplo com um array de structs é reduzido a dois pagamentos mínimos" $
      mapM_ (\k -> do
        let r = checkWithSeed k defaultConfig batchCampaign
        failure r @?= Just (InvariantBroken "soma de balanceOf = paid")
        map (shape . fst) (steps r)
          @?= [(alice, "payBatch", [arrayV [payment alice 0, payment alice 1]])])
        seeds
  , testCase "renderArg: struct como construtor, array como literal" $
      renderArg labels (TMem (TDArray (TStruct "Payment" [TAddress, TUint 64])))
        (arrayV [payment alice 0, payment bob 1]) @?= "[Payment(alice, 0), Payment(bob, 1)]"
  , testCase "shrink de arrays dinâmicos: vazio, sem um elemento, elementos menores" $
      shrinkValue actors (TDArray (TUint 8)) (arrayV [uint 0, uint 2])
        @?= [arrayV [], arrayV [uint 2], arrayV [uint 0], arrayV [uint 0, uint 0], arrayV [uint 0, uint 1]]
  , testCase "shrink de array fixo mantém o comprimento" $
      shrinkValue actors (TArray (TUint 8) 2) (arrayV [uint 0, uint 0]) @?= []
  , testCase "shrink troca um remetente por um ator anterior em todos os seus passos" $ do
      let t = SendTarget 0xC0 "Piggy" True
          xs = [StepSend bob t 1, StepWarp 5, StepSend bob t 2]
      assertBool "bob vira alice nos dois envios" $
        [StepSend alice t 1, StepWarp 5, StepSend alice t 2] `elem` shrinkSequence actors xs
  , testCase "uint256: ordens de grandeza médias, nenhum valor entre 101 e 2^20" $ do
      let vs = [unGen (genUint [] 256) (mkQCGen k) 10 | k <- [1 .. 2000]]
          medium = length [v | v <- vs, v >= 2 ^ (60 :: Int), v <= 2 ^ (200 :: Int)]
      assertBool ("valores entre 2^60 e 2^200: " <> show medium) (medium >= 100)
      filter (\v -> v > 100 && v <= 2 ^ (20 :: Int)) vs @?= []
  ]
  where
    payment who amt = structV [address who, uint amt]

-- * Eventos

-- | O Catalog com um bug: @update@ emite o evento antes de gravar, e o evento
-- leva o valor antigo.
catalogStale :: Contract
catalogStale = elaborated (replaceUpdate catalogSource)
  where
    replaceUpdate (MkSContract n ss es vs fs k evs ers ms i rv fb) =
      MkSContract n ss es vs (map stale fs) k evs ers ms i rv fb
    stale (MkSFun "update" ps rs vis m body is) =
      let (pre, rest) = splitAt 3 body in MkSFun "update" ps rs vis m (pre <> reverse rest) is
    stale f = f

-- | Todo evento @Registered@ da última chamada mostra a entrada gravada.
catalogCampaign :: Contract -> Campaign
catalogCampaign c =
  let (a, w) = deployAlone c "Catalog" [uint 100]
      inv = invariant "Registered mostra a entrada gravada" $ \v ->
        and [ query alice a "entries" [i] v == Success (case e of DTup fs -> fs; _ -> [])
            | Event _ "Registered" [_, i, e] <- lastEvents v ]
  in (campaign w [a] actors [inv]) {campaignLabels = labels <> [(a, "catalog")]}

eventTests :: [TestTree]
eventTests =
  [ testCase "o Catalog correto satisfaz o invariante sobre os eventos" $
      assertBool "passa" (isPassed (checkWithSeed 5 defaultConfig (catalogCampaign catalog)))
  , testCase "o evento com o valor antigo é encontrado e reduzido a duas chamadas" $
      mapM_ (\k -> do
        let r = checkWithSeed k defaultConfig (catalogCampaign catalogStale)
        failure r @?= Just (InvariantBroken "Registered mostra a entrada gravada")
        case map (shape . fst) (steps r) of
          [first, final] -> do
            assertBool ("registra uma entrada com valor 0: " <> show first) $
              first `elem` [(alice, "register", [uint 0]), (alice, "registerMany", [arrayV [uint 0]])]
            final @?= (alice, "update", [uint 1, uint 1])
          other -> assertFailure ("esperava duas chamadas: " <> show other))
        seeds
  , testCase "o relatório mostra um erro customizado pelo nome" $
      renderOutcome (Reverted (RevertCustom "Unknown(uint32)" [uint 9])) @?= "revert Unknown(9)"
  ]

-- * Constantes e imutáveis

-- | O FeeVault com um bug: @quote@ divide antes de multiplicar
-- (@amount / BPS * fee@), e a taxa de um depósito menor que @BPS@ é zero.
feeVaultEarlyDiv :: Contract
feeVaultEarlyDiv = elaborated (replaceQuote feeVaultSource)
  where
    replaceQuote (MkSContract n ss es vs fs k evs ers ms i rv fb) =
      MkSContract n ss es vs (map early fs) k evs ers ms i rv fb
    early (MkSFun "quote" ps rs vis m _ is) = MkSFun "quote" ps rs vis m
      [ ret (conv (uintN 64) (mul (divE (conv uint256 (var "amount")) (var "BPS")) (st "fee"))) ] is
    early f = f

-- | Todo @Deposited@ da última chamada cobra @fee / BPS@ do valor depositado. O
-- invariante lê a imutável @fee@ e a constante pública @BPS@ pelos getters.
feeVaultCampaign :: Contract -> Campaign
feeVaultCampaign c =
  let (a, w) = deployAlone c "FeeVault" [uint 250, uint 0]
      num f v = case query alice a f [] v of Success [DVal (VInt z)] -> Just z; _ -> Nothing
      inv = invariant "Deposited cobra fee / BPS" $ \v ->
        and [ Just f == ((\r b -> (net + f) * r `div` b) <$> num "fee" v <*> num "BPS" v)
            | Event _ "Deposited" [_, DVal (VInt net), DVal (VInt f)] <- lastEvents v ]
  in (campaign w [a] actors [inv]) {campaignLabels = labels <> [(a, "vault")]}

constTests :: [TestTree]
constTests =
  [ testCase "o FeeVault correto satisfaz o invariante" $
      assertBool "passa" (isPassed (checkWithSeed 5 defaultConfig (feeVaultCampaign feeVault)))
  , testCase "a taxa zero por dividir antes é encontrada e reduzida ao depósito mínimo (1024)" $
      mapM_ (\k -> do
        let r = checkWithSeed k defaultConfig (feeVaultCampaign feeVaultEarlyDiv)
        failure r @?= Just (InvariantBroken "Deposited cobra fee / BPS")
        case map (shape . fst) (steps r) of
          [(_, "deposit", [DVal (VInt amt)])] ->
            amt @?= 1024
          other -> assertFailure ("esperava um depósito: " <> show other))
        seeds
  ]

-- * Modificadores

-- | O Timelock com um bug: @setDelay@ aplica @validDelay(delay)@, que confere o
-- atraso antigo (o argumento é avaliado na entrada do modificador), e não o
-- parâmetro @d@.
timelockStaleCheck :: Contract
timelockStaleCheck = elaborated (replaceSetDelay timelockSource)
  where
    replaceSetDelay (MkSContract n ss es vs fs k evs ers ms i rv fb) =
      MkSContract n ss es vs (map stale fs) k evs ers ms i rv fb
    stale (MkSFun "setDelay" ps rs vis m body _) =
      MkSFun "setDelay" ps rs vis m body [("onlyOwner", []), ("validDelay", [st "delay"])]
    stale f = f

-- | O atraso nunca passa do limite, e o total é a soma dos saldos dos atores.
timelockCampaign :: Contract -> Campaign
timelockCampaign c =
  let (a, w) = deployAlone c "Timelock" [uint 100]
      num f args v = case query alice a f args v of Success [DVal (VInt z)] -> Just z; _ -> Nothing
      bounded = invariant "delay <= 1000000" $ \v -> maybe False (<= 1000000) (num "delay" [] v)
      sums = invariant "total = soma dos saldos" $ \v ->
        num "total" [] v == (sum <$> traverse (\x -> num "balances" [address x] v) actors)
  in (campaign w [a] actors [bounded, sums]) {campaignLabels = labels <> [(a, "timelock")]}

modTests :: [TestTree]
modTests =
  [ testCase "o Timelock correto satisfaz os invariantes" $
      assertBool "passa" (isPassed (checkWithSeed 5 defaultConfig (timelockCampaign timelock)))
  , testCase "o modificador com o argumento errado é encontrado e reduzido a um setDelay do dono" $
      mapM_ (\k -> do
        let r = checkWithSeed k defaultConfig (timelockCampaign timelockStaleCheck)
        failure r @?= Just (InvariantBroken "delay <= 1000000")
        case map (shape . fst) (steps r) of
          [(who, "setDelay", [DVal (VInt d)])] -> do
            who @?= alice
            d @?= 1000001
          other -> assertFailure ("esperava um setDelay: " <> show other))
        seeds
  ]

-- * Ether e payable

-- | O Crowdfund com um bug: @contribute@ devolve sem registrar uma
-- contribuição abaixo do mínimo, em vez de reverter, e o contrato fica com
-- o ether.
crowdfundSilent :: Contract
crowdfundSilent = elaborated (replaceContribute crowdfundSource)
  where
    replaceContribute (MkSContract n ss es vs fs k evs ers ms i rv fb) =
      MkSContract n ss es vs (map silent fs) k evs ers ms i rv fb
    silent (MkSFun "contribute" ps rs vis m (_ : body) is) =
      MkSFun "contribute" ps rs vis m (ifThen (lt msgValue (var "MIN")) [ret (st "raised")] : body) is
    silent f = f

-- | O saldo do contrato é o valor da implantação mais o arrecadado, e o
-- arrecadado é a soma das contribuições. Os atores começam com saldo.
crowdfundCampaign :: Contract -> Campaign
crowdfundCampaign c =
  let w0 = either (error . renderTypeError) id (newWorld [c])
      funded = foldr (\x -> deal x 1000000) w0 actors
      (a, w) = case deployWith 7 alice "Crowdfund" [address carol, uint 100000, uint 1000] funded of
        (Success [], a', w') -> (a', w')
        (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)
      num f v = case query alice a f [] v of Success [DVal (VInt z)] -> Just z; _ -> Nothing
      held = invariant "saldo = seed + raised" $ \v ->
        Just (etherBalance a v) == ((+) <$> num "seed" v <*> num "raised" v)
      sums = invariant "raised = soma das contribuições" $ \v ->
        num "raised" v == sumOfMapping a "contributions" v
  in (campaign w [a] actors [held, sums]) {campaignLabels = labels <> [(a, "fund")]}

etherTests :: [TestTree]
etherTests =
  [ testCase "o Crowdfund correto satisfaz os invariantes" $
      assertBool "passa" (isPassed (checkWithSeed 5 defaultConfig (crowdfundCampaign crowdfund)))
  , testCase "a contribuição pequena guardada sem registro é reduzida a contribute{value: 1}" $
      mapM_ (\k -> do
        let r = checkWithSeed k defaultConfig (crowdfundCampaign crowdfundSilent)
        failure r @?= Just (InvariantBroken "saldo = seed + raised")
        case map fst (steps r) of
          [x] -> do
            shape x @?= (alice, "contribute", [])
            callValue x @?= 1
          other -> assertFailure ("esperava uma chamada: " <> show (map shape other)))
        seeds
  , testCase "o relatório mostra o valor enviado" $ do
      let r = checkWithSeed 1 defaultConfig (crowdfundCampaign crowdfundSilent)
      assertBool (renderReport r) ("contribute{value: 1}()" `isInfixOf` renderReport r)
  ]

-- * Chamadas externas

-- | O Vault com a ordem trocada: paga pelo gancho antes de debitar, e o
-- débito usa o saldo lido antes da chamada (reentrância).
vaultReentrant :: Sprogram
vaultReentrant = programOf (map swap (contractsOf vaultSource))
  where
    swap (MkSContract "Vault" ss es vs fs k evs ers ms i rv fb) =
      MkSContract "Vault" ss es vs (map late fs) k evs ers ms i rv fb
    swap c = c
    late (MkSFun "withdraw" _ _ _ _ _ _) = vaultWithdraw
      [ extSV (conv (named "IReceiver") sender) "onWithdraw" (var "amount") [var "amount"]
      , st "balances" ! sender =: sub (var "b") (var "amount")
      , st "totalDeposits" -=: var "amount" ]
    late f = f

-- | O cofre, o Saver e o Attacker como alvos; os atores começam com saldo. O
-- total depositado é a soma dos saldos e o ether que o cofre guarda.
vaultCampaign :: Sprogram -> Campaign
vaultCampaign src =
  let w0 = either (error . renderTypeError) id (newWorldFromSource src)
      funded = foldr (\x -> deal x 1000000) w0 actors
      dep n args wd = case deploy alice n args wd of
        (Success [], a', w') -> (a', w')
        (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)
      (v, w1) = dep "Vault" [] funded
      (sv, w2) = dep "Saver" [address v] w1
      (at, w) = dep "Attacker" [address v] w2
      total x = case query alice v "totalDeposits" [] x of Success [DVal (VInt z)] -> Just z; _ -> Nothing
      sums = invariant "soma dos saldos = totalDeposits" $ \x ->
        sumOfMapping v "balances" x == total x
      held = invariant "ether do cofre = totalDeposits" $ \x -> Just (etherBalance v x) == total x
  in (campaign w [v, sv, at] actors [sums, held])
       {campaignLabels = labels <> [(v, "vault"), (sv, "saver"), (at, "attacker")]}

extCallTests :: [TestTree]
extCallTests =
  [ testCase "o Vault correto satisfaz os invariantes, mesmo com o Attacker" $
      assertBool "passa" (isPassed (checkWithSeed 5 defaultConfig (vaultCampaign vaultSource)))
  , testCase "a reentrância é encontrada e reduzida a um depósito e um attack{value: 1}" $
      mapM_ (\k -> do
        let r = checkWithSeed k defaultConfig (vaultCampaign vaultReentrant)
        failure r @?= Just (InvariantBroken "soma dos saldos = totalDeposits")
        case map fst (steps r) of
          [d, x] -> do
            callValue d @?= 1
            let (_, f, _) = shape d in assertBool f (f `elem` ["deposit", "save"])
            shape x @?= (alice, "attack", [])
            callValue x @?= 1
          other -> assertFailure ("esperava duas chamadas: " <> show (map shape other)))
        seeds
  ]

-- * receive e chamada de baixo nível

-- | O banco (correto ou vulnerável) e o atacante como alvos. O ether do banco
-- cobre a soma dos saldos registrados.
bankCampaign :: String -> Campaign
bankCampaign name =
  let w0 = either (error . renderTypeError) id (newWorldFromSource bankSource)
      funded = foldr (\x -> deal x 1000000) w0 actors
      dep n args w = case deploy alice n args w of
        (Success [], a', w') -> (a', w')
        (o, _, _) -> error ("implantação falhou: " <> renderOutcome o)
      (b, w1) = dep name [] funded
      (k, wk) = dep "Attacker" [address b] w1
      covered = invariant "ether do banco >= soma dos saldos" $ \x ->
        maybe False (etherBalance b x >=) (sumOfMapping b "balances" x)
  in (campaign wk [b, k] actors [covered])
       {campaignLabels = labels <> [(b, "bank"), (k, "attacker")]}

bankTests :: [TestTree]
bankTests =
  [ testCase "o Bank correto satisfaz o invariante, mesmo com o Attacker" $
      assertBool "passa" (isPassed (checkWithSeed 5 defaultConfig (bankCampaign "Bank")))
  , testCase "a reentrância no VulnerableBank é reduzida a um depósito e um attack{value: 1}" $
      mapM_ (\k -> do
        let r = checkWithSeed k defaultConfig (bankCampaign "VulnerableBank")
        failure r @?= Just (InvariantBroken "ether do banco >= soma dos saldos")
        case map fst (steps r) of
          [d, x] -> do
            callValue d @?= 1
            let (_, f, _) = shape d in f @?= "deposit"
            shape x @?= (alice, "attack", [])
            callValue x @?= 1
          other -> assertFailure ("esperava duas chamadas: " <> show (map shape other)))
        seeds
  ]
