-- | Passos gerados pelo motor: chamadas a funções externas (que lembram a
-- assinatura da entrada chamada, para gerar, reduzir e exibir os argumentos
-- de acordo com os tipos), envios de ether e mudanças do bloco (ADR 0023).
module SolPbt.PBT.Call
  ( -- * Alvos
    Entry (..)
  , EntryRole (..)
  , targetEntries
  , entryRole
  , SendTarget (..)
  , sendTargets
    -- * Chamadas
  , Call (..)
  , callTx
  , callEntryName
    -- * Passos
  , Step (..)
  , stepCall
  , runStep
    -- * Exibição
  , Labels
  , renderCall
  , renderStep
  , renderArg
  , renderAddr
  ) where

import Data.List (intercalate, isPrefixOf)
import SolPbt.Core.World

-- | Uma entrada externa de um contrato implantado.
data Entry = Entry
  { entryAddress :: Address
  , entryContract :: String
  , entrySig :: EntrySig
  }
  deriving (Eq, Show)

-- | O papel de uma função externa numa campanha: uma função comum, que as
-- sequências chamam; @invariant_*@, conferida depois de cada passo; ou
-- @property_*@, chamada com argumentos gerados como um passo, que precisa
-- devolver @true@.
data EntryRole = PlainEntry | InvariantEntry | PropertyEntry
  deriving (Eq, Show)

entryRole :: EntrySig -> EntryRole
entryRole s
  | "invariant_" `isPrefixOf` entryName s = InvariantEntry
  | "property_" `isPrefixOf` entryName s = PropertyEntry
  | otherwise = PlainEntry

-- | As funções @public@/@external@ dos contratos implantados nos endereços
-- dados. Getters ficam de fora: não mudam o estado nem podem falhar com
-- @Panic@. 'Left' se um endereço não tem código.
targetEntries :: World -> [Address] -> Either String [Entry]
targetEntries w = fmap concat . traverse entriesAt
  where
    entriesAt a = case codeAt a w >>= \n -> (,) n <$> findContract n w of
      Nothing -> Left ("no contract at address " <> renderAddress a)
      Just (n, c) ->
        Right [Entry a n s | s <- externalInterface c, entryKind s == FunctionEntry]

-- | Um alvo de envios de ether (dados vazios): um contrato com @receive@ ou
-- @fallback@. 'sendPayable' diz se ele aceita valor.
data SendTarget = SendTarget
  { sendAddress :: Address
  , sendContract :: String
  , sendPayable :: Bool
  }
  deriving (Eq, Show)

sendTargets :: World -> [Address] -> [SendTarget]
sendTargets w targets =
  [ SendTarget a n (receiveEntry c || fallbackEntry c == Just Payable)
  | a <- targets
  , Just n <- [codeAt a w]
  , Just c <- [findContract n w]
  , receiveEntry c || fallbackEntry c /= Nothing ]

data Call = Call
  { callSender :: Address
  , callEntry :: Entry
  , callArgs :: [Dval]
  , callValue :: Integer       -- ^ wei enviados; só em funções @payable@ (ADR 0017)
  }
  deriving (Eq, Show)

callEntryName :: Call -> String
callEntryName = entryName . entrySig . callEntry

callTx :: Call -> TxSpec
callTx (Call from e args v)
  | v == 0 = CallTx from (entryAddress e) (entryName (entrySig e)) args
  | otherwise = CallValueTx from (entryAddress e) (entryName (entrySig e)) args v

-- | Um passo de uma sequência.
data Step
  = StepCall Call
  | StepSend Address SendTarget Integer
    -- ^ remetente, destino e valor: uma transação com dados vazios, que executa
    -- o @receive@ (ou o @fallback@) do destino (ADR 0019)
  | StepWarp Integer      -- ^ avança @block.timestamp@ (segundos)
  | StepRoll Integer      -- ^ avança @block.number@
  | StepRandao Integer    -- ^ muda @block.prevrandao@
  deriving (Eq, Show)

stepCall :: Step -> Maybe Call
stepCall (StepCall c) = Just c
stepCall _ = Nothing

-- | Executa um passo. As mudanças do bloco não são transações: o resultado é
-- @Success []@, e o estado global não muda.
runStep :: Step -> World -> (Outcome, World)
runStep (StepCall c) w = runTx (callTx c) w
runStep (StepSend from t v) w = send v from (sendAddress t) w
runStep (StepWarp d) w = let (t, _, _) = blockInfo w in (Success [], warp (t + d) w)
runStep (StepRoll d) w = let (_, n, _) = blockInfo w in (Success [], roll (n + d) w)
runStep (StepRandao r) w = (Success [], setPrevrandao r w)

-- | Nomes para endereços conhecidos (atores, contratos), usados nos relatórios.
type Labels = [(Address, String)]

renderAddr :: Labels -> Address -> String
renderAddr ls a = maybe (renderAddress a) id (lookup a ls)

-- | @alice → MyTokenM1(0xc0000000).transfer(bob, 1)@; com valor,
-- @alice → Fund(0xc0000000).contribute{value: 5}()@.
renderCall :: Labels -> Call -> String
renderCall ls (Call from e args v) =
  renderAddr ls from <> " → " <> entryContract e <> "(" <> renderAddr ls (entryAddress e) <> ")."
  <> entryName (entrySig e) <> (if v == 0 then "" else "{value: " <> show v <> "}")
  <> "(" <> intercalate ", " (zipWith (renderArg ls) tys args) <> ")"
  where
    tys = entryParams (entrySig e) <> repeat TBool

renderStep :: Labels -> Step -> String
renderStep ls (StepCall c) = renderCall ls c
renderStep ls (StepSend from t v) =
  renderAddr ls from <> " → " <> sendContract t <> "(" <> renderAddr ls (sendAddress t)
  <> ") transfer of " <> show v <> " wei"
renderStep _ (StepWarp d) = "warp +" <> show d <> " s"
renderStep _ (StepRoll d) = "roll +" <> show d <> " blocks"
renderStep _ (StepRandao r) = "prevrandao = " <> show r

-- | Um argumento, de acordo com o tipo do parâmetro. Structs aparecem como o
-- construtor (@Entry(alice, 3, [1, 2])@) e arrays como literais.
renderArg :: Labels -> Ty -> Dval -> String
renderArg ls (TMem t) d = renderArg ls t d
renderArg ls TAddress (DVal (VInt a)) = if a == 0 then "address(0)" else renderAddr ls a
renderArg ls TAddrPay d = renderArg ls TAddress d
renderArg ls (TContract _) d = renderArg ls TAddress d
renderArg _ (TUint n) (DVal (VInt z))
  | z == 2 ^ n - 1 = "type(uint" <> show n <> ").max"
renderArg ls (TStruct s fs) (DTup ds) =
  s <> "(" <> intercalate ", " (zipWith (renderArg ls) (fs <> repeat TBool) ds) <> ")"
renderArg ls (TArray et _) (DArr ds) = "[" <> intercalate ", " (map (renderArg ls et) ds) <> "]"
renderArg ls (TDArray et) (DArr ds) = "[" <> intercalate ", " (map (renderArg ls et) ds) <> "]"
renderArg _ _ v = renderValue v
