-- | Chamadas geradas pelo motor: uma transação de chamada que lembra a
-- assinatura da entrada chamada, para gerar, reduzir e exibir os argumentos
-- de acordo com os tipos.
module SolPbt.PBT.Call
  ( -- * Alvos
    Entry (..)
  , targetEntries
    -- * Chamadas
  , Call (..)
  , callTx
  , callEntryName
    -- * Exibição
  , Labels
  , renderCall
  , renderArg
  , renderAddr
  ) where

import Data.List (intercalate)
import SolPbt.Core.World

-- | Uma entrada externa de um contrato implantado.
data Entry = Entry
  { entryAddress :: Address
  , entryContract :: String
  , entrySig :: EntrySig
  }
  deriving (Eq, Show)

-- | As funções @public@/@external@ dos contratos implantados nos endereços
-- dados. Getters ficam de fora: não mudam o estado nem podem falhar com
-- @Panic@. 'Left' se um endereço não tem código.
targetEntries :: World -> [Address] -> Either String [Entry]
targetEntries w = fmap concat . traverse entriesAt
  where
    entriesAt a = case codeAt a w >>= \n -> (,) n <$> findContract n w of
      Nothing -> Left ("sem contrato no endereço " <> renderAddress a)
      Just (n, c) ->
        Right [Entry a n s | s <- externalInterface c, entryKind s == FunctionEntry]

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
