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
  , callArgs :: [Value]
  }
  deriving (Eq, Show)

callEntryName :: Call -> String
callEntryName = entryName . entrySig . callEntry

callTx :: Call -> TxSpec
callTx (Call from e args) = CallTx from (entryAddress e) (entryName (entrySig e)) args

-- | Nomes para endereços conhecidos (atores, contratos), usados nos relatórios.
type Labels = [(Address, String)]

renderAddr :: Labels -> Address -> String
renderAddr ls a = maybe (renderAddress a) id (lookup a ls)

-- | @alice → MyTokenM1(0xc0000000).transfer(bob, 1)@
renderCall :: Labels -> Call -> String
renderCall ls (Call from e args) =
  renderAddr ls from <> " → " <> entryContract e <> "(" <> renderAddr ls (entryAddress e) <> ")."
  <> entryName (entrySig e) <> "(" <> intercalate ", " (zipWith (renderArg ls) tys args) <> ")"
  where
    tys = entryParams (entrySig e) <> repeat TBool

-- | Um argumento, de acordo com o tipo do parâmetro.
renderArg :: Labels -> Ty -> Value -> String
renderArg ls TAddress (VInt a) = if a == 0 then "address(0)" else renderAddr ls a
renderArg _ (TUint n) (VInt z)
  | z == 2 ^ n - 1 = "type(uint" <> show n <> ").max"
renderArg _ _ v = renderValue v
