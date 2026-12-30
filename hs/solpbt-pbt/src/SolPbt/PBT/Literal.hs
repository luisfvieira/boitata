{-# LANGUAGE LambdaCase #-}

-- | Os valores escritos à mão na configuração da CLI e nas tags NatSpec
-- @\@custom:boitata-*@ (F10, ADR 0025): argumentos do construtor, quantias de
-- ether, endereços e o dicionário dos geradores.
--
-- A sintaxe:
--
-- * inteiros decimais ou hexadecimais, com @_@ entre os dígitos, notação
--   científica (@1e18@), sinal (@-1@) e unidades (@wei@, @gwei@, @ether@,
--   @seconds@, @minutes@, @hours@, @days@, @weeks@);
-- * @true@ e @false@;
-- * @"texto"@: uma @string@ (em UTF-8); a barra invertida escapa a barra, as aspas, @n@ e @t@;
-- * @actor1@, @actor2@, ...: os atores da campanha;
-- * o nome de um contrato implantado: o endereço dele;
-- * @[a, b, ...]@: um array; @(a, b, ...)@: uma struct, com os campos na
--   ordem da declaração;
-- * @_@ (só como argumento inteiro): o valor que a implantação escolheria.
--
-- Os valores são conferidos contra o tipo do parâmetro.
module SolPbt.PBT.Literal
  ( Lit (..)
  , LitEnv (..)
  , parseLits
  , parseLit
  , typedLit
  , parseAmount
  , parseInteger
  , parseAddressLit
  ) where

import Control.Monad (unless, when)
import Data.Char (isAlphaNum, isDigit, isHexDigit, toLower)
import Data.List (intercalate)
import Data.Void (Void)
import Numeric (readHex)
import SolPbt.Core.World
import Text.Megaparsec
import Text.Megaparsec.Char
import qualified Text.Megaparsec.Char.Lexer as L

-- | Um valor ainda sem tipo.
data Lit
  = LInt Integer
  | LBool Bool
  | LName String           -- ^ ator ou contrato
  | LList [Lit]
  | LTuple [Lit]
  | LDefault               -- ^ @_@
  | LStr String            -- ^ @"texto"@
  deriving (Eq, Show)

-- | Os nomes que um valor pode citar.
data LitEnv = LitEnv
  { litActors :: [Address]               -- ^ @actor1@ é o primeiro
  , litContracts :: [(String, Address)]  -- ^ contratos já implantados
  }

type P = Parsec Void String

sc :: P ()
sc = space

lexeme :: P a -> P a
lexeme = L.lexeme sc

sym :: String -> P String
sym = L.symbol sc

-- | Uma lista de valores separados por vírgulas (vazia se o texto é vazio).
parseLits :: String -> Either String [Lit]
parseLits = runP (sc *> sepBy lit (sym ",") <* eof)

parseLit :: String -> Either String Lit
parseLit = runP (sc *> lit <* eof)

runP :: P a -> String -> Either String a
runP p s = case parse p "" s of
  Left e -> Left ("invalid value: " <> show s <> ": " <> explanation (errorBundlePretty e))
  Right x -> Right x
  where
    -- Depois da posição, o megaparsec mostra três linhas com o trecho e o
    -- acento circunflexo; a explicação vem a seguir.
    explanation t = case filter (not . null) (drop 1 (lines t)) of
      _ : _ : _ : msg@(_ : _) -> intercalate "; " msg
      ls -> intercalate "; " ls

lit :: P Lit
lit = choice
  [ LList <$> between (sym "[") (sym "]") (sepBy lit (sym ","))
  , LTuple <$> between (sym "(") (sym ")") (sepBy lit (sym ","))
  , LInt <$> lexeme number
  , LStr <$> lexeme (char '"' *> manyTill strChar (char '"'))
  , word
  ]
  where
    word = lexeme $ do
      w <- some (satisfy (\c -> isAlphaNum c || c == '_' || c == '$')) <?> "value"
      pure $ case w of
        "true" -> LBool True
        "false" -> LBool False
        "_" -> LDefault
        _ -> LName w

-- | Um caractere de um literal de string, com os escapes simples.
strChar :: P Char
strChar = (char '\\' *> choice ['\\' <$ char '\\', '"' <$ char '"', '\n' <$ char 'n', '\t' <$ char 't'])
  <|> satisfy (/= '\\')

-- | Um inteiro com sinal, notação científica e unidade.
number :: P Integer
number = do
  neg <- option False (True <$ char '-')
  n <- try hex <|> dec
  u <- option 1 (try (some (char ' ') *> unit) <|> unit)
  let v = n * u
  pure (if neg then negate v else v)
  where
    hex = do
      _ <- string "0x" <|> string "0X"
      ds <- some (satisfy (\c -> isHexDigit c || c == '_'))
      case readHex (filter (/= '_') ds) of
        [(v, "")] -> pure v
        _ -> fail "invalid hexadecimal"
    dec = do
      ds <- (:) <$> digitChar <*> many (satisfy (\c -> isDigit c || c == '_'))
      e <- option 0 (try (char' 'e' *> L.decimal))
      pure (read (filter (/= '_') ds) * 10 ^ (e :: Integer))
    unit = choice
      [ u <$ try (string w <* notFollowedBy (satisfy isAlphaNum))
      | (w, u) <- units ] <?> "unit"
    units =
      [ ("wei", 1), ("gwei", 10 ^ (9 :: Int)), ("ether", 10 ^ (18 :: Int))
      , ("seconds", 1), ("minutes", 60), ("hours", 3600), ("days", 86400), ("weeks", 604800) ]

-- | O valor de um tipo; 'Nothing' para @_@.
typedLit :: LitEnv -> Ty -> Lit -> Either String (Maybe Dval)
typedLit _ _ LDefault = Right Nothing
typedLit env t l = Just <$> go t l
  where
    go ty v = case (ty, v) of
      (TMem t', _) -> go t' v
      (TBool, LBool b) -> Right (bool b)
      (TString, LStr x) -> Right (stringV x)
      (TUint n, LInt z) -> inRange ty z 0 (2 ^ n - 1) >> Right (uint z)
      (TInt n, LInt z) -> inRange ty z (-(2 ^ (n - 1))) (2 ^ (n - 1) - 1) >> Right (int z)
      (TBytes m, LInt z) -> inRange ty z 0 (2 ^ (8 * m) - 1) >> Right (bytes z)
      (TEnum _ n, LInt z) -> inRange ty z 0 (n - 1) >> Right (uint z)
      (_, LInt z) | isAddr ty -> inRange ty z 0 (2 ^ (160 :: Int) - 1) >> Right (address z)
      (_, LName x) | isAddr ty -> address <$> nameAddr x
      (TStruct _ fs, LTuple vs) -> do
        when (length fs /= length vs) $
          Left ("struct with " <> show (length fs) <> " fields and " <> show (length vs) <> " values")
        structV <$> sequence (zipWith go fs vs)
      (TArray et n, LList vs) -> do
        unless (toInteger (length vs) == n) $
          Left ("array of " <> show n <> " elements and " <> show (length vs) <> " values")
        arrayV <$> traverse (go et) vs
      (TDArray et, LList vs) -> arrayV <$> traverse (go et) vs
      (_, LDefault) -> Left "_ is only valid as a whole argument"
      _ -> Left ("value " <> showLit v <> " is not of type " <> showTy ty)
    isAddr ty = case ty of
      TAddress -> True
      TAddrPay -> True
      TContract _ -> True
      _ -> False
    nameAddr x = case actorIndex x of
      Just i | i >= 1, i <= length (litActors env) -> Right (litActors env !! (i - 1))
      Just _ -> Left (x <> ": the campaign has " <> show (length (litActors env)) <> " actors")
      Nothing -> maybe (Left (x <> " is neither an actor nor a deployed contract")) Right
                   (lookup x (litContracts env))
    actorIndex x = case splitAt 5 x of
      ("actor", ds@(_ : _)) | all isDigit ds -> Just (read ds :: Int)
      _ -> Nothing
    inRange ty z lo hi =
      unless (lo <= z && z <= hi) (Left (show z <> " out of the range of " <> showTy ty))

showLit :: Lit -> String
showLit = \case
  LInt z -> show z
  LBool b -> map toLower (show b)
  LName x -> x
  LList vs -> "[" <> intercalate ", " (map showLit vs) <> "]"
  LTuple vs -> "(" <> intercalate ", " (map showLit vs) <> ")"
  LDefault -> "_"
  LStr x -> show x

showTy :: Ty -> String
showTy = \case
  TBool -> "bool"
  TUint n -> "uint" <> show n
  TInt n -> "int" <> show n
  TBytes m -> "bytes" <> show m
  TAddress -> "address"
  TString -> "string"
  TAddrPay -> "address payable"
  TContract c -> c
  TEnum e _ -> e
  TStruct s _ -> s
  TArray t n -> showTy t <> "[" <> show n <> "]"
  TDArray t -> showTy t <> "[]"
  TMem t -> showTy t
  TMapping _ _ -> "mapping"

-- | Uma quantia de wei, não negativa (@100 ether@, @7@, @1e18@).
parseAmount :: String -> Either String Integer
parseAmount s = do
  z <- parseInteger s
  if z < 0 then Left ("negative amount: " <> s) else Right z

-- | Um inteiro, com unidade opcional.
parseInteger :: String -> Either String Integer
parseInteger s = parseLit s >>= \case
  LInt z -> Right z
  _ -> Left ("not an integer: " <> show s)

-- | Um endereço (inteiro de até 160 bits).
parseAddressLit :: String -> Either String Address
parseAddressLit s = do
  z <- parseInteger s
  if z < 0 || z >= 2 ^ (160 :: Int) then Left ("address out of range: " <> s) else Right z
