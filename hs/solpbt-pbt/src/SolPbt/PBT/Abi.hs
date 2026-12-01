-- | Codificação ABI dos valores profundos, para os testes Foundry exportados
-- (ADR 0023): os argumentos do construtor e de chamadas com arrays ou
-- structs, e os dados de retorno e de revert que o modo estrito compara com
-- os do EVM. Segue a especificação da ABI do Solidity (cabeça e cauda;
-- inteiros em 32 bytes, @bytesM@ alinhado à esquerda).
module SolPbt.PBT.Abi
  ( abiEncode
  , abiEncodeString
  , word
  , hexBytes
  , ExpectedData (..)
  , revertData
  , parseSignature
  , canonicalType
  , Topic (..)
  , eventEncoding
  ) where

import Data.Bits (shiftL, shiftR, (.&.))
import Data.Char (isDigit, ord)
import Data.Word (Word8)
import Numeric (showHex)
import SolPbt.Core.World

-- | Os dados esperados: bytes prontos, ou o seletor de um erro customizado
-- (calculado pelo próprio Solidity, @bytes4(keccak256(sig))@) seguido dos
-- argumentos codificados.
data ExpectedData
  = RawData [Word8]
  | SelectorData String [Word8]
  deriving (Eq, Show)

-- | Os 32 bytes de um inteiro (módulo 2^256: negativos em complemento de 2).
word :: Integer -> [Word8]
word z = [fromInteger ((v `shiftR` (8 * i)) .&. 0xff) | i <- [31, 30 .. 0]]
  where
    v = z `mod` (2 ^ (256 :: Int))

-- | @hex"..."@: os bytes em hexadecimal, sem prefixo.
hexBytes :: [Word8] -> String
hexBytes = concatMap (\b -> let s = showHex b "" in if length s == 1 then '0' : s else s)

-- | A codificação de uma lista de valores com os tipos dados, como os
-- argumentos de uma chamada ou os valores de retorno. 'Nothing' se um valor
-- não tem a forma do tipo.
abiEncode :: [Ty] -> [Dval] -> Maybe [Word8]
abiEncode ts ds
  | length ts /= length ds = Nothing
  | otherwise = encodeTuple ts ds

encodeTuple :: [Ty] -> [Dval] -> Maybe [Word8]
encodeTuple ts ds = do
  parts <- sequence (zipWith encode ts ds)
  let headSize = sum (map headLen ts)
      go _ [] = ([], [])
      go off ((t, p) : rest)
        | dynamic t = let (hs, tl) = go (off + length p) rest in (word (toInteger off) <> hs, p <> tl)
        | otherwise = let (hs, tl) = go off rest in (p <> hs, tl)
      (heads, tails) = go headSize (zip ts parts)
  pure (heads <> tails)

encode :: Ty -> Dval -> Maybe [Word8]
encode t d = case (t, d) of
  (TMem t', _) -> encode t' d
  (TBool, DVal (VBool b)) -> Just (word (if b then 1 else 0))
  (TUint _, DVal (VInt z)) -> Just (word z)
  (TInt _, DVal (VInt z)) -> Just (word z)
  (TAddress, DVal (VInt z)) -> Just (word z)
  (TAddrPay, DVal (VInt z)) -> Just (word z)
  (TContract _, DVal (VInt z)) -> Just (word z)
  (TEnum _ _, DVal (VInt z)) -> Just (word z)
  (TBytes m, DVal (VInt z)) -> Just (word (z `shiftL` fromInteger (8 * (32 - m))))
  (TDArray et, DArr xs) -> (word (toInteger (length xs)) <>) <$> encodeTuple (map (const et) xs) xs
  (TArray et n, DArr xs) | toInteger (length xs) == n -> encodeTuple (map (const et) xs) xs
  (TStruct _ fs, DTup xs) | length fs == length xs -> encodeTuple fs xs
  (TString, DVal (VStr x)) -> Just (word (toInteger (length bs)) <> padded bs)
    where bs = strBytes x
  _ -> Nothing

-- | Os bytes de uma string (um 'Char' por byte, ADR 0031).
strBytes :: String -> [Word8]
strBytes = map (fromIntegral . ord)

-- | Completa com zeros até um múltiplo de 32 bytes.
padded :: [Word8] -> [Word8]
padded bs = bs <> replicate ((32 - length bs `mod` 32) `mod` 32) 0

dynamic :: Ty -> Bool
dynamic t = case t of
  TMem t' -> dynamic t'
  TString -> True
  TDArray _ -> True
  TArray et _ -> dynamic et
  TStruct _ fs -> any dynamic fs
  _ -> False

headLen :: Ty -> Int
headLen t
  | dynamic t = 32
  | otherwise = staticLen t

staticLen :: Ty -> Int
staticLen t = case t of
  TMem t' -> staticLen t'
  TArray et n -> fromInteger n * staticLen et
  TStruct _ fs -> sum (map staticLen fs)
  _ -> 32

-- | A codificação de um único argumento @string@ (a mensagem de
-- @Error(string)@). A string já são os bytes (UTF-8 nos literais), um 'Char'
-- por byte: codificá-la de novo em UTF-8 duplicaria os bytes acima de 0x7f.
abiEncodeString :: String -> [Word8]
abiEncodeString s = word 32 <> word (toInteger (length bs)) <> padded bs
  where
    bs = strBytes s

-- | Os dados de revert de um resultado do interpretador.
revertData :: Revert -> Maybe ExpectedData
revertData r = case r of
  RevertEmpty -> Just (RawData [])
  RevertError m -> Just (RawData ([0x08, 0xc3, 0x79, 0xa0] <> abiEncodeString m))
  RevertPanic c -> Just (RawData ([0x4e, 0x48, 0x7b, 0x71] <> word c))
  RevertCustom sig ds -> do
    (_, ts) <- parseSignature sig
    SelectorData sig <$> abiEncode ts ds

-- | O nome e os tipos de uma assinatura canônica, como
-- @Bad(uint256,(address,uint64)[])@. Tuplas viram structs sem nome.
parseSignature :: String -> Maybe (String, [Ty])
parseSignature sig = case break (== '(') sig of
  (name, '(' : rest) | not (null rest), last rest == ')' -> (,) name <$> tyList (init rest)
  _ -> Nothing
  where
    tyList "" = Just []
    tyList s = traverse tyOf (splitTop s)
    splitTop = go (0 :: Int) ""
      where
        go _ acc [] = [reverse acc]
        go 0 acc (',' : cs) = reverse acc : go 0 "" cs
        go k acc (c : cs) = go (k + depth c) (c : acc) cs
        depth '(' = 1
        depth ')' = -1
        depth _ = 0
    tyOf s = do
      (base, suffix) <- splitBase s
      t0 <- baseTy base
      arrays t0 suffix
    splitBase s@('(' : _) = let k = closing s in Just (take (k + 1) s, drop (k + 1) s)
    splitBase s = Just (break (== '[') s)
    closing s = go (0 :: Int) 0 s
      where
        go _ i [] = i
        go d i (c : cs)
          | c == '(' = go (d + 1) (i + 1) cs
          | c == ')' = if d == 1 then i else go (d - 1) (i + 1) cs
          | otherwise = go d (i + 1) cs
    baseTy b = case b of
      "bool" -> Just TBool
      "address" -> Just TAddress
      "string" -> Just TString
      '(' : inner -> TStruct "" <$> tyList (init inner)
      _ | Just n <- sized "uint" b -> Just (TUint n)
        | Just n <- sized "int" b -> Just (TInt n)
        | Just m <- sized "bytes" b -> Just (TBytes m)
        | otherwise -> Nothing
    sized p b
      | take (length p) b == p, let ds = drop (length p) b, not (null ds), all isDigit ds = Just (read ds)
      | otherwise = Nothing
    arrays t "" = Just t
    arrays t ('[' : rest) = case break (== ']') rest of
      ("", ']' : more) -> arrays (TDArray t) more
      (ds, ']' : more) | all isDigit ds -> arrays (TArray t (read ds)) more
      _ -> Nothing
    arrays _ _ = Nothing

-- | O tipo como aparece numa assinatura canônica: contratos viram
-- @address@, enums @uint8@ e structs tuplas.
canonicalType :: Ty -> Maybe String
canonicalType t = case t of
  TMem t' -> canonicalType t'
  TBool -> Just "bool"
  TUint n -> Just ("uint" <> show n)
  TInt n -> Just ("int" <> show n)
  TBytes m -> Just ("bytes" <> show m)
  TAddress -> Just "address"
  TString -> Just "string"
  TAddrPay -> Just "address"
  TContract _ -> Just "address"
  TEnum _ _ -> Just "uint8"
  TStruct _ fs -> (\xs -> "(" <> commaList xs <> ")") <$> traverse canonicalType fs
  TArray et n -> (<> ("[" <> show n <> "]")) <$> canonicalType et
  TDArray et -> (<> "[]") <$> canonicalType et
  TMapping _ _ -> Nothing
  where
    commaList [] = ""
    commaList [x] = x
    commaList (x : xs) = x <> "," <> commaList xs

-- | Um tópico de um log: uma palavra pronta, ou o keccak256 de bytes (um
-- argumento @indexed@ de tipo referência), calculado pelo próprio Solidity.
data Topic
  = TopicWord [Word8]
  | TopicHash [Word8]
  deriving (Eq, Show)

-- | O log de um evento com os parâmetros dados: a assinatura canônica (o
-- primeiro tópico é o keccak256 dela), os demais tópicos (os argumentos
-- @indexed@) e os dados (os outros argumentos, codificados juntos).
-- Um argumento @indexed@ de tipo referência vira o keccak256 da codificação
-- \"in place\" da especificação da ABI: os elementos e campos em sequência,
-- cada um em 32 bytes, sem comprimentos; uma @string@ indexada, o keccak256
-- dos seus bytes, e uma @string@ dentro de um array ou struct, os bytes
-- completados até um múltiplo de 32.
eventEncoding :: String -> [(Ty, Bool)] -> [Dval] -> Maybe (String, [Topic], [Word8])
eventEncoding name ps ds
  | length ps /= length ds = Nothing
  | otherwise = do
      tys <- traverse (canonicalType . fst) ps
      let sig = name <> "(" <> sepBy tys <> ")"
      topics <- sequence [topic t d | ((t, True), d) <- zip ps ds]
      dat <- abiEncode [t | (t, False) <- ps] [d | ((_, False), d) <- zip ps ds]
      pure (sig, topics, dat)
  where
    sepBy [] = ""
    sepBy [x] = x
    sepBy (x : xs) = x <> "," <> sepBy xs
    topic t d
      | TString <- t, DVal (VStr x) <- d = Just (TopicHash (strBytes x))
      | reference t = TopicHash <$> inPlace t d
      | otherwise = TopicWord <$> encode t d
    reference t = case t of
      TMem t' -> reference t'
      TString -> True
      TArray _ _ -> True
      TDArray _ -> True
      TStruct _ _ -> True
      _ -> False
    inPlace t d = case (t, d) of
      (TMem t', _) -> inPlace t' d
      (TArray et _, DArr xs) -> concat <$> traverse (inPlace et) xs
      (TDArray et, DArr xs) -> concat <$> traverse (inPlace et) xs
      (TStruct _ fs, DTup xs) | length fs == length xs -> concat <$> sequence (zipWith inPlace fs xs)
      (TString, DVal (VStr x)) -> Just (padded (strBytes x))
      _ -> encode t d
