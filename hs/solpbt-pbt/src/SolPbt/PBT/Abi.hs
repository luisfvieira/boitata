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
  _ -> Nothing

dynamic :: Ty -> Bool
dynamic t = case t of
  TMem t' -> dynamic t'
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
-- @Error(string)@), em UTF-8.
abiEncodeString :: String -> [Word8]
abiEncodeString s = word 32 <> word (toInteger (length bs)) <> bs <> replicate pad 0
  where
    bs = concatMap utf8 s
    pad = (32 - length bs `mod` 32) `mod` 32

utf8 :: Char -> [Word8]
utf8 c
  | n < 0x80 = [fromIntegral n]
  | n < 0x800 = [fromIntegral (0xc0 + n `shiftR` 6), cont n]
  | n < 0x10000 = [fromIntegral (0xe0 + n `shiftR` 12), cont (n `shiftR` 6), cont n]
  | otherwise = [fromIntegral (0xf0 + n `shiftR` 18), cont (n `shiftR` 12), cont (n `shiftR` 6), cont n]
  where
    n = ord c
    cont x = fromIntegral (0x80 + x .&. 0x3f)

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
