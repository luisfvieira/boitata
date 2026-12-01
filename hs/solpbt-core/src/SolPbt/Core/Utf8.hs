-- | Strings do MiniSol (F13a, ADR 0031). No núcleo, uma string é a sequência
-- de bytes: a @string@ do Rocq, extraída como 'String', com um 'Char' de 0 a
-- 255 por byte. O parser já produz os bytes UTF-8 dos literais; estas funções
-- convertem texto Haskell (pontos de código) para essa representação e de
-- volta, e escrevem uma string como literal Solidity.
module SolPbt.Core.Utf8
  ( encodeUtf8
  , decodeUtf8
  , renderStringLit
  ) where

import Data.Bits (shiftL, shiftR, (.&.), (.|.))
import Data.Char (chr, ord)
import Numeric (showHex)

-- | Os bytes UTF-8 de um texto, um 'Char' por byte.
encodeUtf8 :: String -> String
encodeUtf8 = concatMap enc
  where
    enc c
      | n < 0x80 = [c]
      | n < 0x800 = map chr [0xc0 .|. shiftR n 6, cont n]
      | n < 0x10000 = map chr [0xe0 .|. shiftR n 12, cont (shiftR n 6), cont n]
      | otherwise = map chr [0xf0 .|. shiftR n 18, cont (shiftR n 12), cont (shiftR n 6), cont n]
      where
        n = ord c
    cont x = 0x80 .|. (x .&. 0x3f)

-- | O texto de uma sequência de bytes em UTF-8, se ela for válida.
decodeUtf8 :: String -> Maybe String
decodeUtf8 [] = Just []
decodeUtf8 (b : bs)
  | n < 0x80 = (chr n :) <$> decodeUtf8 bs
  | n .&. 0xe0 == 0xc0 = multi 1 (n .&. 0x1f) 0x80
  | n .&. 0xf0 == 0xe0 = multi 2 (n .&. 0x0f) 0x800
  | n .&. 0xf8 == 0xf0 = multi 3 (n .&. 0x07) 0x10000
  | otherwise = Nothing
  where
    n = ord b
    multi k v0 lo = case splitAt k bs of
      (cs, rest)
        | length cs == k, all ((== 0x80) . (.&. 0xc0) . ord) cs ->
            let v = foldl (\a c -> shiftL a 6 .|. (ord c .&. 0x3f)) v0 cs
             in if v >= lo && v <= 0x10ffff && (v < 0xd800 || v > 0xdfff)
                  then (chr v :) <$> decodeUtf8 rest
                  else Nothing
      _ -> Nothing

-- | A string como literal Solidity: ASCII imprimível como está, aspas e barra
-- escapadas, e os demais bytes como @\\xNN@, como no pretty-printer.
renderStringLit :: String -> String
renderStringLit s = "\"" <> concatMap esc s <> "\""
  where
    esc '"' = "\\\""
    esc '\\' = "\\\\"
    esc c
      | ord c >= 0x20 && ord c < 0x7f = [c]
      | otherwise = "\\x" <> pad2 (showHex (ord c `mod` 256) "")
    pad2 h = replicate (2 - length h) '0' <> h
