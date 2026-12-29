-- | As tags NatSpec de um arquivo MiniSol (F10, ADR 0025): os comentários
-- @///@ e @/** ... */@ antes de um contrato, de um construtor ou de uma
-- função, separados em tags (@\@notice@, @\@custom:boitata-args@, ...).
--
-- A especificação descarta os comentários (seção Léxico), e o parser também:
-- as tags não fazem parte da forma concreta nem da semântica. A CLI lê as
-- tags @\@custom:boitata-*@ para configurar a implantação. Este módulo é um
-- leitor léxico à parte, que só reconhece onde começam as declarações; ele
-- roda sobre arquivos que o parser aceita.
module SolPbt.Syntax.NatSpec
  ( DocTarget (..)
  , DocTag (..)
  , natspecTags
  ) where

import Data.Char (isAlphaNum, isSpace)
import Data.List (dropWhileEnd, isPrefixOf)
import qualified Data.Text as T

-- | A declaração documentada.
data DocTarget
  = DocContract              -- ^ o contrato (ou interface)
  | DocConstructor
  | DocFunction String
  | DocOther                 -- ^ outra declaração do contrato (variável, evento, modificador...)
  deriving (Eq, Show)

data DocTag = DocTag
  { docContract :: String    -- ^ o contrato da declaração
  , docTarget :: DocTarget
  , docTag :: String         -- ^ o nome da tag, sem @\@@ (@custom:boitata-args@)
  , docValue :: String       -- ^ o texto da tag, com as linhas de continuação unidas
  , docLine :: Int           -- ^ a linha da tag
  }
  deriving (Eq, Show)

data Token
  = TDoc Int String          -- ^ uma linha de comentário NatSpec (sem @///@ nem @*@)
  | TWord String
  | TSym Char
  deriving (Eq, Show)

-- | As tags de todas as declarações documentadas, na ordem do arquivo.
natspecTags :: T.Text -> [DocTag]
natspecTags = declarations . tokens 1 . T.unpack

tokens :: Int -> String -> [Token]
tokens _ [] = []
tokens ln s@(c : rest)
  | c == '\n' = tokens (ln + 1) rest
  | isSpace c = tokens ln rest
  | "///" `isPrefixOf` s =
      let (line, more) = break (== '\n') (drop 3 s)
      in TDoc ln line : tokens ln more
  | "//" `isPrefixOf` s = tokens ln (dropWhile (/= '\n') s)
  | "/**" `isPrefixOf` s, not ("/**/" `isPrefixOf` s) =
      let (body, more) = blockComment (drop 3 s)
          ls = lines body
      in [TDoc (ln + i) (stripStar l) | (i, l) <- zip [0 ..] ls] <> tokens (ln + countNl body) more
  | "/*" `isPrefixOf` s =
      let (body, more) = blockComment (drop 2 s)
      in tokens (ln + countNl body) more
  | c == '"' || c == '\'' =
      let (str, more) = stringLit c rest
      in TSym '"' : tokens (ln + countNl str) more
  | isWord c =
      let (w, more) = span isWord s
      in TWord w : tokens ln more
  | otherwise = TSym c : tokens ln rest
  where
    isWord ch = isAlphaNum ch || ch == '_' || ch == '$'
    countNl = length . filter (== '\n')
    stripStar l = case dropWhile isSpace l of
      '*' : more -> more
      l' -> l'

blockComment :: String -> (String, String)
blockComment = go []
  where
    go acc ('*' : '/' : more) = (reverse acc, more)
    go acc (ch : more) = go (ch : acc) more
    go acc [] = (reverse acc, [])

stringLit :: Char -> String -> (String, String)
stringLit q = go []
  where
    go acc ('\\' : ch : more) = go (ch : '\\' : acc) more
    go acc (ch : more)
      | ch == q = (reverse acc, more)
      | otherwise = go (ch : acc) more
    go acc [] = (reverse acc, [])

-- | Associa os comentários pendentes à declaração seguinte. A profundidade
-- das chaves diz se a declaração é de nível de arquivo (contrato) ou de
-- contrato (construtor, função).
declarations :: [Token] -> [DocTag]
declarations = go (0 :: Int) "" []
  where
    go _ _ _ [] = []
    go d cur pend (t : ts) = case t of
      TDoc ln l -> go d cur (pend <> [(ln, l)]) ts
      TWord w
        | d == 0, w `elem` ["contract", "interface", "library"], TWord n : ts' <- ts ->
            attach n DocContract pend <> go d n [] ts'
        | w == "abstract" -> go d cur pend ts
        | d == 1, w == "constructor" -> attach cur DocConstructor pend <> go d cur [] ts
        | d == 1, w == "function", TWord n : ts' <- ts ->
            attach cur (DocFunction n) pend <> go d cur [] ts'
        | d == 1, not (null pend) -> attach cur DocOther pend <> go d cur [] ts
        | otherwise -> go d cur [] ts
      TSym '{' -> go (d + 1) cur [] ts
      TSym '}' -> go (max 0 (d - 1)) (if d <= 1 then "" else cur) [] ts
      TSym _ -> go d cur [] ts
    attach c tgt pend = [DocTag c tgt n v ln | (ln, n, v) <- tagsOf pend]

-- | Separa as linhas de um comentário em tags: uma linha que começa com
-- @\@nome@ abre uma tag, e as linhas seguintes sem tag continuam o texto
-- dela. O texto antes da primeira tag é o @\@notice@ implícito, que fica de
-- fora.
tagsOf :: [(Int, String)] -> [(Int, String, String)]
tagsOf = finish . foldl step (Nothing, [])
  where
    step (open, done) (ln, raw) = case trim raw of
      '@' : more ->
        let (n, v) = break isSpace more
        in (Just (ln, n, trim v), close open done)
      l -> case open of
        Just (ln0, n, v) | not (null l) -> (Just (ln0, n, trim (v <> " " <> l)), done)
        _ -> (open, done)
    close (Just x) done = done <> [x]
    close Nothing done = done
    finish (open, done) = close open done
    trim = dropWhileEnd isSpace . dropWhile isSpace
