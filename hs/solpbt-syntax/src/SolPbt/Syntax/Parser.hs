{-# LANGUAGE OverloadedStrings #-}

-- | Análise sintática do MiniSol (F7, ADR 0022): texto → CST
-- ("SolPbt.Syntax.Cst").
--
-- Segue a gramática da seção "Sintaxe concreta" e o léxico da especificação
-- (@docs/semantica/cap-sintaxe-concreta.tex@, @cap-lexico.tex@). As palavras
-- reservadas e as formas de recursos fora do MiniSol são reconhecidas e
-- rejeitadas aqui, com o identificador @OUT-*@ ou @R-*@ correspondente; as
-- restrições que dependem dos nomes declarados ficam para
-- "SolPbt.Syntax.Lower".
module SolPbt.Syntax.Parser
  ( parseCst
  , versionAdmits
  ) where

import Control.Monad (unless, void, when)
import Data.Bits (shiftR, (.&.), (.|.))
import Data.Char (chr, digitToInt, isAsciiLower, isAsciiUpper, isDigit, isHexDigit, ord)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Maybe (fromMaybe, isJust)
import Data.Ratio (denominator, numerator, (%))
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as T
import Data.Void ()
import Text.Megaparsec hiding (Pos)
import Text.Megaparsec.Char
import qualified Text.Megaparsec.Char.Lexer as L

import SolPbt.Core.Interp
  ( Binop (..)
  , Mutability (..)
  , Sty (..)
  , Unop (..)
  , Visibility (..)
  )
import SolPbt.Syntax.Cst

-- * Erros

data PErr = PErr Kind (Maybe Text) Text
  deriving (Eq, Show)

-- Megaparsec exige 'Ord' nos erros customizados.
instance Ord PErr where
  compare (PErr _ c1 m1) (PErr _ c2 m2) = compare (c1, m1) (c2, m2)

instance ShowErrorComponent PErr where
  showErrorComponent (PErr _ _ m) = T.unpack m

type P = Parsec PErr Text

failAt :: Int -> Kind -> Maybe Text -> Text -> P a
failAt o k c m = parseError (FancyError o (Set.singleton (ErrorCustom (PErr k c m))))

outOfScope :: Int -> Text -> Text -> P a
outOfScope o code = failAt o KOutOfScope (Just code)

restriction :: Int -> Text -> Text -> P a
restriction o code = failAt o KRestriction (Just code)

syntaxAt :: Int -> Text -> P a
syntaxAt o = failAt o KSyntax Nothing

-- | O texto de um arquivo MiniSol como CST.
parseCst :: FilePath -> Text -> Either Diagnostic [TopDecl]
parseCst file src = case runParser unitP file src of
  Right ds -> Right ds
  Left b ->
    let (e :| _, _) = attachSourcePos errorOffset (bundleErrors b) (bundlePosState b)
        (err, sp) = e
        p = Just (Pos (unPos (sourceLine sp)) (unPos (sourceColumn sp)))
    in Left $ case err of
         FancyError _ xs | ErrorCustom (PErr k c m) : _ <- Set.toList xs -> Diagnostic p k c m
         _ -> Diagnostic p KSyntax Nothing (T.strip (T.pack (parseErrorTextPretty err)))

-- * Léxico

sc :: P ()
sc = L.space space1 (L.skipLineComment "//") (L.skipBlockComment "/*" "*/")

lexeme :: P a -> P a
lexeme = L.lexeme sc

symbol :: Text -> P ()
symbol = void . L.symbol sc

getPos :: P Pos
getPos = do
  sp <- getSourcePos
  pure (Pos (unPos (sourceLine sp)) (unPos (sourceColumn sp)))

isIdStart, isIdChar :: Char -> Bool
isIdStart c = isAsciiUpper c || isAsciiLower c || c == '$' || c == '_'
isIdChar c = isIdStart c || isDigit c

rawWord :: P Text
rawWord = T.cons <$> satisfy isIdStart <*> takeWhileP Nothing isIdChar

-- | Uma palavra-chave (sem ser prefixo de um identificador).
kw :: Text -> P ()
kw s = lexeme (try (string s *> notFollowedBy (satisfy isIdChar)))

-- | Os operadores, para que um operador não seja lido como prefixo de outro
-- mais longo (@<@ de @<<=@).
operators :: [Text]
operators =
  [ "**", "*", "*=", "/", "/=", "%", "%=", "+", "++", "+=", "-", "--", "-=", "<<", "<<="
  , "<", "<=", ">>", ">>=", ">>>", ">", ">=", "==", "=", "=>", "!=", "!", "&&", "&", "&="
  , "||", "|", "|=", "^", "^=", "~", "?", ":"
  ]

op :: Text -> P ()
op s = lexeme . try $ do
  _ <- string s
  notFollowedBy (choice [string (T.drop (T.length s) l) | l <- operators, s `T.isPrefixOf` l, l /= s])

semi, comma :: P ()
semi = symbol ";"
comma = symbol ","

parens, braces, brackets :: P a -> P a
parens = between (symbol "(") (symbol ")")
braces = between (symbol "{") (symbol "}")
brackets = between (symbol "[") (symbol "]")

-- | Palavras-chave do MiniSol (não podem ser identificadores).
keywords :: Set.Set Text
keywords = Set.fromList $
  [ "contract", "interface", "struct", "enum", "event", "error", "modifier", "function"
  , "constructor", "receive", "fallback", "returns", "return", "if", "else", "while", "do"
  , "for", "break", "continue", "emit", "try", "catch", "unchecked", "delete", "new"
  , "true", "false", "public", "external", "internal", "private", "pure", "view", "payable"
  , "constant", "immutable", "indexed", "memory", "storage", "mapping", "type", "pragma"
  , "bool", "address", "string", "uint", "int", "wei", "gwei", "ether", "seconds"
  , "minutes", "hours", "days", "weeks"
  ]
  <> ["uint" <> tshow n | n <- widths] <> ["int" <> tshow n | n <- widths]
  <> ["bytes" <> tshow m | m <- [1 .. 32 :: Int]]
  where widths = [8, 16 .. 256 :: Int]

-- | Palavras reservadas do Solidity fora do MiniSol: o recurso e o identificador.
reserved :: Text -> Maybe (Kind, Maybe Text, Text)
reserved w = case w of
  _ | w `elem` ["is", "abstract", "virtual", "override"] ->
        out "OUT-INHERITANCE" "inheritance"
    | w `elem` ["library", "using"] -> out "OUT-LIBRARY" "libraries and `using for`"
    | w == "assembly" -> out "OUT-ASSEMBLY" "inline assembly"
    | w == "import" -> out "OUT-IMPORT" "imports (MiniSol works with a single file)"
    | w == "transient" -> out "OUT-TRANSIENT" "transient storage"
    | w == "bytes" -> out "OUT-BYTES" "dynamic `bytes`"
    | w `elem` ["fixed", "ufixed"] || isFixed w -> out "OUT-FIXED" "fixed-point types"
    | w == "calldata" ->
        Just (KRestriction, Just "R-CALLDATA", "the `calldata` location is not supported; use `memory`")
    | w == "anonymous" ->
        Just (KRestriction, Just "R-EVENT-ANON", "anonymous events are not supported")
    | w `elem` otherReserved ->
        Just (KSyntax, Nothing, "`" <> w <> "` is a reserved keyword")
    | otherwise -> Nothing
  where
    out c what = Just (KOutOfScope, Just c, "not in MiniSol: " <> what)
    isFixed t = any (\p -> p `T.isPrefixOf` t && T.all (\c -> isDigit c || c == 'x') (T.drop (T.length p) t)
                             && T.any (== 'x') t) ["fixed", "ufixed"]
    otherReserved =
      [ "after", "alias", "apply", "auto", "byte", "case", "copyof", "default", "define", "final"
      , "implements", "in", "inline", "let", "macro", "match", "mutable", "null", "of", "partial"
      , "promise", "reference", "relocatable", "sealed", "sizeof", "static", "supports"
      , "switch", "typedef", "typeof", "var"
      ]

-- | Um identificador; uma palavra reservada é rejeitada com o recurso que ela indica.
ident :: P Ident
ident = do
  o <- getOffset
  w <- lookAhead rawWord
  case reserved w of
    Just (k, c, m) -> lexeme rawWord *> failAt o k c m
    Nothing
      | w `Set.member` keywords -> failure (Just (Tokens (T.head w :| T.unpack (T.tail w)))) (Set.singleton (Label ('i' :| "dentifier")))
      | w == "_" -> failure (Just (Tokens ('_' :| ""))) (Set.singleton (Label ('i' :| "dentifier")))
      | otherwise -> T.unpack <$> lexeme rawWord

-- | Nome de membro depois de @.@: qualquer palavra.
memberName :: P Ident
memberName = T.unpack <$> lexeme rawWord

tshow :: Show a => a -> Text
tshow = T.pack . show

-- * Literais

-- | Unidades de ether e de tempo.
units :: [(Text, Integer)]
units =
  [ ("wei", 1), ("gwei", 10 ^ (9 :: Int)), ("ether", 10 ^ (18 :: Int)), ("seconds", 1)
  , ("minutes", 60), ("hours", 3600), ("days", 86400), ("weeks", 604800)
  ]

numberP :: P Expr
numberP = do
  o <- getOffset
  lit <- lexeme (hexLit <|> decLit)
  case lit of
    Left (z, d) -> do
      u <- optional (lookAhead unitSuffix)
      when (isJust u) $ syntaxAt o "units are not allowed after hexadecimal literals"
      pure (EHex z d)
    Right r -> do
      u <- optional unitSuffix
      let v = r * fromInteger (fromMaybe 1 u)
      unless (denominator v == 1) $
        restriction o "R-LITERAL" "the value of a literal must be an integer"
      unless (abs (numerator v) < 2 ^ (512 :: Int)) $
        restriction o "R-LITERAL" "the value of a literal must be smaller than 2^512"
      pure (ENum (numerator v))
  where
    unitSuffix = choice [m <$ kw u | (u, m) <- units]

-- | Dígitos com @_@ só entre dígitos.
digitsWith :: (Char -> Bool) -> P String
digitsWith ok = do
  o <- getOffset
  s <- T.cons <$> satisfy ok <*> takeWhileP Nothing (\c -> ok c || c == '_')
  let t = T.unpack s
  when (T.head s == '_' || T.last s == '_' || "__" `T.isInfixOf` s) $
    syntaxAt o "`_` is only allowed between digits"
  pure (filter (/= '_') t)

hexLit :: P (Either (Integer, Integer) Rational)
hexLit = do
  _ <- try (string "0x")
  ds <- digitsWith isHexDigit
  notFollowedBy (satisfy isIdChar)
  pure (Left (foldl' (\a c -> a * 16 + toInteger (digitToInt c)) 0 ds, toInteger (length ds)))

decLit :: P (Either (Integer, Integer) Rational)
decLit = do
  o <- getOffset
  (ip, fp) <- (,) <$> digitsWith isDigit <*> optional (try (char '.' *> digitsWith isDigit))
    <|> (,) "" . Just <$> (char '.' *> digitsWith isDigit)
  when (length ip > 1 && take 1 ip == "0") $ syntaxAt o "octal-like literals (leading zeros) are not allowed"
  ex <- optional $ do
    _ <- char 'e' <|> char 'E'
    sgn <- option 1 (-1 <$ char '-')
    e <- digitsWith isDigit
    pure (sgn * read e :: Integer)
  notFollowedBy (satisfy isIdChar)
  let f = fromMaybe "" fp
      mant = read ('0' : ip <> f) :: Integer
      e10 = fromMaybe 0 ex - toInteger (length f)
  when (mant /= 0 && e10 > 1000) $
    restriction o "R-LITERAL" "the value of a literal must be smaller than 2^512"
  when (mant /= 0 && e10 < -4000) $
    restriction o "R-LITERAL" "the value of a literal must be an integer"
  pure . Right $ if e10 >= 0 then fromInteger (mant * 10 ^ e10) else mant % (10 ^ negate e10)

-- | Literais de string adjacentes (concatenados), com escapes resolvidos.
stringsP :: P Expr
stringsP = EStr . concat <$> some (lexeme stringPart)

stringPart :: P String
stringPart = do
  o <- getOffset
  uni <- option False (True <$ try (string "unicode" <* lookAhead (oneOf ['"', '\''])))
  q <- oneOf ['"', '\'']
  concat <$> manyTill (piece o uni q) (char q)
  where
    piece o uni q = escape <|> do
      c <- satisfy (\c -> c /= q && c /= '\\' && c /= '\n' && c /= '\r')
      if ord c >= 0x20 && ord c < 0x7f
        then pure [c]
        else if uni then pure (utf8 c)
        else syntaxAt o "string literals contain only printable ASCII characters; use `unicode\"...\"`"
    escape = char '\\' *> choice
      [ "\\" <$ char '\\', "'" <$ char '\'', "\"" <$ char '"', "\n" <$ char 'n'
      , "\r" <$ char 'r', "\t" <$ char 't', "" <$ char '\n'
      , (\a b -> [chr (digitToInt a * 16 + digitToInt b)]) <$> (char 'x' *> hexDigitChar) <*> hexDigitChar
      , (\ds -> utf8 (chr (foldl' (\a d -> a * 16 + digitToInt d) 0 ds)))
          <$> (char 'u' *> count 4 hexDigitChar)
      ]

-- | Os bytes UTF-8 de um caractere, um 'Char' por byte.
utf8 :: Char -> String
utf8 c
  | n < 0x80 = [c]
  | n < 0x800 = map chr [0xc0 .|. shiftR n 6, 0x80 .|. (n .&. 0x3f)]
  | n < 0x10000 = map chr [0xe0 .|. shiftR n 12, 0x80 .|. (shiftR n 6 .&. 0x3f), 0x80 .|. (n .&. 0x3f)]
  | otherwise =
      map chr [ 0xf0 .|. shiftR n 18, 0x80 .|. (shiftR n 12 .&. 0x3f), 0x80 .|. (shiftR n 6 .&. 0x3f)
              , 0x80 .|. (n .&. 0x3f) ]
  where n = ord c

-- * Tipos

-- | Tipo elementar pela palavra (@uint@ e @int@ são @uint256@ e @int256@).
elemType :: Text -> Maybe Sty
elemType w = case w of
  "bool" -> Just SyBool
  "address" -> Just SyAddress
  "uint" -> Just (SyUint 256)
  "int" -> Just (SyInt 256)
  _ | Just n <- sized "uint", n `elem` widths -> Just (SyUint n)
    | Just n <- sized "int", n `elem` widths -> Just (SyInt n)
    | Just m <- sized "bytes", m >= 1 && m <= 32 -> Just (SyBytes m)
    | otherwise -> Nothing
  where
    widths = [8, 16 .. 256]
    sized p = case T.stripPrefix p w of
      Just ds | not (T.null ds), T.all isDigit ds, T.head ds /= '0' -> Just (read (T.unpack ds))
      _ -> Nothing

elemTypeP :: P Sty
elemTypeP = try $ do
  w <- lookAhead rawWord
  case elemType w of
    Just t -> t <$ lexeme rawWord
    Nothing -> empty

tyP :: P Ty
tyP = do
  base <- baseTyP
  dims <- many (brackets (optional exprP))
  pure (foldl' TyArray base dims)

baseTyP :: P Ty
baseTyP = do
  o <- getOffset
  choice
    [ do kw "mapping"
         symbol "("
         k <- tyP
         _ <- optional ident
         op "=>"
         v <- tyP
         _ <- optional ident
         symbol ")"
         pure (TyMapping k v)
    , kw "function" *> outOfScope o "OUT-FUNCTION-TYPE" "not in MiniSol: function types"
    , do t <- elemTypeP
         if t == SyAddress then option (TyElem SyAddress) (TyElem SyAddrPay <$ kw "payable") else pure (TyElem t)
    , TyString <$ kw "string"
    , TyBytes <$ kw "bytes"
    , TyName <$> sepBy1 ident (try (symbol "." <* lookAhead (satisfy isIdStart)))
    ]

locP :: P Loc
locP = (LMemory <$ kw "memory") <|> (LStorage <$ kw "storage") <|> (LCalldata <$ kw "calldata")

paramP :: P Param
paramP = Param <$> tyP <*> optional locP <*> option "" ident

paramsP :: P [Param]
paramsP = parens (sepBy paramP comma)

-- * Expressões

-- | Expressão completa; uma atribuição, @++@ ou @--@ logo depois é R-ASSIGN-STMT.
exprP :: P Expr
exprP = condE <* noAssign

noAssign :: P ()
noAssign = do
  o <- getOffset
  a <- optional (lookAhead (choice (map op assignOps <> [op "++", op "--"])))
  when (isJust a) $
    restriction o "R-ASSIGN-STMT" "assignments, `++` and `--` are statements and cannot appear inside expressions"

assignOps :: [Text]
assignOps = ["=", "+=", "-=", "*=", "/=", "%=", "|=", "&=", "^=", "<<=", ">>="]

condE :: P Expr
condE = do
  c <- orE
  option c (ECond c <$> (op "?" *> exprP) <*> (op ":" *> condE))

chainl1 :: P a -> P (a -> a -> a) -> P a
chainl1 p o = p >>= rest
  where rest x = (do f <- o; y <- p; rest (f x y)) <|> pure x

binOps :: [(Text, Binop)] -> P (Expr -> Expr -> Expr)
binOps os = choice [EBin b <$ op s | (s, b) <- os]

orE, andE, eqE, relE, borE, bxorE, bandE, shiftE, addE, mulE, powE, unaryE :: P Expr
orE = chainl1 andE (EOr <$ op "||")
andE = chainl1 eqE (EAnd <$ op "&&")
eqE = chainl1 relE (binOps [("==", BEq), ("!=", BNe)])
relE = chainl1 borE (binOps [("<=", BLe), (">=", BGe), ("<", BLt), (">", BGt)])
borE = chainl1 bxorE (binOps [("|", BBitOr)])
bxorE = chainl1 bandE (binOps [("^", BBitXor)])
bandE = chainl1 shiftE (binOps [("&", BBitAnd)])
shiftE = do
  o <- getOffset
  e <- chainl1 addE (binOps [("<<", BShl), (">>", BShr)])
  sar <- optional (lookAhead (op ">>>"))
  when (isJust sar) $ syntaxAt o "`>>>` is not an operator of Solidity 0.8"
  pure e
addE = chainl1 mulE (binOps [("+", BAdd), ("-", BSub)])
mulE = chainl1 powE (binOps [("*", BMul), ("/", BDiv), ("%", BMod)])
powE = do
  b <- unaryE
  option b (EBin BExp b <$> (op "**" *> powE))
unaryE = do
  o <- getOffset
  choice
    [ EUn UNeg <$> (op "-" *> unaryE)
    , EUn UNot <$> (op "!" *> unaryE)
    , EUn UBitNot <$> (op "~" *> unaryE)
    , (op "++" <|> op "--" <|> kw "delete") *>
        restriction o "R-ASSIGN-STMT" "`++`, `--` and `delete` are statements and cannot appear inside expressions"
    , postfixE
    ]

postfixE :: P Expr
postfixE = primaryE >>= suffixes
  where
    suffixes e = (suffix e >>= suffixes) <|> pure e
    suffix e = choice
      [ EMember e <$> (symbol "." *> memberName)
      , EIndex e <$> brackets exprP
      , do opts <- option [] callOpts
           ECall e opts <$> argsP
      ]

-- | @{value: v}@ antes dos argumentos de uma chamada.
callOpts :: P [(Ident, Expr)]
callOpts = try (braces (sepBy ((,) <$> memberName <* op ":" <*> exprP) comma) <* lookAhead (symbol "("))

argsP :: P Args
argsP = parens $
  (Named <$> braces (sepBy ((,) <$> ident <* op ":" <*> exprP) comma))
    <|> (Positional <$> sepBy exprP comma)

primaryE :: P Expr
primaryE = do
  o <- getOffset
  choice
    [ EBool True <$ kw "true"
    , EBool False <$ kw "false"
    , numberP
    , try (string "hex" <* lookAhead (oneOf ['"', '\''])) *>
        restriction o "R-HEX-STRING" "hex string literals (`hex\"...\"`) are not supported"
    , stringsP
    , kw "type" *> (ETypeOf <$> parens tyP)
    , kw "new" *> (ENew <$> tyP)
    , EPayable <$ kw "payable"
    , kw "string" *> restriction o "R-STRING" "`string` is opaque: no conversions, `string.concat`, indexing or length"
    , EElemType <$> elemTypeP
    , parenthesized
    , symbol "[" *> restriction o "R-ARRAY-LITERAL" "array literals are not supported"
    , EId <$> ident
    ]
  where
    parenthesized = do
      symbol "("
      es <- sepBy1 (optional exprP) comma
      symbol ")"
      pure $ case es of
        [Just e] -> e
        _ -> ETuple es

-- * Comandos

blockP :: P [Stmt]
blockP = braces (many stmtP)

stmtP :: P Stmt
stmtP = do
  p <- getPos
  o <- getOffset
  Stmt p <$> choice
    [ SBlock <$> blockP
    , kw "unchecked" *> (SUnchecked <$> blockP)
    , kw "if" *> (SIf <$> parens exprP <*> stmtP <*> optional (kw "else" *> stmtP))
    , kw "while" *> (SWhile <$> parens exprP <*> stmtP)
    , kw "do" *> (SDo <$> stmtP <*> (kw "while" *> parens exprP)) <* semi
    , kw "for" *> forP
    , SBreak <$ kw "break" <* semi
    , SContinue <$ kw "continue" <* semi
    , kw "return" *> (SReturn <$> optional exprP) <* semi
    , SPlaceholder <$ lexeme (try (char '_' <* notFollowedBy (satisfy isIdChar))) <* semi
    , kw "emit" *> (SEmit <$> nameE <*> argsP) <* semi
    , try (kw "revert" <* lookAhead (satisfy isIdStart)) *> (SRevertErr <$> nameE <*> argsP) <* semi
    , kw "try" *> tryP
    , kw "assembly" *> outOfScope o "OUT-ASSEMBLY" "not in MiniSol: inline assembly"
    , declP
    , simpleP <* endSimple
    ]
  where
    nameE = foldl' EMember . EId <$> ident <*> many (symbol "." *> memberName)
    -- @++a + a;@: o incremento não é uma expressão.
    endSimple = do
      o <- getOffset
      semi <|> do
        a <- optional (lookAhead (choice (map op (assignOps <> ["++", "--", "+", "-"]))))
        if isJust a
          then restriction o "R-ASSIGN-STMT" "assignments, `++` and `--` are statements and cannot appear inside expressions"
          else semi

-- | Declaração de local: @T loc x (= e)?;@ ou @(T x, , T y) = e;@.
declP :: P StmtF
declP = tupleDecl <|> singleDecl
  where
    singleDecl = do
      _ <- try (lookAhead (tyP *> optional locP *> ident))
      SVarDecl <$> tyP <*> optional locP <*> ident <*> optional (op "=" *> exprP) <* semi
    tupleDecl = do
      cs <- try $ do
        symbol "("
        cs <- sepBy1 (optional (Param <$> tyP <*> optional locP <*> ident)) comma
        symbol ")"
        op "="
        unless (any isJust cs) empty
        pure cs
      STupleDecl cs <$> exprP <* semi

-- | Comando simples (sem o @;@): atribuição, incremento, @delete@ ou expressão.
simpleP :: P StmtF
simpleP = choice
  [ SDelete <$> (kw "delete" *> postfixE)
  , SIncr BAdd <$> (op "++" *> postfixE)
  , SIncr BSub <$> (op "--" *> postfixE)
  , tupleAssign
  , do e <- condE
       choice
         [ SIncr BAdd e <$ op "++"
         , SIncr BSub e <$ op "--"
         , do o <- choice [b <$ op s | (s, b) <- compound] <|> (Nothing <$ op "=")
              SAssign e o <$> exprP
         , pure (SExpr e)
         ]
  ]
  where
    compound =
      [ ("+=", Just BAdd), ("-=", Just BSub), ("*=", Just BMul), ("/=", Just BDiv), ("%=", Just BMod)
      , ("|=", Just BBitOr), ("&=", Just BBitAnd), ("^=", Just BBitXor), ("<<=", Just BShl)
      , (">>=", Just BShr) ]
    tupleAssign = do
      ts <- try $ do
        symbol "("
        ts <- sepBy (optional exprP) comma
        symbol ")"
        op "="
        when (length ts < 2) empty
        pure ts
      STupleAssign ts <$> exprP

forP :: P StmtF
forP = do
  symbol "("
  i <- (Nothing <$ semi) <|> (Just <$> initP)
  c <- optional exprP <* semi
  pp <- getPos
  s <- optional (Stmt pp <$> simpleP)
  symbol ")"
  SFor i c s <$> stmtP
  where
    initP = do
      p <- getPos
      Stmt p <$> (declP <|> (simpleP <* semi))

tryP :: P StmtF
tryP = do
  call <- postfixE
  rets <- option [] (kw "returns" *> paramsP)
  body <- blockP
  cs <- some catchP
  pure (STry call rets body cs)
  where
    catchP = do
      p <- getPos
      kw "catch"
      o <- getOffset
      choice
        [ CatchAll p <$> blockP
        , do w <- lookAhead (optional rawWord)
             case w of
               Just "Error" -> do
                 _ <- lexeme rawWord
                 x <- parens (kw "string" *> kw "memory" *> optional ident)
                 CatchError p x <$> blockP
               Just "Panic" -> do
                 _ <- lexeme rawWord
                 x <- parens $ do
                   t <- elemTypeP
                   unless (t == SyUint 256) $ syntaxAt o "the `Panic` clause takes a `uint256`"
                   optional ident
                 CatchPanic p x <$> blockP
               _ -> do
                 bytesClause <- optional (lookAhead (symbol "(" *> lexeme rawWord))
                 case bytesClause of
                   Just "bytes" -> restriction o "R-CATCH-BYTES" "`catch (bytes memory ...)` is not supported"
                   _ -> syntaxAt o "expected `catch Error(string memory ...)`, `catch Panic(uint256 ...)` or `catch { ... }`"
        ]

-- * Declarações

unitP :: P [TopDecl]
unitP = sc *> (concat <$> many topP) <* eof

topP :: P [TopDecl]
topP = do
  p <- getPos
  o <- getOffset
  choice
    [ [] <$ pragmaP
    , kw "import" *> outOfScope o "OUT-IMPORT" "not in MiniSol: imports (MiniSol works with a single file)"
    , kw "abstract" *> outOfScope o "OUT-INHERITANCE" "not in MiniSol: abstract contracts and inheritance"
    , kw "library" *> outOfScope o "OUT-LIBRARY" "not in MiniSol: libraries"
    , kw "using" *> outOfScope o "OUT-LIBRARY" "not in MiniSol: `using for`"
    , pure . TContract <$> contractP
    , kw "function" *> outOfScope o "OUT-FREE-FUNCTION" "not in MiniSol: file-level functions"
    , try (kw "type" *> ident *> kw "is") *> outOfScope o "OUT-UDVT" "not in MiniSol: user-defined value types"
    , do Member _ m <- memberP False
         case m of
           MStruct {} -> pure [TOther p "file-level structs"]
           MEnum {} -> pure [TOther p "file-level enums"]
           MEvent {} -> pure [TOther p "file-level events"]
           MError {} -> pure [TOther p "file-level errors"]
           MVar {} -> outOfScope o "OUT-FREE-FUNCTION" "not in MiniSol: file-level constants"
           _ -> syntaxAt o "expected a contract or an interface"
    ]

pragmaP :: P ()
pragmaP = do
  o <- getOffset
  kw "pragma"
  w <- lexeme rawWord
  case w of
    "solidity" -> do
      vo <- getOffset
      v <- takeWhileP (Just "version") (/= ';')
      semi
      case versionAdmits (T.unpack v) (0, 8, 39) of
        Just True -> pure ()
        Just False -> failAt vo KSyntax Nothing ("the pragma `" <> T.strip v <> "` excludes solc 0.8.39")
        Nothing -> syntaxAt vo ("invalid version pragma `" <> T.strip v <> "`")
    "abicoder" -> do
      v <- lexeme rawWord
      unless (v == "v2") $ restriction o "R-PRAGMA" "only `pragma solidity` and `pragma abicoder v2` are supported"
      semi
    _ -> restriction o "R-PRAGMA" "only `pragma solidity` and `pragma abicoder v2` are supported"

contractP :: P Contract
contractP = do
  p <- getPos
  iface <- (False <$ kw "contract") <|> (True <$ kw "interface")
  name <- ident
  o <- getOffset
  w <- optional (lookAhead rawWord)
  case w of
    Just "is" -> outOfScope o "OUT-INHERITANCE" "not in MiniSol: inheritance"
    Just "layout" -> outOfScope o "OUT-STORAGE-LAYOUT" "not in MiniSol: custom storage layout"
    _ -> pure ()
  ms <- braces (many (memberP iface))
  pure (Contract p iface name ms)

memberP :: Bool -> P Member
memberP iface = do
  p <- getPos
  o <- getOffset
  Member p <$> choice
    [ kw "struct" *> (MStruct <$> ident <*> braces (some ((,) <$> tyP <*> ident <* semi)))
    , kw "enum" *> (MEnum <$> ident <*> braces (sepBy1 ident comma))
    , kw "event" *> eventP
    , kw "error" *> (MError <$> ident <*> parens (sepBy (tyP <* optional ident) comma)) <* semi
    , kw "modifier" *> modifierP
    , kw "constructor" *> ctorP
    , kw "receive" *> special MReceive
    , kw "fallback" *> special MFallback
    , try (kw "function" <* lookAhead (symbol "(")) *> getOffset
        >>= \o' -> outOfScope o' "OUT-FUNCTION-TYPE" "not in MiniSol: function types"
    , kw "function" *> functionP iface
    , kw "using" *> outOfScope o "OUT-LIBRARY" "not in MiniSol: `using for`"
    , try (kw "type" *> ident *> kw "is") *> outOfScope o "OUT-UDVT" "not in MiniSol: user-defined value types"
    , varP
    ]
  where
    eventP = do
      n <- ident
      ps <- parens (sepBy ((,) <$> tyP <*> option False (True <$ kw "indexed") <* optional ident) comma)
      o <- getOffset
      a <- optional (lookAhead rawWord)
      when (a == Just "anonymous") $ restriction o "R-EVENT-ANON" "anonymous events are not supported"
      MEvent n ps <$ semi
    modifierP = do
      n <- ident
      ps <- option [] paramsP
      _ <- funAttrsP
      MModifier n ps <$> blockP
    ctorP = do
      ps <- paramsP
      as <- many ctorAttr
      body <- blockP
      pure (MCtor ps (Nothing `elem` as) [m | Just m <- as] body)
    ctorAttr = (Nothing <$ kw "payable") <|> (Just <$> modInvP)
    special mk = do
      ps <- paramsP
      as <- funAttrsP
      rs <- option [] (kw "returns" *> paramsP)
      mk ps as rs <$> ((Nothing <$ semi) <|> (Just <$> blockP))
    varP = do
      t <- tyP
      as <- many varAttr
      n <- ident
      i <- optional (op "=" *> exprP)
      MVar t as n i <$ semi

functionP :: Bool -> P MemberF
functionP _ = do
  n <- ident
  ps <- paramsP
  as <- funAttrsP
  rs <- option [] (kw "returns" *> paramsP)
  body <- (Nothing <$ semi) <|> (Just <$> blockP)
  pure (MFunction n ps as rs body)

varAttr :: P VarAttr
varAttr = do
  o <- getOffset
  choice
    [ VaVis Public <$ kw "public"
    , VaVis Internal <$ kw "internal"
    , VaVis Private <$ kw "private"
    , VaConstant <$ kw "constant"
    , VaImmutable <$ kw "immutable"
    , kw "transient" *> outOfScope o "OUT-TRANSIENT" "not in MiniSol: transient storage"
    , kw "override" *> outOfScope o "OUT-INHERITANCE" "not in MiniSol: inheritance (`override`)"
    ]

-- | Atributos de função em qualquer ordem, cada categoria no máximo uma vez.
funAttrsP :: P FunAttrs
funAttrsP = go (FunAttrs Nothing Nothing [])
  where
    go fa = do
      o <- getOffset
      choice
        [ do v <- visP
             when (isJust (faVis fa)) $ syntaxAt o "visibility specified twice"
             go fa {faVis = Just v}
        , do m <- mutP
             when (isJust (faMut fa)) $ syntaxAt o "state mutability specified twice"
             go fa {faMut = Just m}
        , (kw "virtual" <|> kw "override") *>
            outOfScope o "OUT-INHERITANCE" "not in MiniSol: inheritance (`virtual`, `override`)"
        , do m <- modInvP
             go fa {faMods = faMods fa <> [m]}
        , pure fa
        ]
    visP = choice [Public <$ kw "public", External <$ kw "external", Internal <$ kw "internal", Private <$ kw "private"]
    mutP = choice [Pure <$ kw "pure", View <$ kw "view", Payable <$ kw "payable"]

modInvP :: P ModInv
modInvP = (,) <$> ident <*> option [] (parens (sepBy exprP comma))

-- * Pragma de versão

type Version = (Integer, Integer, Integer)

-- | A expressão de versão admite a versão dada? 'Nothing' se for inválida.
-- Cobre a sintaxe do solc: comparadores (@^@, @~@, @>=@, @>@, @<=@, @<@, @=@),
-- versões parciais (@0.8@, @0.8.x@), intervalos com @-@ e alternativas com @||@.
versionAdmits :: String -> Version -> Maybe Bool
versionAdmits s v = do
  alts <- mapM vtokens (splitAlts s)
  or <$> mapM alt alts
  where
    alt ts = case ts of
      [] -> Nothing
      [VTok x, Hyphen, VTok y] -> (&&) <$> cmp ">=" x <*> upperIncl y
      _ -> and <$> comparators ts
    comparators [] = Just []
    comparators (OpTok o : VTok x : rest) = (:) <$> cmp o x <*> comparators rest
    comparators (VTok x : rest) = (:) <$> cmp "=" x <*> comparators rest
    comparators _ = Nothing
    upperIncl y = do
      p <- partial y
      pure (if length p == 3 then v <= pad p else v < next p)
    cmp :: String -> String -> Maybe Bool
    cmp o x = do
      p <- partial x
      let lo = pad p
      pure $ case o of
        "=" -> and (zipWith (==) p (triple v))
        "^" -> v >= lo && v < caret p
        "~" -> v >= lo && v < next (if length p >= 2 then take 2 p else p)
        ">=" -> v >= lo
        ">" -> if length p == 3 then v > lo else v >= next p
        "<=" -> if length p == 3 then v <= lo else v < next p
        "<" -> v < lo
        _ -> False
    triple (a, b, c) = [a, b, c]
    pad p = case p ++ repeat 0 of
      (a : b : c : _) -> (a, b, c)
      _ -> (0, 0, 0)
    next p = case p of
      [a] -> (a + 1, 0, 0)
      [a, b] -> (a, b + 1, 0)
      [a, b, c] -> (a, b, c + 1)
      _ -> (0, 0, 0)
    -- @^0.8.1@ é @>=0.8.1 <0.9.0@; @^1.2.3@ é @<2.0.0@; @^0.0.3@ é @<0.0.4@.
    caret p = case p of
      [0, 0, _] -> next p
      (0 : _ : _) -> next (take 2 p)
      _ -> next (take 1 p)
    partial x =
      let cs = splitDots x
          wild c = c `elem` ["x", "X", "*"]
          ns = takeWhile (not . wild) cs
      in if null ns || length cs > 3 || not (all (\c -> not (null c) && all isDigit c) ns)
              || not (all wild (dropWhile (not . wild) cs))
           then Nothing
           else Just (map read ns)
    splitDots x = case break (== '.') x of
      (a, []) -> [a]
      (a, _ : r) -> a : splitDots r
    splitAlts t = case breakOn t of
      (a, Nothing) -> [a]
      (a, Just r) -> a : splitAlts r
    breakOn t = case t of
      [] -> ([], Nothing)
      '|' : '|' : r -> ([], Just r)
      c : r -> let (a, rest) = breakOn r in (c : a, rest)

data VTok = OpTok String | VTok String | Hyphen

vtokens :: String -> Maybe [VTok]
vtokens t = case t of
  [] -> Just []
  c : r | c == ' ' || c == '\t' -> vtokens r
  '-' : r -> (Hyphen :) <$> vtokens r
  _ | Just (o, r) <- opPrefix t -> (OpTok o :) <$> vtokens r
  _ -> let (w, r) = span (\c -> isDigit c || c `elem` ("xX*." :: String)) t
       in if null w then Nothing else (VTok w :) <$> vtokens r
  where
    opPrefix x = case [(o, drop (length o) x) | o <- [">=", "<=", ">", "<", "=", "^", "~"], take (length o) x == o] of
      (m : _) -> Just m
      [] -> Nothing
