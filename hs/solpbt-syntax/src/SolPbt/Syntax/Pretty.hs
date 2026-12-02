{-# LANGUAGE OverloadedStrings #-}

-- | Pretty-printer da forma concreta do MiniSol (F6, ADR 0021).
--
-- Imprime a árvore de @coq/Surface.v@ (a que a EDSL produz e o parser da F7
-- vai produzir) como Solidity 0.8.x. O texto impresso compila no solc
-- (legado e via-IR) sempre que o programa passa na elaboração extraída, e
-- representa a mesma árvore: os parênteses seguem a precedência do
-- Solidity, e um @if@ sem @else@ no fim do ramo @then@ de outro @if@ ganha
-- um @else {}@ explícito (o @else@ pendente). Os construtores que só a
-- elaboração produz ('SxConst', 'SsMod', 'SsPlace') são impressos como a
-- constante, um bloco com os parâmetros declarados e um bloco.
module SolPbt.Syntax.Pretty
  ( renderProgram
  , prettyProgram
  , prettyContract
  , prettyType
  , prettyExpr
  , prettyStmt
  , solidityHeader
  , renderDoc
  ) where

import Data.Char (ord)
import Data.List (intersperse, partition)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as T
import Numeric (showHex)
import Prettyprinter
import Prettyprinter.Render.Text (renderStrict)
import SolPbt.Core.Interp

type Ident = String

-- | O programa impresso, com o cabeçalho ('solidityHeader').
renderProgram :: Sprogram -> Text
renderProgram = renderDoc . prettyProgram

renderDoc :: Doc ann -> Text
renderDoc = renderStrict . layoutPretty (LayoutOptions Unbounded)

-- | Licença e versão: @require(c, E())@ exige o solc 0.8.27 no gerador legado.
solidityHeader :: Doc ann
solidityHeader = vsep ["// SPDX-License-Identifier: UNLICENSED", "pragma solidity ^0.8.27;"]

-- | As declarações de nível de arquivo (F13c) vêm antes dos contratos.
prettyProgram :: Sprogram -> Doc ann
prettyProgram (MkSProgram sts ens evs ers cs) =
  vcat (intersperse emptyLine (solidityHeader : fileDecls <> map (prettyContractIn known) cs)) <> hardline
  where
    fileDecls = map vsep (filter (not . null) [map struct sts, map enum ens, map event evs, map err ers])
    -- As structs visíveis de fora do contrato: as de nível de arquivo e as
    -- qualificadas @D.S@.
    known = Set.fromList ([n | MkSStruct n _ <- sts]
                          <> [d <> "." <> n | MkSContract d dsts _ _ _ _ _ _ _ _ _ _ <- cs, MkSStruct n _ <- dsts])

emptyLine :: Doc ann
emptyLine = mempty

-- * Contexto

-- | Os nomes das structs do contrato: um tipo referência sem @memory@ numa
-- local, num parâmetro ou num retorno é um ponteiro de storage.
newtype Ctx = Ctx (Set.Set Ident)

isRef :: Ctx -> Sty -> Bool
isRef (Ctx ss) = \case
  SyMapping _ _ -> True
  SyArray _ _ -> True
  SyArrayC _ _ -> True
  SyDArray _ -> True
  SyString -> True
  SyNamed x -> x `Set.member` ss
  _ -> False

-- * Tipos

prettyType :: Sty -> Doc ann
prettyType = \case
  SyBool -> "bool"
  SyUint n -> "uint" <> pretty n
  SyInt n -> "int" <> pretty n
  SyBytes m -> "bytes" <> pretty m
  SyAddress -> "address"
  SyAddrPay -> "address payable"
  SyMapping k v -> "mapping(" <> prettyType k <+> "=>" <+> prettyType v <> ")"
  SyNamed x -> str x
  SyArray t n -> prettyType t <> brackets (pretty n)
  SyArrayC t l -> prettyType t <> brackets (expr 0 (lenExpr l))
  SyDArray t -> prettyType t <> "[]"
  SyMem t -> prettyType t <+> "memory"
  SyString -> "string"

-- | O tamanho de um array como expressão (F13d).
lenExpr :: Slen -> Sexpr
lenExpr = \case
  LNum z -> SxNum z
  LHex z d -> SxHex z d
  LName x -> SxName x
  LUn o l -> SxUn o (lenExpr l)
  LBin o a b -> SxBin o (lenExpr a) (lenExpr b)

-- | Tipo com a localização de uma local, de um parâmetro ou de um retorno.
located :: Ctx -> Sty -> Doc ann
located c t = case t of
  SyMem _ -> prettyType t
  _ | isRef c t -> prettyType t <+> "storage"
    | otherwise -> prettyType t

-- | @T loc x@, ou só @T loc@ com o nome vazio.
param :: Ctx -> (Ident, Sty) -> Doc ann
param c (x, t) = located c t <> named x

named :: Ident -> Doc ann
named x = if null x then mempty else space <> str x

params :: Ctx -> [(Ident, Sty)] -> Doc ann
params c = tupled' . map (param c)

-- * Expressões

-- | Níveis de precedência do Solidity (maior liga mais forte).
pCond, pOr, pAnd, pEq, pCmp, pBitOr, pBitXor, pBitAnd, pShift, pAdd, pMul, pExp, pPrefix,
  pPostfix, pAtom :: Int
pCond = 1
pOr = 2
pAnd = 3
pEq = 4
pCmp = 5
pBitOr = 6
pBitXor = 7
pBitAnd = 8
pShift = 9
pAdd = 10
pMul = 11
pExp = 12
pPrefix = 13
pPostfix = 14
pAtom = 15

binLevel :: Binop -> Int
binLevel = \case
  BAdd -> pAdd
  BSub -> pAdd
  BMul -> pMul
  BDiv -> pMul
  BMod -> pMul
  BExp -> pExp
  BShl -> pShift
  BShr -> pShift
  BBitAnd -> pBitAnd
  BBitOr -> pBitOr
  BBitXor -> pBitXor
  BEq -> pEq
  BNe -> pEq
  BLt -> pCmp
  BLe -> pCmp
  BGt -> pCmp
  BGe -> pCmp

binSym :: Binop -> Doc ann
binSym = \case
  BAdd -> "+"
  BSub -> "-"
  BMul -> "*"
  BDiv -> "/"
  BMod -> "%"
  BExp -> "**"
  BShl -> "<<"
  BShr -> ">>"
  BBitAnd -> "&"
  BBitOr -> "|"
  BBitXor -> "^"
  BEq -> "=="
  BNe -> "!="
  BLt -> "<"
  BLe -> "<="
  BGt -> ">"
  BGe -> ">="

unSym :: Unop -> Doc ann
unSym = \case
  UNot -> "!"
  UNeg -> "-"
  UBitNot -> "~"

level :: Sexpr -> Int
level = \case
  SxNum z | z < 0 -> pPrefix
  SxUn _ _ -> pPrefix
  SxBin op _ _ -> binLevel op
  SxAnd _ _ -> pAnd
  SxOr _ _ -> pOr
  SxCond {} -> pCond
  SxIndex _ _ -> pPostfix
  SxField _ _ -> pPostfix
  SxLength _ -> pPostfix
  SxBalance _ -> pPostfix
  SxExt {} -> pPostfix
  SxEnumVal _ _ -> pPostfix
  -- @new T[](n)[i]@ seria lido como @new (T[](n)[i])@: com parênteses.
  SxNew _ _ -> pPrefix
  _ -> pAtom

prettyExpr :: Sexpr -> Doc ann
prettyExpr = expr 0

-- | A expressão num contexto que exige o nível @p@.
expr :: Int -> Sexpr -> Doc ann
expr p e = (if level e < p then parens else id) (exprBody e)

exprBody :: Sexpr -> Doc ann
exprBody = \case
  SxBool b -> if b then "true" else "false"
  SxNum z
    | z < 0 -> "-" <> pretty (negate z)
    | otherwise -> pretty z
  SxHex z d -> "0x" <> str (pad (fromInteger d) (showHex z ""))
  SxName x -> str x
  SxEnv a -> env a
  SxUn op e -> unSym op <> operand
    where
      -- @- -x@ seria o decremento @--x@.
      operand = case (op, e) of
        (UNeg, SxUn UNeg _) -> parens (expr 0 e)
        (UNeg, SxNum z) | z < 0 -> parens (expr 0 e)
        _ -> expr pPrefix e
  SxBin BExp e1 e2 ->
    -- @**@ associa à direita; a base não pode ter um operador prefixo
    -- (@-x ** 2@ é @(-x) ** 2@ no Solidity, mas é ambíguo para quem lê).
    expr pPostfix e1 <+> "**" <+> expr pExp e2
  SxBin op e1 e2 -> let l = binLevel op in expr l e1 <+> binSym op <+> expr (l + 1) e2
  SxAnd e1 e2 -> expr pAnd e1 <+> "&&" <+> expr (pAnd + 1) e2
  SxOr e1 e2 -> expr pOr e1 <+> "||" <+> expr (pOr + 1) e2
  SxCond e0 e1 e2 -> expr (pCond + 1) e0 <+> "?" <+> expr pCond e1 <+> ":" <+> expr pCond e2
  SxIndex e1 e2 -> expr pPostfix e1 <> brackets (expr 0 e2)
  SxConv t e -> convType t <> parens (expr 0 e)
  SxMin t -> "type" <> parens (prettyType t) <> ".min"
  SxMax t -> "type" <> parens (prettyType t) <> ".max"
  SxField e fl -> expr pPostfix e <> "." <> str fl
  SxEnumVal en v -> str en <> "." <> str v
  SxLength e -> expr pPostfix e <> ".length"
  SxCall f args -> str f <> args' args
  SxNew t e -> "new" <+> prettyType t <> "[]" <> parens (expr 0 e)
  SxConst x _ _ -> str x
  SxPayable e -> "payable" <> parens (expr 0 e)
  SxBalance e -> expr pPostfix e <> ".balance"
  SxThis -> "this"
  SxExt e0 f ev args -> extCall e0 f ev args
  SxKeccak p args ->
    "keccak256" <> parens ("abi." <> (if p then "encodePacked" else "encode") <> args' args)
  SxStr s -> strLit s
  where
    pad n s = replicate (n - length s) '0' <> s

convType :: Sty -> Doc ann
convType = \case
  SyAddrPay -> "payable"
  t -> prettyType t

env :: Env_var -> Doc ann
env = \case
  EvSender -> "msg.sender"
  EvTimestamp -> "block.timestamp"
  EvNumber -> "block.number"
  EvPrevrandao -> "block.prevrandao"
  EvValue -> "msg.value"
  EvThis -> "address(this)"

args' :: [Sexpr] -> Doc ann
args' = tupled' . map (expr 0)

-- | @(a, b)@ sem quebras de linha.
tupled' :: [Doc ann] -> Doc ann
tupled' = parens . hsep . punctuate comma

callValue :: Maybe Sexpr -> Doc ann
callValue = maybe mempty (\v -> "{value:" <+> expr 0 v <> "}")

extCall :: Sexpr -> Ident -> Maybe Sexpr -> [Sexpr] -> Doc ann
extCall e0 f ev args = expr pPostfix e0 <> "." <> str f <> callValue ev <> args' args

-- | String literal: @\"@, @\\@ e os bytes fora do ASCII imprimível escapados.
strLit :: String -> Doc ann
strLit s = dquotes (str (concatMap esc s))
  where
    esc '"' = "\\\""
    esc '\\' = "\\\\"
    esc c
      | ord c >= 0x20 && ord c < 0x7f = [c]
      | otherwise = "\\x" <> pad2 (showHex (ord c `mod` 256) "")
    pad2 h = replicate (2 - length h) '0' <> h

-- * Comandos

prettyStmt :: Sstmt -> Doc ann
prettyStmt = stmt (Ctx Set.empty) False

block :: Ctx -> [Sstmt] -> Doc ann
block _ [] = "{}"
block c ss = "{" <> nest 4 (hardline <> vsep (map (stmt c False) ss)) <> hardline <> "}"

-- | Corpo de @if@ ou @while@: um bloco na mesma linha, outro comando na seguinte.
body :: Ctx -> Bool -> Sstmt -> Doc ann
body c cl = \case
  SsBlock ss -> space <> block c ss
  s -> nest 4 (hardline <> stmt c cl s)

isBlock :: Sstmt -> Bool
isBlock = \case SsBlock _ -> True; _ -> False

isEmptyBlock :: Sstmt -> Bool
isEmptyBlock = \case SsBlock [] -> True; _ -> False

-- | @stmt c cl s@: com @cl@, um @if@ sem @else@ no fim de @s@ imprime
-- @else {}@ (um @else@ vem depois de @s@ e seria lido como desse @if@).
stmt :: Ctx -> Bool -> Sstmt -> Doc ann
stmt c cl = \case
  SsDecl t x i -> located c t <+> str x <> maybe mempty (\e -> " =" <+> expr 0 e) i <> semi
  SsAssign lv e -> expr 0 lv <+> "=" <+> expr 0 e <> semi
  SsOpAssign op lv e -> expr 0 lv <+> binSym op <> "=" <+> expr 0 e <> semi
  SsCall f args -> str f <> args' args <> semi
  SsBlock ss -> block c ss
  SsUnchecked ss -> "unchecked" <+> block c ss
  SsIf e s1 s2 ->
    let hasElse = cl || not (isEmptyBlock s2)
        sep' = if isBlock s1 then space else hardline
        elsePart
          | not hasElse = mempty
          | otherwise = sep' <> "else" <> case s2 of
              SsIf {} -> space <> stmt c cl s2
              _ -> body c cl s2
    in "if" <+> parens (expr 0 e) <> body c hasElse s1 <> elsePart
  SsWhile e s -> "while" <+> parens (expr 0 e) <> body c cl s
  SsBreak -> "break;"
  SsContinue -> "continue;"
  SsReturn Nothing -> "return;"
  SsReturn (Just e) -> "return" <+> expr 0 e <> semi
  SsReturnTup es -> "return" <+> tupled' (map (expr 0) es) <> semi
  SsDeclTup ds src -> components [maybe mempty (\(x, t) -> located c t <+> str x) d | d <- ds] <+> "=" <+> tupSrc src <> semi
  SsAssignTup xs src -> components (map (maybe mempty str) xs) <+> "=" <+> tupSrc src <> semi
  SsRequire e m -> "require" <> tupled' (expr 0 e : msg m) <> semi
  SsRevert m -> "revert" <> tupled' (msg m) <> semi
  SsAssert e -> "assert" <> parens (expr 0 e) <> semi
  SsDelete lv -> "delete" <+> expr 0 lv <> semi
  SsPush lv e -> expr pPostfix lv <> ".push" <> tupled' (maybe [] (pure . expr 0) e) <> semi
  SsPop lv -> expr pPostfix lv <> ".pop();"
  SsEmit ev args -> "emit" <+> str ev <> args' args <> semi
  SsRevertErr er args -> "revert" <+> str er <> args' args <> semi
  SsRequireErr e er args -> "require" <> tupled' [expr 0 e, str er <> args' args] <> semi
  SsPlaceholder -> "_;"
  SsMod ps args ss ->
    block c (zipWith (\(x, t) a -> SsDecl t x (Just a)) ps args <> ss)
  SsPlace ss -> block c ss
  SsExt e0 f ev args -> extCall e0 f ev args <> semi
  SsLow k ea ev ->
    let call = expr pPostfix ea <> ".call" <> callValue ev <> "(\"\")"
    in case k of
         LtNone -> call <> semi
         LtDecl x -> "(bool" <+> str x <> ", ) =" <+> call <> semi
         LtSet x -> parens (str x <> ", ") <+> "=" <+> call <> semi
  SsTry e0 f ev args rets ss cerr cpanic call ->
    "try" <+> extCall e0 f ev args
      <> (if null rets then mempty else " returns" <+> tupled' (map tryRet rets))
      <+> block c ss
      <> maybe mempty (\(x, b) -> " catch Error(string memory" <> maybe mempty named x <> ")" <+> block c b) cerr
      <> maybe mempty (\(x, b) -> " catch Panic(uint256" <> maybe mempty named x <> ")" <+> block c b) cpanic
      <> maybe mempty (\b -> " catch" <+> block c b) call
  where
    msg = maybe [] (pure . expr 0)
    tryRet (x, t) = located c t <> maybe mempty named x
    -- Os componentes de uma desestruturação; um componente omitido fica vazio:
    -- @(a, , c)@.
    components ds = parens (mconcat (punctuate ", " ds))
    tupSrc = \case
      TuCall e -> expr 0 e
      TuList es -> tupled' (map (expr 0) es)

-- * Declarações

-- | Um contrato isolado (sem declarações de nível de arquivo).
prettyContract :: Scontract -> Doc ann
prettyContract = prettyContractIn Set.empty

-- | Um contrato, dadas as structs de fora dele que ele pode nomear.
prettyContractIn :: Set.Set Ident -> Scontract -> Doc ann
prettyContractIn known (MkSContract name structs enums vars funs ctor events errors mods iface recv fb) =
  kw <+> str name <+> "{" <> nest 4 members <> hardline <> "}"
  where
    c = Ctx (Set.union known (Set.fromList [n | MkSStruct n _ <- structs]))
    kw = if iface then "interface" else "contract"
    -- As constantes vêm primeiro: o solc exige que uma constante usada no
    -- tamanho de um array seja declarada antes (F13d).
    (consts, others) = partition (\(MkSVar _ _ _ _ k) -> k == VkConst) vars
    groups = filter (not . null)
      [ map var consts
      , map struct structs
      , map enum enums
      , map event events
      , map err errors
      , map var others
      ]
    -- Modificadores, construtor e funções separados por uma linha em branco.
    units = map (modifier c) mods
      <> maybe [] (pure . constructor c) ctor
      <> maybe [] (pure . special c "receive") recv
      <> maybe [] (pure . special c "fallback") fb
      <> map (function c iface) funs
    sections = map vsep groups <> units
    members
      | null sections = mempty
      | otherwise = hardline <> vcat (intersperse emptyLine sections)

struct :: Sstruct_decl -> Doc ann
struct (MkSStruct n fs) =
  "struct" <+> str n <+> "{" <> nest 4 (hardline <> vsep [prettyType t <+> str x <> semi | (x, t) <- fs])
    <> hardline <> "}"

enum :: Senum_decl -> Doc ann
enum (MkSEnum n ms) = "enum" <+> str n <+> braces (space <> hsep (punctuate comma (map str ms)) <> space)

event :: Sevent_decl -> Doc ann
event (MkSEvent n ps) =
  "event" <+> str n <> tupled' [prettyType t <> (if ix then " indexed" else mempty) | (t, ix) <- ps] <> semi

err :: Serror_decl -> Doc ann
err (MkSError n ps) = "error" <+> str n <> tupled' (map prettyType ps) <> semi

var :: Svar_decl -> Doc ann
var (MkSVar n t vis i k) =
  hsep (prettyType t : vis' <> kind <> [str n]) <> maybe mempty (\e -> " =" <+> expr 0 e) i <> semi
  where
    vis' = case vis of
      Public -> ["public"]
      Private -> ["private"]
      External -> ["external"]
      Internal -> []
    kind = case k of
      VkVar -> []
      VkConst -> ["constant"]
      VkImmut -> ["immutable"]

visibility :: Visibility -> Doc ann
visibility = \case
  Public -> "public"
  External -> "external"
  Internal -> "internal"
  Private -> "private"

mutability :: Mutability -> [Doc ann]
mutability = \case
  Pure -> ["pure"]
  View -> ["view"]
  Payable -> ["payable"]
  Nonpayable -> []

modInv :: (Ident, [Sexpr]) -> Doc ann
modInv (m, []) = str m
modInv (m, as) = str m <> args' as

modifier :: Ctx -> Smod_decl -> Doc ann
modifier c (MkSMod n ps ss) =
  "modifier" <+> str n <> (if null ps then mempty else params c ps) <+> block c ss

constructor :: Ctx -> Sctor_decl -> Doc ann
constructor c (MkSCtor ps ss ms pay) =
  hsep (("constructor" <> params c ps) : ["payable" | pay] <> map modInv ms) <+> block c ss

-- | @receive@ e @fallback@.
special :: Ctx -> Doc ann -> Sfun_decl -> Doc ann
special c kw (MkSFun _ ps _ vis mu ss ms) =
  hsep ((kw <> params c ps) : visibility vis : mutability mu <> map modInv ms) <+> block c ss

function :: Ctx -> Bool -> Sfun_decl -> Doc ann
function c iface (MkSFun n ps rs vis mu ss ms) =
  if iface then sig <> semi else sig <+> block c ss
  where
    sig = hsep $ ("function" <+> str n <> params c ps) : visibility vis : mutability mu
      <> map modInv ms <> (if null rs then [] else ["returns" <+> params c rs])

str :: String -> Doc ann
str = pretty . T.pack
