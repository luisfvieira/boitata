{-# LANGUAGE OverloadedStrings #-}

-- | Leitura e escrita de Solidity (MiniSol): o parser da F7 (ADR 0022) e o
-- pretty-printer da F6 (ADR 0021).
--
-- @'parseProgram'@ lê um arquivo como a forma concreta de @coq/Surface.v@;
-- @'loadProgram'@ também o elabora e confere com o código extraído, e
-- devolve o programa anotado que o interpretador executa. A propriedade da
-- F7 é @parseProgram (renderProgram p) == Right (canonical p)@ para todo
-- programa @p@ que o pretty-printer escreve (os testes de
-- @hs/solpbt-syntax/test@).
module SolPbt.Syntax
  ( -- * Leitura
    parseProgram
  , loadProgram
  , Diagnostic (..)
  , Kind (..)
  , Pos (..)
  , renderDiagnostic
    -- * Escrita
  , renderProgram
    -- * Forma canônica
  , canonical
  , subExprs
  ) where

import Data.List (nub)
import Data.Text (Text)
import qualified Data.Text as T

import SolPbt.Core.Interp
import SolPbt.Syntax.Cst (Diagnostic (..), Kind (..), Pos (..), renderDiagnostic)
import SolPbt.Syntax.Lower (lowerProgram)
import SolPbt.Syntax.Parser (parseCst)
import SolPbt.Syntax.Pretty (renderProgram)

-- | O arquivo como forma concreta, ou o primeiro erro.
parseProgram :: FilePath -> Text -> Either Diagnostic Sprogram
parseProgram file src = parseCst file src >>= lowerProgram src

-- | O arquivo lido, elaborado e conferido pelo type checker extraídos.
loadProgram :: FilePath -> Text -> Either Diagnostic (Sprogram, Program)
loadProgram file src = do
  p <- parseProgram file src
  case elaborate p of
    Just q -> Right (p, q)
    Nothing -> Left (typeError p)

-- | A elaboração extraída não diz o motivo; algumas formas comuns que ela
-- rejeita ganham uma dica.
typeError :: Sprogram -> Diagnostic
typeError p = Diagnostic Nothing KType code (T.intercalate " " ("the program is rejected by the type checker" : notes))
  where
    hints = nub (concatMap hint (concatMap progExprs p) <> concatMap stmtHint (concatMap progStmts p))
    code = case hints of
      (c, _) : _ -> Just c
      [] -> Nothing
    notes = map (\(c, m) -> "(" <> m <> ": " <> c <> ")") hints
    addrMember = "if the target is an address, `send`, `transfer`, `code` and `codehash` are not in MiniSol; use `a.call{value: v}(\"\")`"
    hint = \case
      SxField _ m | m `elem` ["code", "codehash"] -> [("OUT-ADDRESS-MEMBER", T.pack addrMember)]
      SxExt _ m _ _ | m `elem` ["send", "transfer"] -> [("OUT-ADDRESS-MEMBER", T.pack addrMember)]
                    | m `elem` ["push", "pop"] ->
                        [("R-PUSH", "`push` and `pop` are statements, and the value of `push()` is not used")]
      _ -> []
    stmtHint = \case
      SsExt _ m _ _ | m `elem` ["send", "transfer"] -> [("OUT-ADDRESS-MEMBER", T.pack addrMember)]
      _ -> []

-- * Travessias

progStmts :: Scontract -> [Sstmt]
progStmts (MkSContract _ _ _ _ funs ctor _ _ mods _ recv fb) =
  concatMap subStmts $
    concatMap funBody funs <> maybe [] (\(MkSCtor _ b _ _) -> b) ctor
      <> concatMap (\(MkSMod _ _ b) -> b) mods <> maybe [] funBody recv <> maybe [] funBody fb
  where funBody (MkSFun _ _ _ _ _ b _) = b

progExprs :: Scontract -> [Sexpr]
progExprs c@(MkSContract _ _ _ vars funs ctor _ _ _ _ recv fb) =
  concatMap subExprs $
    [e | MkSVar _ _ _ (Just e) _ <- vars]
      <> concatMap stmtExprs (progStmts c)
      <> concatMap snd (concatMap (\(MkSFun _ _ _ _ _ _ ms) -> ms) (funs <> maybe [] pure recv <> maybe [] pure fb))
      <> maybe [] (\(MkSCtor _ _ ms _) -> concatMap snd ms) ctor

-- | O comando e todos os comandos dentro dele.
subStmts :: Sstmt -> [Sstmt]
subStmts s = s : concatMap subStmts (children s)
  where
    children = \case
      SsBlock ss -> ss
      SsUnchecked ss -> ss
      SsIf _ a b -> [a, b]
      SsWhile _ b -> [b]
      SsMod _ _ ss -> ss
      SsPlace ss -> ss
      SsTry _ _ _ _ _ body cerr cpanic call -> body <> concat cerr <> maybe [] snd cpanic <> concat call
      _ -> []

-- | As expressões que aparecem diretamente num comando.
stmtExprs :: Sstmt -> [Sexpr]
stmtExprs = \case
  SsDecl _ _ i -> maybe [] pure i
  SsAssign a b -> [a, b]
  SsOpAssign _ a b -> [a, b]
  SsCall _ as -> as
  SsIf c _ _ -> [c]
  SsWhile c _ -> [c]
  SsReturn e -> maybe [] pure e
  SsRequire e _ -> [e]
  SsAssert e -> [e]
  SsDelete e -> [e]
  SsPush a e -> a : maybe [] pure e
  SsPop a -> [a]
  SsEmit _ as -> as
  SsRevertErr _ as -> as
  SsRequireErr e _ as -> e : as
  SsMod _ as _ -> as
  SsExt a _ v as -> a : maybe [] pure v <> as
  SsLow _ a v -> a : maybe [] pure v
  SsTry a _ v as _ _ _ _ _ -> a : maybe [] pure v <> as
  _ -> []

-- | A expressão e todas as subexpressões.
subExprs :: Sexpr -> [Sexpr]
subExprs e = e : concatMap subExprs (children e)
  where
    children = \case
      SxUn _ a -> [a]
      SxBin _ a b -> [a, b]
      SxAnd a b -> [a, b]
      SxOr a b -> [a, b]
      SxCond a b c -> [a, b, c]
      SxIndex a b -> [a, b]
      SxConv _ a -> [a]
      SxField a _ -> [a]
      SxLength a -> [a]
      SxCall _ as -> as
      SxNew _ a -> [a]
      SxConst _ _ a -> [a]
      SxPayable a -> [a]
      SxBalance a -> [a]
      SxExt a _ v as -> a : maybe [] pure v <> as
      _ -> []

-- * Forma canônica

-- | A árvore que o parser lê do texto impresso de @p@. O pretty-printer
-- escreve do mesmo jeito algumas árvores diferentes, e o parser escolhe uma:
-- @-5@ é @-(5)@ ('SxUn' de um literal não negativo); @payable(e)@ é
-- 'SxPayable'; @address(this)@ é @'SxEnv' 'EvThis'@; @e.length@ e
-- @e.balance@ são 'SxLength' e 'SxBalance' (um campo com esses nomes é lido
-- pela elaboração); @e.push(...)@ e @e.pop()@ como comandos são 'SsPush' e
-- 'SsPop'; @receive@ e @fallback@ não têm nome nem retornos.
canonical :: Sprogram -> Sprogram
canonical = map contract
  where
    contract (MkSContract n sts ens vars funs ctor evs ers mods iface recv fb) =
      MkSContract n sts ens (map var vars) (map fun funs) (fmap ctorC ctor) evs ers (map modC mods) iface
        (fmap (special . fun) recv) (fmap (special . fun) fb)
    special (MkSFun _ ps _ v m b ms) = MkSFun "" ps [] v m b ms
    var (MkSVar n t v i k) = MkSVar n t v (fmap ex i) k
    fun (MkSFun n ps rs v m b ms) = MkSFun n ps rs v m (map st b) (map inv ms)
    ctorC (MkSCtor ps b ms pay) = MkSCtor ps (map st b) (map inv ms) pay
    modC (MkSMod n ps b) = MkSMod n ps (map st b)
    inv (m, as) = (m, map ex as)
    st = \case
      SsDecl t x i -> SsDecl t x (fmap ex i)
      SsAssign a b -> SsAssign (ex a) (ex b)
      SsOpAssign o a b -> SsOpAssign o (ex a) (ex b)
      SsCall f as -> SsCall f (map ex as)
      SsBlock ss -> SsBlock (map st ss)
      SsUnchecked ss -> SsUnchecked (map st ss)
      SsIf c a b -> SsIf (ex c) (st a) (st b)
      SsWhile c b -> SsWhile (ex c) (st b)
      SsReturn e -> SsReturn (fmap ex e)
      SsRequire e m -> SsRequire (ex e) m
      SsAssert e -> SsAssert (ex e)
      SsDelete e -> SsDelete (ex e)
      SsPush a e -> SsPush (ex a) (fmap ex e)
      SsPop a -> SsPop (ex a)
      SsEmit ev as -> SsEmit ev (map ex as)
      SsRevertErr er as -> SsRevertErr er (map ex as)
      SsRequireErr e er as -> SsRequireErr (ex e) er (map ex as)
      SsMod ps as ss -> SsMod ps (map ex as) (map st ss)
      SsPlace ss -> SsPlace (map st ss)
      SsExt a "push" Nothing [] -> SsPush (ex a) Nothing
      SsExt a "push" Nothing [x] -> SsPush (ex a) (Just (ex x))
      SsExt a "pop" Nothing [] -> SsPop (ex a)
      SsExt a f v as -> SsExt (ex a) f (fmap ex v) (map ex as)
      SsLow k a v -> SsLow k (ex a) (fmap ex v)
      SsTry a f v as rs body cerr cpanic call ->
        SsTry (ex a) f (fmap ex v) (map ex as) rs (map st body) (map st <$> cerr)
          (fmap (map st) <$> cpanic) (map st <$> call)
      s -> s
    ex = \case
      SxNum z | z < 0 -> SxUn UNeg (SxNum (negate z))
      SxUn o a -> SxUn o (ex a)
      SxBin o a b -> SxBin o (ex a) (ex b)
      SxAnd a b -> SxAnd (ex a) (ex b)
      SxOr a b -> SxOr (ex a) (ex b)
      SxCond a b c -> SxCond (ex a) (ex b) (ex c)
      SxIndex a b -> SxIndex (ex a) (ex b)
      SxConv SyAddrPay a -> SxPayable (ex a)
      SxConv SyAddress SxThis -> SxEnv EvThis
      SxConv t a -> SxConv t (ex a)
      SxField a "length" -> SxLength (ex a)
      SxField a "balance" -> SxBalance (ex a)
      SxField a f -> SxField (ex a) f
      SxLength a -> SxLength (ex a)
      SxCall f as -> SxCall f (map ex as)
      SxNew t a -> SxNew t (ex a)
      SxConst x t a -> SxConst x t (ex a)
      SxPayable a -> SxPayable (ex a)
      SxBalance a -> SxBalance (ex a)
      SxExt a f v as -> SxExt (ex a) f (fmap ex v) (map ex as)
      e -> e
