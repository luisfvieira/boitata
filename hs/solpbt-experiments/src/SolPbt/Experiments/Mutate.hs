-- | Mutantes de um contrato MiniSol (F11c, ADR 0029).
--
-- Os operadores trabalham na forma concreta (@coq/Surface.v@), um de cada
-- vez, só no contrato escolhido:
--
-- * __AOR__: troca um operador aritmético (@+ - * / %@) por outro, também
--   em @op=@;
-- * __ROR__: troca um operador relacional (@< <= > >= == !=@) por outro;
-- * __LOR__: troca @&&@ por @||@ e vice-versa;
-- * __UOD__: remove uma negação (@!e@ vira @e@);
-- * __NEG__: nega a condição de um @if@ ou de um @require@;
-- * __SDL__: apaga um comando (atribuição, @op=@, chamada, @require@,
--   @revert@, @delete@, @push@, @pop@, chamada externa ou de baixo nível);
--   @emit@ fica de fora, porque nenhuma propriedade observa eventos;
-- * __LIT__: troca um literal inteiro por 0 e pelo sucessor, e um booleano
--   pela negação.
--
-- Um mutante é o programa inteiro com o contrato trocado. Os que a
-- elaboração extraída rejeita (um comando apagado que deixa uma local sem
-- uso não importa, mas um @x / 0@ constante sim) e os que se imprimem igual a
-- outro são descartados ('validMutants').
module SolPbt.Experiments.Mutate
  ( Mutant (..)
  , contractMutants
  , validMutants
  , mutantDiff
  ) where

import Data.List (nub)
import qualified Data.Set as Set
import qualified Data.Text as T
import SolPbt.Core.Interp
  ( Binop (..), Scontract (..), Sctor_decl (..), Sexpr (..), Sfun_decl (..), Smod_decl (..)
  , Sprogram (..), Sstmt (..), Svar_decl (..), Unop (..) )
import SolPbt.Core.World (newWorldFromSource)
import SolPbt.Syntax (renderProgram)

-- | Um mutante: o operador, onde (contrato.função) e o contrato mutado.
data Mutant = Mutant
  { mOperator :: String
  , mLocation :: String
  , mContract :: Scontract
  }

-- * Expressões

arith, rel :: [Binop]
arith = [BAdd, BSub, BMul, BDiv, BMod]
rel = [BLt, BLe, BGt, BGe, BEq, BNe]

-- | As mutações de uma expressão: na raiz e em cada subexpressão.
mutE :: Sexpr -> [(String, Sexpr)]
mutE e = here e <> inside e
  where
    here x = case x of
      SxBin op a b
        | op `elem` arith -> [("AOR", SxBin op' a b) | op' <- arith, op' /= op]
        | op `elem` rel -> [("ROR", SxBin op' a b) | op' <- rel, op' /= op]
      SxAnd a b -> [("LOR", SxOr a b)]
      SxOr a b -> [("LOR", SxAnd a b)]
      SxUn UNot a -> [("UOD", a)]
      SxNum z -> [("LIT", SxNum z') | z' <- nub [0, z + 1], z' /= z]
      SxBool b -> [("LIT", SxBool (not b))]
      _ -> []
    inside x = case x of
      SxUn op a -> [(t, SxUn op a') | (t, a') <- mutE a]
      SxBin op a b -> [(t, SxBin op a' b) | (t, a') <- mutE a] <> [(t, SxBin op a b') | (t, b') <- mutE b]
      SxAnd a b -> two SxAnd a b
      SxOr a b -> two SxOr a b
      SxCond c a b ->
        [(t, SxCond c' a b) | (t, c') <- mutE c] <> [(t, SxCond c a' b) | (t, a') <- mutE a]
          <> [(t, SxCond c a b') | (t, b') <- mutE b]
      SxIndex a b -> two SxIndex a b
      SxConv ty a -> [(t, SxConv ty a') | (t, a') <- mutE a]
      SxField a f -> [(t, SxField a' f) | (t, a') <- mutE a]
      SxLength a -> [(t, SxLength a') | (t, a') <- mutE a]
      SxCall f as -> [(t, SxCall f as') | (t, as') <- mutList as]
      SxNew ty a -> [(t, SxNew ty a') | (t, a') <- mutE a]
      SxPayable a -> [(t, SxPayable a') | (t, a') <- mutE a]
      SxBalance a -> [(t, SxBalance a') | (t, a') <- mutE a]
      SxExt a f v as ->
        [(t, SxExt a' f v as) | (t, a') <- mutE a] <> [(t, SxExt a f v' as) | (t, v') <- mutMaybe v]
          <> [(t, SxExt a f v as') | (t, as') <- mutList as]
      SxKeccak p as -> [(t, SxKeccak p as') | (t, as') <- mutList as]
      _ -> []
    two k a b = [(t, k a' b) | (t, a') <- mutE a] <> [(t, k a b') | (t, b') <- mutE b]

mutList :: [Sexpr] -> [(String, [Sexpr])]
mutList xs = [(t, pre <> (x' : post)) | (pre, x, post) <- splits xs, (t, x') <- mutE x]

mutMaybe :: Maybe Sexpr -> [(String, Maybe Sexpr)]
mutMaybe = maybe [] (\x -> [(t, Just x') | (t, x') <- mutE x])

splits :: [a] -> [([a], a, [a])]
splits xs = [(take i xs, x, drop (i + 1) xs) | (i, x) <- zip [0 ..] xs]

neg :: Sexpr -> Sexpr
neg (SxUn UNot c) = c
neg c = SxUn UNot c

-- * Comandos

-- | As mutações de uma lista de comandos: cada comando vira uma lista (vazia,
-- quando apagado).
mutBody :: [Sstmt] -> [(String, [Sstmt])]
mutBody ss = [(t, pre <> s' <> post) | (pre, s, post) <- splits ss, (t, s') <- mutS s]

mutS :: Sstmt -> [(String, [Sstmt])]
mutS s = [("SDL", []) | deletable] <> map (fmap pure) (here <> inside)
  where
    deletable = case s of
      SsAssign {} -> True
      SsOpAssign {} -> True
      SsCall {} -> True
      SsRequire {} -> True
      SsRequireErr {} -> True
      SsRevert {} -> True
      SsRevertErr {} -> True
      SsDelete {} -> True
      SsPush {} -> True
      SsPop {} -> True
      SsExt {} -> True
      SsLow {} -> True
      _ -> False
    here = case s of
      SsIf c a b -> [("NEG", SsIf (neg c) a b)]
      SsRequire c m -> [("NEG", SsRequire (neg c) m)]
      SsRequireErr c er as -> [("NEG", SsRequireErr (neg c) er as)]
      SsOpAssign op lv e | op `elem` arith -> [("AOR", SsOpAssign op' lv e) | op' <- arith, op' /= op]
      _ -> []
    one k e = [(t, k e') | (t, e') <- mutE e]
    inside = case s of
      SsDecl ty x (Just e) -> one (SsDecl ty x . Just) e
      SsAssign lv e -> one (SsAssign lv) e <> [(t, SsAssign lv' e) | (t, lv') <- mutIndex lv]
      SsOpAssign op lv e -> one (SsOpAssign op lv) e <> [(t, SsOpAssign op lv' e) | (t, lv') <- mutIndex lv]
      SsCall f as -> [(t, SsCall f as') | (t, as') <- mutList as]
      SsBlock b -> [(t, SsBlock b') | (t, b') <- mutBody b]
      SsUnchecked b -> [(t, SsUnchecked b') | (t, b') <- mutBody b]
      SsIf c a b ->
        one (\c' -> SsIf c' a b) c <> [(t, SsIf c (block a') b) | (t, a') <- mutS a]
          <> [(t, SsIf c a (block b')) | (t, b') <- mutS b]
      SsWhile c b -> one (`SsWhile` b) c <> [(t, SsWhile c (block b')) | (t, b') <- mutS b]
      SsReturn (Just e) -> one (SsReturn . Just) e
      SsRequire c m -> one (`SsRequire` m) c
      SsRequireErr c er as -> one (\c' -> SsRequireErr c' er as) c <> [(t, SsRequireErr c er as') | (t, as') <- mutList as]
      SsRevertErr er as -> [(t, SsRevertErr er as') | (t, as') <- mutList as]
      SsAssert c -> one SsAssert c
      SsPush lv (Just e) -> one (SsPush lv . Just) e
      SsEmit _ _ -> []
      SsExt a f v as ->
        [(t, SsExt a f v' as) | (t, v') <- mutMaybe v] <> [(t, SsExt a f v as') | (t, as') <- mutList as]
      SsLow k a v -> [(t, SsLow k a v') | (t, v') <- mutMaybe v]
      SsTry a f v as rs body ce cp ca ->
        [(t, SsTry a f v' as rs body ce cp ca) | (t, v') <- mutMaybe v]
          <> [(t, SsTry a f v as' rs body ce cp ca) | (t, as') <- mutList as]
          <> [(t, SsTry a f v as rs body' ce cp ca) | (t, body') <- mutBody body]
      _ -> []
    -- um comando apagado num ramo vira um bloco vazio
    block [x] = x
    block xs = SsBlock xs

-- | As mutações dos índices de um lugar (@m[k]@), sem mudar o lugar em si.
mutIndex :: Sexpr -> [(String, Sexpr)]
mutIndex lv = case lv of
  SxIndex a k -> [(t, SxIndex a' k) | (t, a') <- mutIndex a] <> [(t, SxIndex a k') | (t, k') <- mutE k]
  SxField a f -> [(t, SxField a' f) | (t, a') <- mutIndex a]
  _ -> []

-- * Contratos

-- | Todos os mutantes do contrato (com repetições e sem conferência).
contractMutants :: Scontract -> [Mutant]
contractMutants (MkSContract n sts ens vs fs k evs ers ms iface rcv fb) =
  [Mutant t (n <> "." <> svName v) (MkSContract n sts ens vs' fs k evs ers ms iface rcv fb)
    | (pre, v, post) <- splits vs, (t, v') <- mutVar v, let vs' = pre <> (v' : post)]
  <> [Mutant t (n <> "." <> sfName f) (MkSContract n sts ens vs fs' k evs ers ms iface rcv fb)
       | (pre, f, post) <- splits fs, (t, f') <- mutFun f, let fs' = pre <> (f' : post)]
  <> [Mutant t (n <> ".constructor") (MkSContract n sts ens vs fs (Just k') evs ers ms iface rcv fb)
       | Just (MkSCtor ps body mods p) <- [k], (t, body') <- mutBody body, let k' = MkSCtor ps body' mods p]
  <> [Mutant t (n <> "." <> md) (MkSContract n sts ens vs fs k evs ers ms' iface rcv fb)
       | (pre, MkSMod md ps body, post) <- splits ms, (t, body') <- mutBody body
       , let ms' = pre <> (MkSMod md ps body' : post)]
  <> [Mutant t (n <> ".receive") (MkSContract n sts ens vs fs k evs ers ms iface (Just r') fb)
       | Just r <- [rcv], (t, r') <- mutFun r]
  <> [Mutant t (n <> ".fallback") (MkSContract n sts ens vs fs k evs ers ms iface rcv (Just f'))
       | Just f <- [fb], (t, f') <- mutFun f]
  where
    svName (MkSVar x _ _ _ _) = x
    sfName (MkSFun x _ _ _ _ _ _) = x
    mutVar (MkSVar x ty vis ini kind) = [(t, MkSVar x ty vis (Just e') kind) | Just e <- [ini], (t, e') <- mutE e]
    mutFun (MkSFun x ps rs vis mu body mods) = [(t, MkSFun x ps rs vis mu body' mods) | (t, body') <- mutBody body]

-- | Os mutantes válidos do contrato @target@ do programa: aceitos pela
-- elaboração e o type checker extraídos, diferentes do original e entre si
-- (pelo texto impresso), na ordem em que aparecem. Devolve o programa
-- mutado de cada um e o número de mutantes rejeitados.
validMutants :: Sprogram -> String -> ([(Mutant, Sprogram)], Int)
validMutants sp target = go (Set.singleton (printed sp)) [] 0 candidates
  where
    MkSProgram fsts fens fevs fers cs = sp
    candidates = concat [contractMutants c | c@(MkSContract n _ _ _ _ _ _ _ _ _ _ _) <- cs, n == target]
    replace m = MkSProgram fsts fens fevs fers [if name c == target then mContract m else c | c <- cs]
    name (MkSContract n _ _ _ _ _ _ _ _ _ _ _) = n
    printed = renderProgram
    go _ acc rej [] = (reverse acc, rej)
    go seen acc rej (m : rest) =
      let sp' = replace m
          txt = printed sp'
      in if txt `Set.member` seen
           then go seen acc rej rest
           else case newWorldFromSource sp' of
             Left _ -> go (Set.insert txt seen) acc (rej + 1) rest
             Right _ -> go (Set.insert txt seen) ((m, sp') : acc) rej rest

-- | As linhas que mudaram entre o programa original e o mutante, impressos:
-- as do original e as do mutante, sem o prefixo e o sufixo comuns.
mutantDiff :: Sprogram -> Sprogram -> ([String], [String])
mutantDiff a b =
  let la = lines (T.unpack (renderProgram a))
      lb = lines (T.unpack (renderProgram b))
      pre = length (takeWhile id (zipWith (==) la lb))
      la' = drop pre la
      lb' = drop pre lb
      suf = length (takeWhile id (zipWith (==) (reverse la') (reverse lb')))
      trim = map (dropWhile (== ' '))
  in (trim (take (length la' - suf) la'), trim (take (length lb' - suf) lb'))
