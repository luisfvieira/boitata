-- | Contrato atacante gerado a partir da interface dos alvos (ADR 0023).
--
-- O atacante é um ator com código: as sequências o fazem chamar as funções
-- dos alvos (@call_f@, repassando o valor recebido), e @arm_f@ prepara uma
-- reentrada, que o @receive@ ou o @fallback@ executa uma vez quando um alvo
-- lhe envia ether ou o chama. Com ele, o motor encontra reentrâncias sem que
-- o usuário escreva um atacante. Exemplo, para um alvo @Bank@ com @deposit@
-- (@payable@) e @withdraw@:
--
-- @
-- contract BoitataAttacker {
--     Bank private immutable target;
--     uint256 private armed;
--     uint256 private armedValue;
--     constructor(Bank t0) { target = t0; }
--     function call_deposit() public payable { target.deposit{value: msg.value}(); }
--     function arm_deposit(uint256 value) public { armed = 1; armedValue = value; }
--     function call_withdraw() public { target.withdraw(); }
--     function arm_withdraw() public { armed = 2; }
--     receive() external payable { reenter(); }
--     fallback() external payable { reenter(); }
--     function reenter() private { ... }
-- }
-- @
--
-- Só entram as funções que mudam o estado (nem @view@ nem @pure@, nem
-- @invariant_*@/@property_*@) com parâmetros de tipo valor (inteiros,
-- @bool@, @address@, @bytesM@ e tipos de contrato) e retornos sem structs
-- nem enums: eles são declarados no contrato alvo, e um contrato não usa os
-- tipos nomeados de outro (ADR 0018). O contrato é a forma concreta (@coq/Surface.v@): a
-- elaboração e o type checker extraídos o conferem quando o mundo é criado,
-- e os testes conferem que o atacante de interfaces aleatórias é aceito.
module SolPbt.PBT.Attacker
  ( attackerFor
  , attackerName
  , attackerFunctions
  ) where

import Data.Char (isAlphaNum)
import Data.List (find)
import SolPbt.Core.Build
import SolPbt.Core.Interp (Scontract (..), Sprogram, Sty (..), contractsOf)
import SolPbt.Core.World
import SolPbt.PBT.Call (EntryRole (..), entryRole)

-- | O nome do atacante gerado para o programa: @BoitataAttacker@, ou com um
-- sufixo numérico se o programa já tem um contrato com esse nome.
attackerName :: Sprogram -> String
attackerName sp = case [n | n <- "BoitataAttacker" : ["BoitataAttacker" <> show i | i <- [2 :: Int ..]], n `notElem` names] of
  n : _ -> n
  [] -> "BoitataAttacker"
  where
    names = [n | MkSContract n _ _ _ _ _ _ _ _ _ _ _ <- contractsOf sp]

-- | As funções de cada alvo que o atacante envolve: nome, tipos dos
-- parâmetros e se é @payable@.
attackerFunctions :: World -> String -> Either String [(String, [Ty], Bool)]
attackerFunctions w c = case findContract c w of
  Nothing -> Left ("the program has no contract " <> c)
  Just ct -> Right
    [ (entryName s, entryParams s, entryMutability s == Payable)
    | s <- externalInterface ct
    , entryKind s == FunctionEntry
    , entryMutability s `elem` [Nonpayable, Payable]
    , entryRole s == PlainEntry
    , all valueType (entryParams s)
    , all unnamed (entryReturns s) ]
  where
    unnamed t = case t of
      TStruct _ _ -> False
      TEnum _ _ -> False
      TMem t' -> unnamed t'
      TArray t' _ -> unnamed t'
      TDArray t' -> unnamed t'
      _ -> True
    valueType t = case t of
      TBool -> True
      TUint _ -> True
      TInt _ -> True
      TBytes _ -> True
      TAddress -> True
      TAddrPay -> True
      TContract _ -> True
      TString -> True
      _ -> False

-- | O atacante para os contratos alvo dados (nomes de contratos do programa,
-- na ordem dos parâmetros do construtor, que recebe os endereços). Com um só
-- alvo, as funções são @call_f@ e @arm_f@; com vários, @call_C_f@ e
-- @arm_C_f@.
attackerFor :: Sprogram -> [String] -> Either String Scontract
attackerFor sp targets = do
  w <- either (Left . renderTypeError) Right (newWorldFromSource sp)
  case find (\t -> length (filter (== t) targets) > 1) targets of
    Just t -> Left ("repeated target in the attacker: " <> t)
    Nothing -> pure ()
  if null targets then Left "the attacker needs at least one target" else pure ()
  fss <- traverse (attackerFunctions w) targets
  let single = length targets == 1
      tvar i = if single then "target" else "target" <> show (i :: Int)
      prefix c = if single then "" else sanitize c <> "_"
      -- (índice da reentrada, variável do alvo, função, tipos, payable)
      fns = zipWith (\k (i, c, (f, ts, p)) -> (k, tvar i, prefix c <> sanitize f, f, ts, p)) [1 :: Integer ..]
              [(i, c, fn) | (i, c, fs) <- zip3 [0 ..] targets fss, fn <- fs]
      ps ts = [("p" <> show j, locOf t) | (j, t) <- zip [0 :: Int ..] ts]
      slots k ts = ["a" <> show k <> "_" <> show j | j <- [0 .. length ts - 1]]
      targetVars = [immutable Private (SyNamed c) (tvar i) Nothing | (i, c) <- zip [0 ..] targets]
      slotVars = [stateVar Private (styOf t) x Nothing | (k, _, _, _, ts, _) <- fns, (x, t) <- zip (slots k ts) ts]
      callFun (_, tv, n, f, ts, p) =
        fun ("call_" <> n) (ps ts) [] Public (if p then Payable else Nonpayable)
          [ext (var tv) f (if p then Just msgValue else Nothing) (map (var . fst) (ps ts))]
      armFun (k, _, n, _, ts, p) =
        fun ("arm_" <> n) (ps ts <> [("value", uint256) | p]) [] Public Nonpayable $
          [st "armed" =: lit k]
          <> [st x =: var y | (x, (y, _)) <- zip (slots k ts) (ps ts)]
          <> [st "armedValue" =: var "value" | p]
      reentry (k, tv, _, f, ts, p) =
        (k, ext (var tv) f (if p then Just (st "armedValue") else Nothing) (map st (slots k ts)))
      dispatch [] = []
      dispatch ((k, s) : rest) = [ifS (eq (var "k") (lit k)) [s] (dispatch rest)]
      reenter = fun "reenter" [] [] Private Nonpayable $
        [ decl uint256 "k" (st "armed")
        , ifThen (eq (var "k") (lit 0)) [ret0]
        , st "armed" =: lit 0
        ] <> dispatch (map reentry fns)
      body =
        contract (attackerName sp)
          ( targetVars
            <> [stateVar Private uint256 "armed" Nothing, stateVar Private uint256 "armedValue" Nothing]
            <> slotVars )
          (concat [[callFun f, armFun f] | f <- fns] <> [reenter])
          (Just (ctor [("t" <> show i, SyNamed c) | (i, c) <- zip [0 :: Int ..] targets]
                      [st (tvar i) =: var ("t" <> show i) | (i, _) <- zip [0 ..] targets]))
  pure (withFallback True [callS "reenter" []] (withReceive [callS "reenter" []] body))
  where
    ext e f v args = maybe (extS e f args) (\x -> extSV e f x args) v

-- | O tipo concreto de um tipo valor.
styOf :: Ty -> Sty
styOf t = case t of
  TBool -> SyBool
  TUint n -> SyUint n
  TInt n -> SyInt n
  TBytes m -> SyBytes m
  TAddress -> SyAddress
  TAddrPay -> SyAddrPay
  TContract c -> SyNamed c
  TString -> SyString
  _ -> SyUint 256

-- | O tipo de um parâmetro: o de 'styOf', com @string memory@ (ADR 0031).
locOf :: Ty -> Sty
locOf t = case t of
  TString -> SyMem SyString
  _ -> styOf t

sanitize :: String -> String
sanitize = map (\ch -> if isAlphaNum ch then ch else '_')
