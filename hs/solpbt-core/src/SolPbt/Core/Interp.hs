{-# LANGUAGE StandaloneDeriving #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | Fachada sobre o código extraído do Rocq (F3, fragmento M1).
--
-- Reexporta a sintaxe anotada, o interpretador e o type checker provados em
-- @coq/@. A API de execução completa (estado global, atores, sequências de
-- transações) é a F4; este módulo só dá acesso ao que foi extraído.
module SolPbt.Core.Interp
  ( -- * Sintaxe anotada (@coq/Syntax.v@)
    E.Ty (..)
  , E.Value (..)
  , E.Env_var (..)
  , E.Unop (..)
  , E.Binop (..)
  , E.Mode (..)
  , E.Expr (..)
  , E.Rmsg (..)
  , E.Stmt (..)
  , E.Visibility (..)
  , E.Mutability (..)
  , E.Var_decl (..)
  , E.Fun_decl (..)
  , E.Ctor_decl (..)
  , E.Contract (..)
  , E.Program
    -- * Estado e transações (@coq/State.v@)
  , E.Revdata (..)
  , E.Xres (..)
  , E.Block (..)
  , E.Tx (..)
  , E.Tx_result (..)
  , E.Result (..)
  , E.State
  , emptyState
  , hasCode
    -- * Execução (@coq/Interp.v@)
  , interpTx
  , getter
    -- * Type checker (@coq/Typecheck.v@)
  , typecheck
    -- * Aritmética (@coq/Values.v@)
  , evalBinop
  , zQuot
  , zRem
  ) where

import qualified Data.Map.Strict as Map
import qualified Extracted as E

deriving instance Eq E.Ty
deriving instance Show E.Ty
deriving instance Eq E.Value
deriving instance Show E.Value
deriving instance Eq E.Revdata
deriving instance Show E.Revdata
deriving instance Eq E.Tx_result
deriving instance Show E.Tx_result
deriving instance Eq E.Mode
deriving instance Show E.Mode
deriving instance Eq E.Binop
deriving instance Show E.Binop
deriving instance Eq a => Eq (E.Xres a)
deriving instance Show a => Show (E.Xres a)

instance Functor E.Result where
  fmap f (E.Ok a) = E.Ok (f a)
  fmap _ E.OutOfFuel = E.OutOfFuel
  fmap _ E.Stuck = E.Stuck

instance Show a => Show (E.Result a) where
  show (E.Ok a) = "Ok " <> show a
  show E.OutOfFuel = "OutOfFuel"
  show E.Stuck = "Stuck"

-- | Estado global sem contas.
emptyState :: E.State
emptyState = Map.empty

hasCode :: E.State -> Integer -> Bool
hasCode = E.has_code

-- | Executa uma transação com o fuel dado. Em revert ou transação inválida,
-- o estado devolvido é o de entrada (teorema T5).
interpTx :: Integer -> E.Program -> E.State -> E.Tx -> E.Result (E.Tx_result, E.State)
interpTx = E.interp_tx

-- | Chama o getter @f@ do contrato em @addr@ e devolve o valor lido, se a
-- chamada tiver sucesso. Getters não alteram o estado.
getter :: E.Program -> E.State -> Integer -> String -> [E.Value] -> Maybe E.Value
getter p sg addr f args =
  case E.interp_tx 1000 p sg (E.TxCall 0 addr f args (E.MkBlock 0 0 0)) of
    E.Ok (E.TxSuccess [v], _) -> Just v
    _ -> Nothing

typecheck :: E.Program -> Bool
typecheck = E.typecheck

evalBinop :: E.Binop -> E.Ty -> E.Mode -> E.Value -> E.Value -> Maybe (E.Xres E.Value)
evalBinop = E.eval_binop

zQuot, zRem :: Integer -> Integer -> Integer
zQuot = E.z_quot
zRem = E.z_rem
