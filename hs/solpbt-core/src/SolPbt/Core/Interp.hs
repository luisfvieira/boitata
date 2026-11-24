{-# LANGUAGE StandaloneDeriving #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | Fachada sobre o código extraído do Rocq (F3 e F3b).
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
  , E.Sval (..)
  , E.Entry (..)
  , emptyState
  , hasCode
  , readStorage
  , keyOf
  , dispatch
  , codeOf
    -- * Execução (@coq/Interp.v@)
  , interpTx
    -- * Type checker (@coq/Typecheck.v@)
  , typecheck
  , checkContract
  , checkVar
  , checkFun
  , checkCtor
    -- * Aritmética (@coq/Values.v@)
  , evalBinop
  , evalUnop
  , evalConv
  , convOk
  , zQuot
  , zRem
  , zLand
  , zLor
  , zLxor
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
deriving instance Eq E.Visibility
deriving instance Show E.Visibility
deriving instance Eq E.Mutability
deriving instance Show E.Mutability
deriving instance Eq E.Mode
deriving instance Show E.Mode
deriving instance Eq E.Binop
deriving instance Show E.Binop
deriving instance Eq E.Unop
deriving instance Show E.Unop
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

typecheck :: E.Program -> Bool
typecheck = E.typecheck

-- | Checagens por declaração, usadas para localizar um erro de tipo.
checkContract :: E.Program -> E.Contract -> Bool
checkContract = E.check_contract

checkVar :: E.Contract -> E.Var_decl -> Bool
checkVar = E.check_var

checkFun :: E.Program -> E.Contract -> E.Fun_decl -> Bool
checkFun = E.check_fun

checkCtor :: E.Program -> E.Contract -> E.Ctor_decl -> Bool
checkCtor = E.check_ctor

-- | Lê o valor de storage da variável @s@ do contrato em @addr@, seguindo
-- as chaves de mapeamento já codificadas como inteiros.
readStorage :: E.State -> Integer -> String -> [Integer] -> Maybe E.Sval
readStorage = E.read_storage

-- | Codificação de uma chave de mapeamento ([Values.key_of]).
keyOf :: E.Value -> Maybe Integer
keyOf = E.key_of

-- | Entrada externa (função ou getter) de um contrato.
dispatch :: E.Contract -> String -> Maybe E.Entry
dispatch = E.dispatch

-- | Nome do contrato implantado em @addr@, se houver.
codeOf :: E.State -> Integer -> Maybe String
codeOf sg a = Map.lookup a sg >>= E.acc_code

evalBinop :: E.Binop -> E.Ty -> E.Mode -> E.Value -> E.Value -> Maybe (E.Xres E.Value)
evalBinop = E.eval_binop

evalUnop :: E.Unop -> E.Ty -> E.Mode -> E.Value -> Maybe (E.Xres E.Value)
evalUnop = E.eval_unop

-- | Conversão de um valor de tipo [t1] para [t2] ('Nothing' se a tipagem a rejeita).
evalConv :: E.Ty -> E.Ty -> E.Value -> Maybe (E.Xres E.Value)
evalConv = E.eval_conv

-- | Conversões explícitas admitidas entre tipos valor (seção "Conversões explícitas").
convOk :: E.Ty -> E.Ty -> Bool
convOk = E.conv_ok

zQuot, zRem :: Integer -> Integer -> Integer
zQuot = E.z_quot
zRem = E.z_rem

-- | Realizadores de [Z.land], [Z.lor] e [Z.lxor] (só para os testes).
zLand, zLor, zLxor :: Integer -> Integer -> Integer
zLand = E.z_land
zLor = E.z_lor
zLxor = E.z_lxor
