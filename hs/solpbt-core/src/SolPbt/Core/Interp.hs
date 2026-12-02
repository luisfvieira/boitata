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
  , E.Selector (..)
  , E.Value (..)
  , E.Env_var (..)
  , E.Unop (..)
  , E.Binop (..)
  , E.Mode (..)
  , E.Expr (..)
  , E.Ltarget (..)
  , E.Stmt (..)
  , E.Visibility (..)
  , E.Mutability (..)
  , E.Var_decl (..)
  , E.Fun_decl (..)
  , E.Ctor_decl (..)
  , E.Event_decl (..)
  , E.Error_decl (..)
  , E.Contract (..)
  , E.Program
    -- * Sintaxe concreta e elaboração (@coq/Surface.v@, @coq/Elab.v@)
  , E.Sty (..)
  , E.Slen (..)
  , E.Sexpr (..)
  , E.Stup (..)
  , E.Sstmt (..)
  , E.Vkind (..)
  , E.Svar_decl (..)
  , E.Sfun_decl (..)
  , E.Sctor_decl (..)
  , E.Sstruct_decl (..)
  , E.Senum_decl (..)
  , E.Sevent_decl (..)
  , E.Serror_decl (..)
  , E.Smod_decl (..)
  , E.Smod_inv
  , E.Scontract (..)
  , E.Sprogram (..)
  , programOf
  , contractsOf
  , addContracts
  , E.Xtable
  , elaborate
  , scopeContract
  , scopedContracts
  , baseName
  , xtableOf
  , progOk
  , ifaceOk
  , isContract
  , elabContract
  , elabContractIn
  , elabVar
  , elabFun
  , elabCtor
  , header
  , tdeclsOk
  , prepContract
  , constsOk
  , constOk
  , resolveTy
    -- * Estado e transações (@coq/State.v@)
  , E.Dval (..)
  , E.Log_entry (..)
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
  , balanceOf
  , setBalance
  , readStorage
  , keyOf
  , dispatch
  , getterSig
  , codeOf
    -- * Execução (@coq/Interp.v@)
  , interpTx
    -- * Type checker (@coq/Typecheck.v@)
  , typecheck
  , checkContract
  , checkVar
  , checkFun
  , checkCtor
  , checkEvent
  , checkError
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
  , zOfNat
  , zToNat
  , zmapSum
  ) where

import qualified Data.Map.Strict as Map
import qualified Extracted as E

deriving instance Eq E.Ty
deriving instance Show E.Ty
deriving instance Eq E.Value
deriving instance Show E.Value
deriving instance Eq E.Dval
deriving instance Show E.Dval
deriving instance Eq E.Log_entry
deriving instance Show E.Log_entry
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
deriving instance Eq E.Selector
deriving instance Show E.Selector
deriving instance Eq E.Env_var
deriving instance Show E.Env_var
deriving instance Eq E.Expr
deriving instance Show E.Expr
deriving instance Eq E.Ltarget
deriving instance Show E.Ltarget
deriving instance Eq E.Stmt
deriving instance Show E.Stmt
deriving instance Eq E.Var_decl
deriving instance Show E.Var_decl
deriving instance Eq E.Fun_decl
deriving instance Show E.Fun_decl
deriving instance Eq E.Ctor_decl
deriving instance Show E.Ctor_decl
deriving instance Eq E.Event_decl
deriving instance Show E.Event_decl
deriving instance Eq E.Error_decl
deriving instance Show E.Error_decl
deriving instance Eq E.Contract
deriving instance Show E.Contract
deriving instance Eq E.Slen
deriving instance Show E.Slen
deriving instance Eq E.Sty
deriving instance Show E.Sty
deriving instance Eq E.Sstruct_decl
deriving instance Show E.Sstruct_decl
deriving instance Eq E.Senum_decl
deriving instance Show E.Senum_decl
deriving instance Eq E.Sexpr
deriving instance Show E.Sexpr
deriving instance Eq E.Stup
deriving instance Show E.Stup
deriving instance Eq E.Sstmt
deriving instance Show E.Sstmt
deriving instance Eq E.Vkind
deriving instance Show E.Vkind
deriving instance Eq E.Svar_decl
deriving instance Show E.Svar_decl
deriving instance Eq E.Sfun_decl
deriving instance Show E.Sfun_decl
deriving instance Eq E.Sctor_decl
deriving instance Show E.Sctor_decl
deriving instance Eq E.Sevent_decl
deriving instance Show E.Sevent_decl
deriving instance Eq E.Serror_decl
deriving instance Eq E.Smod_decl
deriving instance Show E.Serror_decl
deriving instance Show E.Smod_decl
deriving instance Eq E.Scontract
deriving instance Show E.Scontract
deriving instance Eq E.Sprogram
deriving instance Show E.Sprogram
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

-- | Saldo de uma conta e alteração dele ([State.balance_of], [set_balance]).
balanceOf :: E.State -> Integer -> Integer
balanceOf = E.balance_of

setBalance :: E.State -> Integer -> Integer -> E.State
setBalance = E.set_balance

-- | Executa uma transação com o fuel dado. Em revert ou transação inválida,
-- o estado devolvido é o de entrada (teorema T5).
interpTx :: Integer -> E.Program -> E.State -> E.Tx -> E.Result (E.Tx_result, E.State)
interpTx = E.interp_tx

typecheck :: E.Program -> Bool
typecheck = E.typecheck

-- | Elaboração da forma concreta para a anotada (ADR 0010): o programa
-- anotado, se o programa concreto é bem tipado (teoremas @elab_sound@ e
-- @elab_complete@ de @coq/Elab.v@).
elaborate :: E.Sprogram -> Maybe E.Program
elaborate = E.elaborate

-- | Um programa sem declarações de nível de arquivo.
programOf :: [E.Scontract] -> E.Sprogram
programOf = E.MkSProgram [] [] [] []

-- | Os contratos e interfaces do programa.
contractsOf :: E.Sprogram -> [E.Scontract]
contractsOf = E.sp_contracts

-- | O programa com mais contratos, depois dos que ele tem.
addContracts :: E.Sprogram -> [E.Scontract] -> E.Sprogram
addContracts (E.MkSProgram sts ens evs ers cs) cs' = E.MkSProgram sts ens evs ers (cs <> cs')

-- | O contrato com as declarações que vê no programa, com nomes canônicos
-- (F13c, ADR 0033): as structs e enums dele como @C.S@, os de nível de
-- arquivo com o nome simples e os dos outros contratos como @D.S@.
scopeContract :: E.Sprogram -> E.Scontract -> E.Scontract
scopeContract = E.scope_c

-- | Os contratos (sem as interfaces) depois de 'scopeContract': os que a
-- elaboração elabora.
scopedContracts :: E.Sprogram -> [E.Scontract]
scopedContracts = E.scoped

-- | O nome simples de um nome qualificado (@D.E@ ↦ @E@), que a assinatura
-- ABI de eventos e erros usa.
baseName :: String -> String
baseName = E.base_name

-- | A interface externa de cada contrato e interface do programa, que a
-- elaboração consulta nas chamadas externas (ADR 0018).
xtableOf :: E.Sprogram -> E.Xtable
xtableOf = E.xtable_of

-- | Nomes de contratos e interfaces distintos e interfaces bem formadas.
progOk :: E.Sprogram -> Bool
progOk = E.prog_ok

ifaceOk :: E.Sprogram -> E.Scontract -> Bool
ifaceOk = E.iface_ok

-- | Contrato (e não interface).
isContract :: E.Scontract -> Bool
isContract = E.is_contract

-- | Elaboração de um contrato isolado (um programa só com ele), sem a
-- checagem de tipos final.
elabContract :: E.Scontract -> Maybe E.Contract
elabContract c = E.elab_contract (E.xtable_of p) (E.scope_c p c)
  where p = programOf [c]

-- | Elaboração de um contrato com a tabela de interfaces do programa. Com as
-- funções abaixo, localiza a declaração que não se elabora.
elabContractIn :: E.Xtable -> E.Scontract -> Maybe E.Contract
elabContractIn = E.elab_contract

-- | Cabeçalho de um contrato: variáveis e assinaturas com os tipos resolvidos,
-- que a elaboração das expressões consulta ('Nothing' se um tipo não se
-- resolve).
header :: E.Xtable -> E.Scontract -> Maybe E.Contract
header = E.header

-- | Declarações de tipos do contrato bem formadas (nomes distintos, R-SHADOW).
tdeclsOk :: E.Scontract -> Bool
tdeclsOk = E.tdecls_ok

-- | O contrato com as constantes substituídas pelas suas expressões e os
-- getters das constantes públicas como funções (ADR 0015); 'Nothing' se há
-- uma dependência cíclica entre constantes.
prepContract :: E.Scontract -> Maybe E.Scontract
prepContract = E.prep

-- | Nomes distintos, com as constantes, e nenhuma local com o nome de uma
-- constante.
constsOk :: E.Scontract -> Bool
constsOk = E.consts_ok

-- | A declaração, se constante, é bem formada (dados o contrato original, o
-- preparado e o cabeçalho deste).
constOk :: E.Xtable -> E.Scontract -> E.Scontract -> E.Contract -> E.Svar_decl -> Bool
constOk = E.const_ok

-- | Um tipo da forma concreta resolvido com as declarações do contrato.
resolveTy :: E.Xtable -> E.Scontract -> E.Sty -> Maybe E.Ty
resolveTy = E.resolve

elabVar :: E.Xtable -> E.Scontract -> E.Contract -> E.Svar_decl -> Maybe E.Var_decl
elabVar = E.elab_var

elabFun :: E.Xtable -> E.Scontract -> E.Contract -> E.Sfun_decl -> Maybe E.Fun_decl
elabFun = E.elab_fun

elabCtor :: E.Xtable -> E.Scontract -> E.Contract -> E.Sctor_decl -> Maybe E.Ctor_decl
elabCtor = E.elab_ctor

-- | Checagens por declaração, usadas para localizar um erro de tipo.
checkContract :: E.Program -> E.Contract -> Bool
checkContract = E.check_contract

checkVar :: E.Contract -> E.Var_decl -> Bool
checkVar = E.check_var

checkFun :: E.Program -> E.Contract -> E.Fun_decl -> Bool
checkFun = E.check_fun

checkCtor :: E.Program -> E.Contract -> E.Ctor_decl -> Bool
checkCtor = E.check_ctor

checkEvent :: E.Event_decl -> Bool
checkEvent = E.check_event

checkError :: E.Error_decl -> Bool
checkError = E.check_error

-- | Lê o valor de storage da variável @s@ do contrato em @addr@, seguindo
-- os seletores (chaves de mapeamento já codificadas, campos e índices).
readStorage :: E.State -> Integer -> String -> [E.Selector] -> Maybe E.Sval
readStorage = E.read_storage

-- | Codificação de uma chave de mapeamento ([Values.key_of]).
keyOf :: E.Value -> Maybe Integer
keyOf = E.key_of

-- | Entrada externa (função ou getter) de um contrato.
dispatch :: E.Contract -> String -> Maybe E.Entry
dispatch = E.dispatch

-- | Parâmetros e retornos do getter de uma variável pública ([State.getter_sig]).
getterSig :: E.Ty -> ([E.Ty], [E.Ty])
getterSig = E.getter_sig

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

-- | Realizadores de [Z.of_nat], [Z.to_nat] e [ZMap.sum] (só para os testes).
zOfNat, zToNat :: Integer -> Integer
zOfNat = E.of_nat
zToNat = E.to_nat0

zmapSum :: (Integer -> a -> Integer) -> Map.Map Integer a -> Integer
zmapSum = E.sum
