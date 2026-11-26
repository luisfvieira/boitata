(** * Semantics — semântica relacional de passos grandes

    Transcrição das seções "Semântica de expressões", "Semântica de comandos",
    "Chamadas internas" e "Transações" da especificação. O esquema de
    propagação de revert da seção "Juízos" vira regras explícitas ([*_Rev*]):
    as premissas são avaliadas em ordem, e um revert interrompe a regra com o
    estado daquele ponto. O estado devolvido com um revert é descartado pela
    fronteira de atomicidade (a transação). O estado dos juízos de uma
    transação é [Σ = (h, σ)] ([mstate]): o heap, o estado global e o log da
    transação (ADR 0014).

    Juízos (com [F] o contexto do quadro, fixo numa chamada interna):
    - [eval_expr F rho sg e r sg']     expressões, [r : xres value];
    - [eval_place F rho sg e r sg']    lugares, [r : xres place];
    - [eval_list F rho sg es r sg']    argumentos, da esquerda para a direita;
    - [call_fun F sg f vs r sg']       chamada interna (E-Call/F-Corpo);
    - [exec_stmt F ys rho sg s o rho' sg']  comandos, com [ys] os nomes dos
      retornos da função em execução (a continuação Ψ, sem modificadores);
    - [exec_stmts ...]                 sequências;
    - [exec_tx P sg t res sg']         transações. *)

From Stdlib Require Import ZArith String List Bool.
From SolPbt Require Import Maps Syntax Values State.
Import ListNotations.
Local Open Scope Z_scope.

Inductive eval_expr (F : frame)
  : locals -> mstate -> expr -> xres value -> mstate -> Prop :=
| E_Lit : forall rho sg t v,
    eval_expr F rho sg (ELit t v) (XOk v) sg
| E_Env : forall rho sg a,
    eval_expr F rho sg (EEnv a) (XOk (env_value F a)) sg
| E_Place : forall rho sg e l sg' v,
    is_place e = true ->
    eval_place F rho sg e (XOk l) sg' ->
    load F rho sg' l = Some v ->
    eval_expr F rho sg e (XOk v) sg'
| E_PlaceRev : forall rho sg e err sg',
    is_place e = true ->
    eval_place F rho sg e (XRev err) sg' ->
    eval_expr F rho sg e (XRev err) sg'
| E_Un : forall rho sg op t m e v sg' r,
    eval_expr F rho sg e (XOk v) sg' ->
    eval_unop op t m v = Some r ->
    eval_expr F rho sg (EUn op t m e) r sg'
| E_UnRev : forall rho sg op t m e err sg',
    eval_expr F rho sg e (XRev err) sg' ->
    eval_expr F rho sg (EUn op t m e) (XRev err) sg'
| E_Bin : forall rho sg op t m e1 e2 v1 sg1 v2 sg2 r,
    eval_expr F rho sg e1 (XOk v1) sg1 ->
    eval_expr F rho sg1 e2 (XOk v2) sg2 ->
    eval_binop op t m v1 v2 = Some r ->
    eval_expr F rho sg (EBin op t m e1 e2) r sg2
| E_BinRev1 : forall rho sg op t m e1 e2 err sg1,
    eval_expr F rho sg e1 (XRev err) sg1 ->
    eval_expr F rho sg (EBin op t m e1 e2) (XRev err) sg1
| E_BinRev2 : forall rho sg op t m e1 e2 v1 sg1 err sg2,
    eval_expr F rho sg e1 (XOk v1) sg1 ->
    eval_expr F rho sg1 e2 (XRev err) sg2 ->
    eval_expr F rho sg (EBin op t m e1 e2) (XRev err) sg2
| E_Conv : forall rho sg t1 t2 e v sg' r,
    eval_expr F rho sg e (XOk v) sg' ->
    eval_conv t1 t2 v = Some r ->
    eval_expr F rho sg (EConv t1 t2 e) r sg'
| E_ConvRev : forall rho sg t1 t2 e err sg',
    eval_expr F rho sg e (XRev err) sg' ->
    eval_expr F rho sg (EConv t1 t2 e) (XRev err) sg'
| E_ByteAt : forall rho sg m e1 e2 z sg1 i sg2,
    eval_expr F rho sg e1 (XOk (VInt z)) sg1 ->
    eval_expr F rho sg1 e2 (XOk (VInt i)) sg2 ->
    eval_expr F rho sg (EByteAt m e1 e2) (byte_at m z i) sg2
| E_ByteAtRev1 : forall rho sg m e1 e2 err sg1,
    eval_expr F rho sg e1 (XRev err) sg1 ->
    eval_expr F rho sg (EByteAt m e1 e2) (XRev err) sg1
| E_ByteAtRev2 : forall rho sg m e1 e2 z sg1 err sg2,
    eval_expr F rho sg e1 (XOk (VInt z)) sg1 ->
    eval_expr F rho sg1 e2 (XRev err) sg2 ->
    eval_expr F rho sg (EByteAt m e1 e2) (XRev err) sg2
| E_CondT : forall rho sg e0 e1 e2 sg1 r sg2,
    eval_expr F rho sg e0 (XOk (VBool true)) sg1 ->
    eval_expr F rho sg1 e1 r sg2 ->
    eval_expr F rho sg (ECond e0 e1 e2) r sg2
| E_CondF : forall rho sg e0 e1 e2 sg1 r sg2,
    eval_expr F rho sg e0 (XOk (VBool false)) sg1 ->
    eval_expr F rho sg1 e2 r sg2 ->
    eval_expr F rho sg (ECond e0 e1 e2) r sg2
| E_CondRev : forall rho sg e0 e1 e2 err sg1,
    eval_expr F rho sg e0 (XRev err) sg1 ->
    eval_expr F rho sg (ECond e0 e1 e2) (XRev err) sg1
| E_AndF : forall rho sg e1 e2 sg1,
    eval_expr F rho sg e1 (XOk (VBool false)) sg1 ->
    eval_expr F rho sg (EAnd e1 e2) (XOk (VBool false)) sg1
| E_AndT : forall rho sg e1 e2 sg1 b sg2,
    eval_expr F rho sg e1 (XOk (VBool true)) sg1 ->
    eval_expr F rho sg1 e2 (XOk (VBool b)) sg2 ->
    eval_expr F rho sg (EAnd e1 e2) (XOk (VBool b)) sg2
| E_AndRev1 : forall rho sg e1 e2 err sg1,
    eval_expr F rho sg e1 (XRev err) sg1 ->
    eval_expr F rho sg (EAnd e1 e2) (XRev err) sg1
| E_AndRev2 : forall rho sg e1 e2 sg1 err sg2,
    eval_expr F rho sg e1 (XOk (VBool true)) sg1 ->
    eval_expr F rho sg1 e2 (XRev err) sg2 ->
    eval_expr F rho sg (EAnd e1 e2) (XRev err) sg2
| E_OrT : forall rho sg e1 e2 sg1,
    eval_expr F rho sg e1 (XOk (VBool true)) sg1 ->
    eval_expr F rho sg (EOr e1 e2) (XOk (VBool true)) sg1
| E_OrF : forall rho sg e1 e2 sg1 b sg2,
    eval_expr F rho sg e1 (XOk (VBool false)) sg1 ->
    eval_expr F rho sg1 e2 (XOk (VBool b)) sg2 ->
    eval_expr F rho sg (EOr e1 e2) (XOk (VBool b)) sg2
| E_OrRev1 : forall rho sg e1 e2 err sg1,
    eval_expr F rho sg e1 (XRev err) sg1 ->
    eval_expr F rho sg (EOr e1 e2) (XRev err) sg1
| E_OrRev2 : forall rho sg e1 e2 sg1 err sg2,
    eval_expr F rho sg e1 (XOk (VBool false)) sg1 ->
    eval_expr F rho sg1 e2 (XRev err) sg2 ->
    eval_expr F rho sg (EOr e1 e2) (XRev err) sg2
| E_Length : forall rho sg e s ks sg1 sv n,
    eval_expr F rho sg e (XOk (VPtr s ks)) sg1 ->
    read_storage (ms_st sg1) (fr_this F) s ks = Some sv ->
    sv_length sv = Some n ->
    eval_expr F rho sg (ELength e) (XOk (VInt n)) sg1
| E_LengthM : forall rho sg e r sg1 n,
    eval_expr F rho sg e (XOk (VRef r)) sg1 ->
    h_length (ms_heap sg1) r = Some n ->
    eval_expr F rho sg (ELength e) (XOk (VInt n)) sg1
| E_LengthRev : forall rho sg e err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    eval_expr F rho sg (ELength e) (XRev err) sg1
| E_Call : forall rho sg f args vs sg1 v sg2,
    eval_list F rho sg args (XOk vs) sg1 ->
    call_fun F sg1 f vs (XOk [v]) sg2 ->
    eval_expr F rho sg (ECall f args) (XOk v) sg2
| E_CallRev : forall rho sg f args vs sg1 err sg2,
    eval_list F rho sg args (XOk vs) sg1 ->
    call_fun F sg1 f vs (XRev err) sg2 ->
    eval_expr F rho sg (ECall f args) (XRev err) sg2
| E_CallArgsRev : forall rho sg f args err sg1,
    eval_list F rho sg args (XRev err) sg1 ->
    eval_expr F rho sg (ECall f args) (XRev err) sg1
(** [passa] de storage para memória: cópia profunda ([test_copies]). *)
| E_ToMem : forall rho sg t e s ks sg1 sv v h',
    eval_expr F rho sg e (XOk (VPtr s ks)) sg1 ->
    read_storage (ms_st sg1) (fr_this F) s ks = Some sv ->
    alloc_sv t sv (ms_heap sg1) = Some (v, h') ->
    eval_expr F rho sg (EToMem t e) (XOk v) (mkMS h' (ms_st sg1) (ms_log sg1))
| E_ToMemRev : forall rho sg t e err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    eval_expr F rho sg (EToMem t e) (XRev err) sg1
(** E-Struct: os argumentos (já com as cópias explícitas) da esquerda para a
    direita, depois um objeto novo. *)
| E_Struct : forall rho sg t args vs sg1 r h',
    eval_list F rho sg args (XOk vs) sg1 ->
    h_alloc (HObj t vs) (ms_heap sg1) = (r, h') ->
    eval_expr F rho sg (EStruct t args) (XOk (VRef r)) (mkMS h' (ms_st sg1) (ms_log sg1))
| E_StructRev : forall rho sg t args err sg1,
    eval_list F rho sg args (XRev err) sg1 ->
    eval_expr F rho sg (EStruct t args) (XRev err) sg1
(** E-New: [Panic(0x41)] a partir de [2^64] elementos. *)
| E_New : forall rho sg t e n sg1 v h',
    eval_expr F rho sg e (XOk (VInt n)) sg1 ->
    alloc_ok n = true ->
    alloc_new t n (ms_heap sg1) = (v, h') ->
    eval_expr F rho sg (ENew t e) (XOk v) (mkMS h' (ms_st sg1) (ms_log sg1))
| E_NewBig : forall rho sg t e n sg1,
    eval_expr F rho sg e (XOk (VInt n)) sg1 ->
    alloc_ok n = false ->
    eval_expr F rho sg (ENew t e) (XRev (RPanic panic_alloc)) sg1
| E_NewRev : forall rho sg t e err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    eval_expr F rho sg (ENew t e) (XRev err) sg1
(** [e.balance]: o saldo corrente da conta [e] [Ether: test_balanceOfAddress];
    o do próprio contrato já inclui o valor da transação
    [Ether: test_payableValue]. *)
| E_Balance : forall rho sg e a sg1,
    eval_expr F rho sg e (XOk (VInt a)) sg1 ->
    eval_expr F rho sg (EBalance e) (XOk (VInt (balance_of (ms_st sg1) a))) sg1
| E_BalanceRev : forall rho sg e err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    eval_expr F rho sg (EBalance e) (XRev err) sg1

with eval_place (F : frame)
  : locals -> mstate -> expr -> xres place -> mstate -> Prop :=
| L_Var : forall rho sg x,
    eval_place F rho sg (EVar x) (XOk (PVar x)) sg
| L_State : forall rho sg s,
    eval_place F rho sg (EState s) (XOk (PSt s [])) sg
| L_Map : forall rho sg e1 e2 s ks sg1 v sg2 k,
    eval_expr F rho sg e1 (XOk (VPtr s ks)) sg1 ->
    eval_expr F rho sg1 e2 (XOk v) sg2 ->
    key_of v = Some k ->
    eval_place F rho sg (EIndex e1 e2) (XOk (PSt s (ks ++ [SelKey k]))) sg2
| L_MapRev1 : forall rho sg e1 e2 err sg1,
    eval_expr F rho sg e1 (XRev err) sg1 ->
    eval_place F rho sg (EIndex e1 e2) (XRev err) sg1
| L_MapRev2 : forall rho sg e1 e2 s ks sg1 err sg2,
    eval_expr F rho sg e1 (XOk (VPtr s ks)) sg1 ->
    eval_expr F rho sg1 e2 (XRev err) sg2 ->
    eval_place F rho sg (EIndex e1 e2) (XRev err) sg2

(** L-CampoS e L-IdxS: o índice é verificado contra o comprimento no momento
    em que o caminho é criado. *)
| L_Field : forall rho sg e i s ks sg1,
    eval_expr F rho sg e (XOk (VPtr s ks)) sg1 ->
    eval_place F rho sg (EField e i) (XOk (PSt s (ks ++ [SelField i]))) sg1
| L_FieldM : forall rho sg e i r sg1,
    eval_expr F rho sg e (XOk (VRef r)) sg1 ->
    eval_place F rho sg (EField e i) (XOk (PMem r (Z.of_nat i))) sg1
| L_FieldRev : forall rho sg e i err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    eval_place F rho sg (EField e i) (XRev err) sg1
| L_Idx : forall rho sg e1 e2 s ks sg1 i sg2 sv n,
    eval_expr F rho sg e1 (XOk (VPtr s ks)) sg1 ->
    eval_expr F rho sg1 e2 (XOk (VInt i)) sg2 ->
    read_storage (ms_st sg2) (fr_this F) s ks = Some sv ->
    sv_length sv = Some n ->
    (0 <=? i) && (i <? n) = true ->
    eval_place F rho sg (EArrIdx e1 e2) (XOk (PSt s (ks ++ [SelIdx i]))) sg2
| L_IdxOut : forall rho sg e1 e2 s ks sg1 i sg2 sv n,
    eval_expr F rho sg e1 (XOk (VPtr s ks)) sg1 ->
    eval_expr F rho sg1 e2 (XOk (VInt i)) sg2 ->
    read_storage (ms_st sg2) (fr_this F) s ks = Some sv ->
    sv_length sv = Some n ->
    (0 <=? i) && (i <? n) = false ->
    eval_place F rho sg (EArrIdx e1 e2) (XRev (RPanic panic_index)) sg2
| L_IdxRev1 : forall rho sg e1 e2 err sg1,
    eval_expr F rho sg e1 (XRev err) sg1 ->
    eval_place F rho sg (EArrIdx e1 e2) (XRev err) sg1
| L_IdxRev2 : forall rho sg e1 e2 s ks sg1 err sg2,
    eval_expr F rho sg e1 (XOk (VPtr s ks)) sg1 ->
    eval_expr F rho sg1 e2 (XRev err) sg2 ->
    eval_place F rho sg (EArrIdx e1 e2) (XRev err) sg2
(** L-IdxM: o índice é verificado contra o comprimento do objeto. *)
| L_IdxM : forall rho sg e1 e2 r sg1 i sg2 n,
    eval_expr F rho sg e1 (XOk (VRef r)) sg1 ->
    eval_expr F rho sg1 e2 (XOk (VInt i)) sg2 ->
    h_length (ms_heap sg2) r = Some n ->
    (0 <=? i) && (i <? n) = true ->
    eval_place F rho sg (EArrIdx e1 e2) (XOk (PMem r i)) sg2
| L_IdxMOut : forall rho sg e1 e2 r sg1 i sg2 n,
    eval_expr F rho sg e1 (XOk (VRef r)) sg1 ->
    eval_expr F rho sg1 e2 (XOk (VInt i)) sg2 ->
    h_length (ms_heap sg2) r = Some n ->
    (0 <=? i) && (i <? n) = false ->
    eval_place F rho sg (EArrIdx e1 e2) (XRev (RPanic panic_index)) sg2
| L_IdxMRev2 : forall rho sg e1 e2 r sg1 err sg2,
    eval_expr F rho sg e1 (XOk (VRef r)) sg1 ->
    eval_expr F rho sg1 e2 (XRev err) sg2 ->
    eval_place F rho sg (EArrIdx e1 e2) (XRev err) sg2
with eval_list (F : frame)
  : locals -> mstate -> list expr -> xres (list value) -> mstate -> Prop :=
| EL_Nil : forall rho sg,
    eval_list F rho sg [] (XOk []) sg
| EL_Cons : forall rho sg e es v sg1 vs sg2,
    eval_expr F rho sg e (XOk v) sg1 ->
    eval_list F rho sg1 es (XOk vs) sg2 ->
    eval_list F rho sg (e :: es) (XOk (v :: vs)) sg2
| EL_ConsRev1 : forall rho sg e es err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    eval_list F rho sg (e :: es) (XRev err) sg1
| EL_ConsRev2 : forall rho sg e es v sg1 err sg2,
    eval_expr F rho sg e (XOk v) sg1 ->
    eval_list F rho sg1 es (XRev err) sg2 ->
    eval_list F rho sg (e :: es) (XRev err) sg2

(** E-Call e F-Corpo: ambiente novo com parâmetros e retornos zerados (os
    retornos em memória são objetos novos); o corpo termina com [norm] ou
    [ret]; o resultado são os retornos. O heap é o do chamador. *)
with call_fun (F : frame)
  : mstate -> ident -> list value -> xres (list value) -> mstate -> Prop :=
| Call_Ok : forall sg f vs fd rho0 h0 o rhof sg' rets,
    find_fun (c_funs (fr_contract F)) f = Some fd ->
    init_locals (fd_params fd) (fd_rets fd) vs (ms_heap sg) = Some (rho0, h0) ->
    exec_stmt F (map fst (fd_rets fd)) rho0 (mkMS h0 (ms_st sg) (ms_log sg)) (SBlock (fd_body fd)) o rhof sg' ->
    (o = ONorm \/ o = ORet) ->
    get_rets rhof (fd_rets fd) = Some rets ->
    call_fun F sg f vs (XOk rets) sg'
| Call_Rev : forall sg f vs fd rho0 h0 err rhof sg',
    find_fun (c_funs (fr_contract F)) f = Some fd ->
    init_locals (fd_params fd) (fd_rets fd) vs (ms_heap sg) = Some (rho0, h0) ->
    exec_stmt F (map fst (fd_rets fd)) rho0 (mkMS h0 (ms_st sg) (ms_log sg)) (SBlock (fd_body fd)) (ORev err) rhof sg' ->
    call_fun F sg f vs (XRev err) sg'

with exec_stmt (F : frame)
  : list ident -> locals -> mstate -> stmt -> outcome -> locals -> mstate -> Prop :=
| S_Decl : forall ys rho sg t x e v sg1,
    eval_expr F rho sg e (XOk v) sg1 ->
    exec_stmt F ys rho sg (SDecl t x (Some e)) ONorm (SMap.set rho x v) sg1
| S_DeclRev : forall ys rho sg t x e err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    exec_stmt F ys rho sg (SDecl t x (Some e)) (ORev err) rho sg1
| S_Decl0 : forall ys rho sg t x v h',
    local_zero t (ms_heap sg) = (v, h') ->
    exec_stmt F ys rho sg (SDecl t x None) ONorm (SMap.set rho x v) (mkMS h' (ms_st sg) (ms_log sg))
| S_Assign : forall ys rho sg lv e v sg1 l sg2 rho' sg3,
    eval_expr F rho sg e (XOk v) sg1 ->
    eval_place F rho sg1 lv (XOk l) sg2 ->
    store F rho sg2 l v = Some (rho', sg3) ->
    exec_stmt F ys rho sg (SAssign lv e) ONorm rho' sg3
| S_AssignRev1 : forall ys rho sg lv e err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    exec_stmt F ys rho sg (SAssign lv e) (ORev err) rho sg1
| S_AssignRev2 : forall ys rho sg lv e v sg1 err sg2,
    eval_expr F rho sg e (XOk v) sg1 ->
    eval_place F rho sg1 lv (XRev err) sg2 ->
    exec_stmt F ys rho sg (SAssign lv e) (ORev err) rho sg2
| S_Call : forall ys rho sg f args vs sg1 rets sg2,
    eval_list F rho sg args (XOk vs) sg1 ->
    call_fun F sg1 f vs (XOk rets) sg2 ->
    exec_stmt F ys rho sg (SCall f args) ONorm rho sg2
| S_CallRev : forall ys rho sg f args vs sg1 err sg2,
    eval_list F rho sg args (XOk vs) sg1 ->
    call_fun F sg1 f vs (XRev err) sg2 ->
    exec_stmt F ys rho sg (SCall f args) (ORev err) rho sg2
| S_CallArgsRev : forall ys rho sg f args err sg1,
    eval_list F rho sg args (XRev err) sg1 ->
    exec_stmt F ys rho sg (SCall f args) (ORev err) rho sg1
| S_Block : forall ys rho sg ss o rho' sg',
    exec_stmts F ys rho sg ss o rho' sg' ->
    exec_stmt F ys rho sg (SBlock ss) o (SMap.restrict rho' rho) sg'
| S_Unchecked : forall ys rho sg ss o rho' sg',
    exec_stmts F ys rho sg ss o rho' sg' ->
    exec_stmt F ys rho sg (SUnchecked ss) o (SMap.restrict rho' rho) sg'
| S_If : forall ys rho sg e s1 s2 b sg1 o rho' sg',
    eval_expr F rho sg e (XOk (VBool b)) sg1 ->
    exec_stmt F ys rho sg1 (if b then s1 else s2) o rho' sg' ->
    exec_stmt F ys rho sg (SIf e s1 s2) o rho' sg'
| S_IfRev : forall ys rho sg e s1 s2 err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    exec_stmt F ys rho sg (SIf e s1 s2) (ORev err) rho sg1
| S_WhileF : forall ys rho sg e s sg1,
    eval_expr F rho sg e (XOk (VBool false)) sg1 ->
    exec_stmt F ys rho sg (SWhile e s) ONorm rho sg1
| S_WhileT : forall ys rho sg e s sg1 o rho1 sg2 o' rho' sg',
    eval_expr F rho sg e (XOk (VBool true)) sg1 ->
    exec_stmt F ys rho sg1 s o rho1 sg2 ->
    (o = ONorm \/ o = OCont) ->
    exec_stmt F ys rho1 sg2 (SWhile e s) o' rho' sg' ->
    exec_stmt F ys rho sg (SWhile e s) o' rho' sg'
| S_WhileExit : forall ys rho sg e s sg1 o rho' sg' o',
    eval_expr F rho sg e (XOk (VBool true)) sg1 ->
    exec_stmt F ys rho sg1 s o rho' sg' ->
    loop_exit o = Some o' ->
    exec_stmt F ys rho sg (SWhile e s) o' rho' sg'
| S_WhileRev : forall ys rho sg e s err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    exec_stmt F ys rho sg (SWhile e s) (ORev err) rho sg1
| S_Break : forall ys rho sg,
    exec_stmt F ys rho sg SBreak OBrk rho sg
| S_Continue : forall ys rho sg,
    exec_stmt F ys rho sg SContinue OCont rho sg
| S_Return0 : forall ys rho sg,
    exec_stmt F ys rho sg (SReturn None) ORet rho sg
| S_Return : forall y rho sg e v sg1,
    eval_expr F rho sg e (XOk v) sg1 ->
    exec_stmt F [y] rho sg (SReturn (Some e)) ORet (SMap.set rho y v) sg1
| S_ReturnRev : forall ys rho sg e err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    exec_stmt F ys rho sg (SReturn (Some e)) (ORev err) rho sg1
| S_RequireT : forall ys rho sg e m sg1,
    eval_expr F rho sg e (XOk (VBool true)) sg1 ->
    exec_stmt F ys rho sg (SRequire e m) ONorm rho sg1
| S_RequireF : forall ys rho sg e m sg1,
    eval_expr F rho sg e (XOk (VBool false)) sg1 ->
    exec_stmt F ys rho sg (SRequire e m) (ORev (msg_data m)) rho sg1
| S_RequireRev : forall ys rho sg e m err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    exec_stmt F ys rho sg (SRequire e m) (ORev err) rho sg1
| S_Revert : forall ys rho sg m,
    exec_stmt F ys rho sg (SRevert m) (ORev (msg_data m)) rho sg
| S_AssertT : forall ys rho sg e sg1,
    eval_expr F rho sg e (XOk (VBool true)) sg1 ->
    exec_stmt F ys rho sg (SAssert e) ONorm rho sg1
| S_AssertF : forall ys rho sg e sg1,
    eval_expr F rho sg e (XOk (VBool false)) sg1 ->
    exec_stmt F ys rho sg (SAssert e) (ORev (RPanic panic_assert)) rho sg1
| S_AssertRev : forall ys rho sg e err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    exec_stmt F ys rho sg (SAssert e) (ORev err) rho sg1

(** S-Del: [apaga]. *)
| S_Delete : forall ys rho sg lv l sg1 rho' sg2,
    eval_place F rho sg lv (XOk l) sg1 ->
    delete F rho sg1 l = Some (rho', sg2) ->
    exec_stmt F ys rho sg (SDelete lv) ONorm rho' sg2
| S_DeleteRev : forall ys rho sg lv err sg1,
    eval_place F rho sg lv (XRev err) sg1 ->
    exec_stmt F ys rho sg (SDelete lv) (ORev err) rho sg1
(** S-Push: o array é avaliado como expressão (vale o seu caminho), depois o
    valor; um valor de tipo referência é copiado do storage. *)
| S_Push0 : forall ys rho sg lv s ks sg1 sv sv' st2,
    eval_expr F rho sg lv (XOk (VPtr s ks)) sg1 ->
    read_storage (ms_st sg1) (fr_this F) s ks = Some sv ->
    push_sv None sv = Some (Some sv') ->
    update_storage (ms_st sg1) (fr_this F) s ks (fun _ => Some sv') = Some st2 ->
    exec_stmt F ys rho sg (SPush lv None) ONorm rho (mkMS (ms_heap sg1) st2 (ms_log sg1))
| S_Push0Full : forall ys rho sg lv s ks sg1 sv,
    eval_expr F rho sg lv (XOk (VPtr s ks)) sg1 ->
    read_storage (ms_st sg1) (fr_this F) s ks = Some sv ->
    push_sv None sv = Some None ->
    exec_stmt F ys rho sg (SPush lv None) (ORev (RPanic panic_alloc)) rho sg1
| S_Push : forall ys rho sg lv e s ks sg1 v sg2 y sv sv' st3,
    eval_expr F rho sg lv (XOk (VPtr s ks)) sg1 ->
    eval_expr F rho sg1 e (XOk v) sg2 ->
    src_sval F sg2 v = Some y ->
    read_storage (ms_st sg2) (fr_this F) s ks = Some sv ->
    push_sv (Some y) sv = Some (Some sv') ->
    update_storage (ms_st sg2) (fr_this F) s ks (fun _ => Some sv') = Some st3 ->
    exec_stmt F ys rho sg (SPush lv (Some e)) ONorm rho (mkMS (ms_heap sg2) st3 (ms_log sg2))
| S_PushFull : forall ys rho sg lv e s ks sg1 v sg2 y sv,
    eval_expr F rho sg lv (XOk (VPtr s ks)) sg1 ->
    eval_expr F rho sg1 e (XOk v) sg2 ->
    src_sval F sg2 v = Some y ->
    read_storage (ms_st sg2) (fr_this F) s ks = Some sv ->
    push_sv (Some y) sv = Some None ->
    exec_stmt F ys rho sg (SPush lv (Some e)) (ORev (RPanic panic_alloc)) rho sg2
| S_PushRev1 : forall ys rho sg lv oe err sg1,
    eval_expr F rho sg lv (XRev err) sg1 ->
    exec_stmt F ys rho sg (SPush lv oe) (ORev err) rho sg1
| S_PushRev2 : forall ys rho sg lv e s ks sg1 err sg2,
    eval_expr F rho sg lv (XOk (VPtr s ks)) sg1 ->
    eval_expr F rho sg1 e (XRev err) sg2 ->
    exec_stmt F ys rho sg (SPush lv (Some e)) (ORev err) rho sg2
(** S-Pop: [Panic(0x31)] num array vazio. *)
| S_Pop : forall ys rho sg lv s ks sg1 sv sv' st2,
    eval_expr F rho sg lv (XOk (VPtr s ks)) sg1 ->
    read_storage (ms_st sg1) (fr_this F) s ks = Some sv ->
    pop_sv sv = Some (Some sv') ->
    update_storage (ms_st sg1) (fr_this F) s ks (fun _ => Some sv') = Some st2 ->
    exec_stmt F ys rho sg (SPop lv) ONorm rho (mkMS (ms_heap sg1) st2 (ms_log sg1))
| S_PopEmpty : forall ys rho sg lv s ks sg1 sv,
    eval_expr F rho sg lv (XOk (VPtr s ks)) sg1 ->
    read_storage (ms_st sg1) (fr_this F) s ks = Some sv ->
    pop_sv sv = Some None ->
    exec_stmt F ys rho sg (SPop lv) (ORev (RPanic panic_pop)) rho sg1
| S_PopRev : forall ys rho sg lv err sg1,
    eval_expr F rho sg lv (XRev err) sg1 ->
    exec_stmt F ys rho sg (SPop lv) (ORev err) rho sg1
(** S-Emit: os argumentos são avaliados e tomados como valores profundos no
    fim; o evento vai para o fim do log (ADR 0014). *)
| S_Emit : forall ys rho sg ev args vs sg1 ed,
    eval_list F rho sg args (XOk vs) sg1 ->
    find_event (c_events (fr_contract F)) ev = Some ed ->
    exec_stmt F ys rho sg (SEmit ev args) ONorm rho
      (emit_log sg1 (fr_this F) ev (prof_args (ms_heap sg1) (map fst (ev_params ed)) vs))
| S_EmitRev : forall ys rho sg ev args err sg1,
    eval_list F rho sg args (XRev err) sg1 ->
    exec_stmt F ys rho sg (SEmit ev args) (ORev err) rho sg1
(** S-Rev e S-Req com erro customizado: [Custom(sig, d⃗)]. Em [require], os
    argumentos são avaliados mesmo com a condição verdadeira
    ([test_requireEvaluatesArguments]). *)
| S_RevertErr : forall ys rho sg er args vs sg1 ed,
    eval_list F rho sg args (XOk vs) sg1 ->
    find_error (c_errors (fr_contract F)) er = Some ed ->
    exec_stmt F ys rho sg (SRevertErr er args)
      (ORev (RCustom (err_sig ed) (prof_args (ms_heap sg1) (er_params ed) vs))) rho sg1
| S_RevertErrRev : forall ys rho sg er args err sg1,
    eval_list F rho sg args (XRev err) sg1 ->
    exec_stmt F ys rho sg (SRevertErr er args) (ORev err) rho sg1
| S_RequireErrT : forall ys rho sg e er args sg1 vs sg2,
    eval_expr F rho sg e (XOk (VBool true)) sg1 ->
    eval_list F rho sg1 args (XOk vs) sg2 ->
    exec_stmt F ys rho sg (SRequireErr e er args) ONorm rho sg2
| S_RequireErrF : forall ys rho sg e er args sg1 vs sg2 ed,
    eval_expr F rho sg e (XOk (VBool false)) sg1 ->
    eval_list F rho sg1 args (XOk vs) sg2 ->
    find_error (c_errors (fr_contract F)) er = Some ed ->
    exec_stmt F ys rho sg (SRequireErr e er args)
      (ORev (RCustom (err_sig ed) (prof_args (ms_heap sg2) (er_params ed) vs))) rho sg2
| S_RequireErrRev1 : forall ys rho sg e er args err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    exec_stmt F ys rho sg (SRequireErr e er args) (ORev err) rho sg1
| S_RequireErrRev2 : forall ys rho sg e er args b sg1 err sg2,
    eval_expr F rho sg e (XOk (VBool b)) sg1 ->
    eval_list F rho sg1 args (XRev err) sg2 ->
    exec_stmt F ys rho sg (SRequireErr e er args) (ORev err) rho sg2
(** S-Mod: os argumentos são avaliados na entrada da instância
    [Modifiers: test_modifierArgsAtEntry] e ligados aos parâmetros; o corpo
    executa como um bloco, e um [return] nele encerra só a instância. *)
| S_Mod : forall ys rho sg ps args body vs sg1 rho1 o rho' sg',
    eval_list F rho sg args (XOk vs) sg1 ->
    bind_params rho ps vs = Some rho1 ->
    exec_stmts F ys rho1 sg1 body o rho' sg' ->
    exec_stmt F ys rho sg (SMod ps args body) (catch_ret o) (SMap.restrict rho' rho) sg'
| S_ModRev : forall ys rho sg ps args body err sg1,
    eval_list F rho sg args (XRev err) sg1 ->
    exec_stmt F ys rho sg (SMod ps args body) (ORev err) rho sg1
(** S-Placeholder: o restante da cadeia; um [return] nele volta para depois
    do [_] [Control: test_modifierReturn]. *)
| S_Place : forall ys rho sg ss o rho' sg',
    exec_stmts F ys rho sg ss o rho' sg' ->
    exec_stmt F ys rho sg (SPlace ss) (catch_ret o) (SMap.restrict rho' rho) sg'

with exec_stmts (F : frame)
  : list ident -> locals -> mstate -> list stmt -> outcome -> locals -> mstate -> Prop :=
| SS_Nil : forall ys rho sg,
    exec_stmts F ys rho sg [] ONorm rho sg
| SS_Seq : forall ys rho sg s ss rho1 sg1 o rho2 sg2,
    exec_stmt F ys rho sg s ONorm rho1 sg1 ->
    exec_stmts F ys rho1 sg1 ss o rho2 sg2 ->
    exec_stmts F ys rho sg (s :: ss) o rho2 sg2
| SS_Abrupt : forall ys rho sg s ss o rho1 sg1,
    exec_stmt F ys rho sg s o rho1 sg1 ->
    o <> ONorm ->
    exec_stmts F ys rho sg (s :: ss) o rho1 sg1.

Scheme eval_expr_mut := Induction for eval_expr Sort Prop
with eval_place_mut := Induction for eval_place Sort Prop
with eval_list_mut := Induction for eval_list Sort Prop
with call_fun_mut := Induction for call_fun Sort Prop
with exec_stmt_mut := Induction for exec_stmt Sort Prop
with exec_stmts_mut := Induction for exec_stmts Sort Prop.

(** ** Inicializadores e construtor

    Implantação, passos 3 e 4: inicializadores na ordem de declaração, como
    atribuições [s := e_s] com ambiente local vazio; depois o corpo do
    construtor (sem retornos). *)

Inductive exec_inits (F : frame) : mstate -> list var_decl -> xres unit -> mstate -> Prop :=
| I_Nil : forall sg,
    exec_inits F sg [] (XOk tt) sg
| I_Skip : forall sg vd vds r sg',
    vd_init vd = None ->
    exec_inits F sg vds r sg' ->
    exec_inits F sg (vd :: vds) r sg'
| I_Init : forall sg vd vds e v sg1 st2 r sg',
    vd_init vd = Some e ->
    eval_expr F SMap.empty sg e (XOk v) sg1 ->
    write_storage (ms_st sg1) (fr_this F) (vd_name vd) [] v = Some st2 ->
    exec_inits F (mkMS (ms_heap sg1) st2 (ms_log sg1)) vds r sg' ->
    exec_inits F sg (vd :: vds) r sg'
| I_InitRev : forall sg vd vds e err sg1,
    vd_init vd = Some e ->
    eval_expr F SMap.empty sg e (XRev err) sg1 ->
    exec_inits F sg (vd :: vds) (XRev err) sg1.

Inductive exec_ctor (F : frame) : mstate -> option ctor_decl -> list value
    -> xres unit -> mstate -> Prop :=
| C_None : forall sg,
    exec_ctor F sg None [] (XOk tt) sg
| C_Ok : forall sg cd vs rho0 o rho' sg',
    bind_params SMap.empty (cd_params cd) vs = Some rho0 ->
    exec_stmt F [] rho0 sg (SBlock (cd_body cd)) o rho' sg' ->
    (o = ONorm \/ o = ORet) ->
    exec_ctor F sg (Some cd) vs (XOk tt) sg'
| C_Rev : forall sg cd vs rho0 err rho' sg',
    bind_params SMap.empty (cd_params cd) vs = Some rho0 ->
    exec_stmt F [] rho0 sg (SBlock (cd_body cd)) (ORev err) rho' sg' ->
    exec_ctor F sg (Some cd) vs (XRev err) sg'.

(** ** Transações

    Chamada (regras M2–M4 a partir de uma EOA) e implantação. O valor [v] é
    transferido do remetente para o destino antes de o código rodar
    ([transfer], ADR 0017). Uma entrada não [payable] rejeita valor
    [Ether: test_nonPayableRejectsValue, test_ctorValueRejected]. Em todo
    revert, o estado final é o estado *anterior* à transação, inclusive os
    saldos [Ether: test_revertRefundsValue]. Cada transação começa com um heap
    vazio, que some no fim dela. Os argumentos são valores profundos,
    validados ([dvals_ok]) e alocados no heap ([alloc_args]); os retornos são
    lidos de volta ([prof_rets], ADR 0013). Os argumentos do construtor são
    alocados depois dos inicializadores: a ordem não é observável, porque
    endereços de memória não são. *)

Inductive exec_tx (P : program) : state -> tx -> tx_result -> state -> Prop :=
| Tx_CallInvalid : forall sg from to f args v b,
    call_valid sg from to v b = false ->
    exec_tx P sg (TxCall from to f args v b) TxInvalid sg
(** M2: destino sem código. *)
| Tx_NoCode : forall sg from to f args v b,
    call_valid sg from to v b = true ->
    has_code sg to = false ->
    exec_tx P sg (TxCall from to f args v b) (TxSuccess [] []) (transfer sg from to v)
(** M3: função [public]/[external]. *)
| Tx_Fun : forall sg from to f args v b acc cn C fd vs h0 rets sg',
    call_valid sg from to v b = true ->
    ZMap.get sg to = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    dispatch C f = Some (EntFun fd) ->
    payable_ok v (is_payable (fd_mut fd)) = true ->
    dvals_ok (fd_params fd) args = true ->
    alloc_args (fd_params fd) args empty_heap = (vs, h0) ->
    call_fun (mkFrame to C from v b) (mkMS h0 (transfer sg from to v) []) f vs (XOk rets) sg' ->
    exec_tx P sg (TxCall from to f args v b)
      (TxSuccess (prof_rets (ms_heap sg') (fd_rets fd) rets) (ms_log sg')) (ms_st sg')
| Tx_FunRev : forall sg from to f args v b acc cn C fd vs h0 err sg',
    call_valid sg from to v b = true ->
    ZMap.get sg to = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    dispatch C f = Some (EntFun fd) ->
    payable_ok v (is_payable (fd_mut fd)) = true ->
    dvals_ok (fd_params fd) args = true ->
    alloc_args (fd_params fd) args empty_heap = (vs, h0) ->
    call_fun (mkFrame to C from v b) (mkMS h0 (transfer sg from to v) []) f vs (XRev err) sg' ->
    exec_tx P sg (TxCall from to f args v b) (TxReverted err) sg
(** Argumentos que não decodificam para os tipos do chamado. *)
| Tx_FunBadArgs : forall sg from to f args v b acc cn C fd,
    call_valid sg from to v b = true ->
    ZMap.get sg to = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    dispatch C f = Some (EntFun fd) ->
    payable_ok v (is_payable (fd_mut fd)) = true ->
    dvals_ok (fd_params fd) args = false ->
    exec_tx P sg (TxCall from to f args v b) (TxReverted RNone) sg
(** Valor enviado a uma função que não é [payable]. *)
| Tx_NotPayable : forall sg from to f args v b acc cn C fd,
    call_valid sg from to v b = true ->
    ZMap.get sg to = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    dispatch C f = Some (EntFun fd) ->
    payable_ok v (is_payable (fd_mut fd)) = false ->
    exec_tx P sg (TxCall from to f args v b) (TxReverted RNone) sg
(** M4: getter ([getter_read]); um revert não altera o estado. *)
| Tx_Getter : forall sg from to f args v b acc cn C vd sv vs,
    call_valid sg from to v b = true ->
    ZMap.get sg to = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    dispatch C f = Some (EntGetter vd) ->
    (v =? 0) = true ->
    read_storage sg to (vd_name vd) [] = Some sv ->
    getter_read (vd_type vd) sv args = Some (XOk vs) ->
    exec_tx P sg (TxCall from to f args v b) (TxSuccess vs []) sg
| Tx_GetterRev : forall sg from to f args v b acc cn C vd sv err,
    call_valid sg from to v b = true ->
    ZMap.get sg to = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    dispatch C f = Some (EntGetter vd) ->
    (v =? 0) = true ->
    read_storage sg to (vd_name vd) [] = Some sv ->
    getter_read (vd_type vd) sv args = Some (XRev err) ->
    exec_tx P sg (TxCall from to f args v b) (TxReverted err) sg
(** Getters não são [payable] [Calls: test_value]. *)
| Tx_GetterValue : forall sg from to f args v b acc cn C vd,
    call_valid sg from to v b = true ->
    ZMap.get sg to = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    dispatch C f = Some (EntGetter vd) ->
    (v =? 0) = false ->
    exec_tx P sg (TxCall from to f args v b) (TxReverted RNone) sg
(** Sem entrada com esse nome (ainda não há [receive] nem [fallback]). *)
| Tx_NoEntry : forall sg from to f args v b acc cn C,
    call_valid sg from to v b = true ->
    ZMap.get sg to = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    dispatch C f = None ->
    exec_tx P sg (TxCall from to f args v b) (TxReverted RNone) sg
(** Implantação. *)
| Tx_DeployInvalid : forall sg from a c args v b,
    deploy_valid sg from a v b = false ->
    exec_tx P sg (TxDeploy from a c args v b) TxInvalid sg
| Tx_DeployUnknown : forall sg from a c args v b,
    deploy_valid sg from a v b = true ->
    find_contract P c = None ->
    exec_tx P sg (TxDeploy from a c args v b) TxInvalid sg
| Tx_DeployBadArgs : forall sg from a c args v b C,
    deploy_valid sg from a v b = true ->
    find_contract P c = Some C ->
    payable_ok v (ctor_payable C) = true ->
    dvals_ok (ctor_params C) args = false ->
    exec_tx P sg (TxDeploy from a c args v b) (TxReverted RNone) sg
| Tx_DeployNotPayable : forall sg from a c args v b C,
    deploy_valid sg from a v b = true ->
    find_contract P c = Some C ->
    payable_ok v (ctor_payable C) = false ->
    exec_tx P sg (TxDeploy from a c args v b) (TxReverted RNone) sg
| Tx_Deploy : forall sg from a c args v b C sg1 vs h1 sg2,
    deploy_valid sg from a v b = true ->
    find_contract P c = Some C ->
    payable_ok v (ctor_payable C) = true ->
    dvals_ok (ctor_params C) args = true ->
    exec_inits (mkFrame a C from v b)
      (mkMS empty_heap (new_account (transfer sg from a v) a C) [])
      (c_vars C) (XOk tt) sg1 ->
    alloc_args (ctor_params C) args (ms_heap sg1) = (vs, h1) ->
    exec_ctor (mkFrame a C from v b) (mkMS h1 (ms_st sg1) (ms_log sg1)) (c_ctor C) vs (XOk tt) sg2 ->
    exec_tx P sg (TxDeploy from a c args v b) (TxSuccess [] (ms_log sg2)) (set_code (ms_st sg2) a c)
| Tx_DeployInitRev : forall sg from a c args v b C err sg1,
    deploy_valid sg from a v b = true ->
    find_contract P c = Some C ->
    payable_ok v (ctor_payable C) = true ->
    dvals_ok (ctor_params C) args = true ->
    exec_inits (mkFrame a C from v b)
      (mkMS empty_heap (new_account (transfer sg from a v) a C) [])
      (c_vars C) (XRev err) sg1 ->
    exec_tx P sg (TxDeploy from a c args v b) (TxReverted err) sg
| Tx_DeployCtorRev : forall sg from a c args v b C sg1 vs h1 err sg2,
    deploy_valid sg from a v b = true ->
    find_contract P c = Some C ->
    payable_ok v (ctor_payable C) = true ->
    dvals_ok (ctor_params C) args = true ->
    exec_inits (mkFrame a C from v b)
      (mkMS empty_heap (new_account (transfer sg from a v) a C) [])
      (c_vars C) (XOk tt) sg1 ->
    alloc_args (ctor_params C) args (ms_heap sg1) = (vs, h1) ->
    exec_ctor (mkFrame a C from v b) (mkMS h1 (ms_st sg1) (ms_log sg1)) (c_ctor C) vs (XRev err) sg2 ->
    exec_tx P sg (TxDeploy from a c args v b) (TxReverted err) sg.
