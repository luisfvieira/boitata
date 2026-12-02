(** * Semantics — semântica relacional de passos grandes

    Transcrição das seções "Semântica de expressões", "Semântica de comandos",
    "Chamadas internas" e "Transações" da especificação. O esquema de
    propagação de revert da seção "Juízos" vira regras explícitas ([*_Rev*]):
    as premissas são avaliadas em ordem, e um revert interrompe a regra com o
    estado daquele ponto. O estado devolvido com um revert é descartado pela
    fronteira de atomicidade (a transação). O estado dos juízos de uma
    transação é [Σ = (h, σ)] ([mstate]): o heap, o estado global e o log da
    transação (ADR 0014).

    Juízos (com [F] o contexto do quadro, fixo numa chamada interna e
    trocado numa chamada externa, e o programa [P] como parâmetro):
    - [eval_expr F rho sg e r sg']     expressões, [r : xres value];
    - [eval_place F rho sg e r sg']    lugares, [r : xres place];
    - [eval_list F rho sg es r sg']    argumentos, da esquerda para a direita;
    - [call_fun F sg f vs r sg']       chamada interna (E-Call/F-Corpo);
    - [exec_stmt F ys rho sg s o rho' sg']  comandos, com [ys] os nomes dos
      retornos da função em execução (a continuação Ψ, sem modificadores);
    - [exec_stmts ...]                 sequências;
    - [ext_call F rho sg e0 f ps rs m ev args r sg']  chamada externa (E-Ext);
    - [msg_call m st lg r st' lg']     chamada de mensagem (M1–M5);
    - [exec_tx sg t res sg']         transações. *)

From Stdlib Require Import ZArith String List Bool.
From SolPbt Require Import Maps Syntax Values Keccak State.
Import ListNotations.
Local Open Scope Z_scope.

Section Sem.
(** O programa: fixo em todos os juízos; as chamadas externas buscam nele o
    código do destino. *)
Variable P : program.

Inductive eval_expr
  : frame -> locals -> mstate -> expr -> xres value -> mstate -> Prop :=
| E_Lit : forall F rho sg t v,
    eval_expr F rho sg (ELit t v) (XOk v) sg
| E_Env : forall F rho sg a,
    eval_expr F rho sg (EEnv a) (XOk (env_value F a)) sg
| E_Place : forall F rho sg e l sg' v,
    is_place e = true ->
    eval_place F rho sg e (XOk l) sg' ->
    load F rho sg' l = Some v ->
    eval_expr F rho sg e (XOk v) sg'
| E_PlaceRev : forall F rho sg e err sg',
    is_place e = true ->
    eval_place F rho sg e (XRev err) sg' ->
    eval_expr F rho sg e (XRev err) sg'
| E_Un : forall F rho sg op t m e v sg' r,
    eval_expr F rho sg e (XOk v) sg' ->
    eval_unop op t m v = Some r ->
    eval_expr F rho sg (EUn op t m e) r sg'
| E_UnRev : forall F rho sg op t m e err sg',
    eval_expr F rho sg e (XRev err) sg' ->
    eval_expr F rho sg (EUn op t m e) (XRev err) sg'
| E_Bin : forall F rho sg op t m e1 e2 v1 sg1 v2 sg2 r,
    eval_expr F rho sg e1 (XOk v1) sg1 ->
    eval_expr F rho sg1 e2 (XOk v2) sg2 ->
    eval_binop op t m v1 v2 = Some r ->
    eval_expr F rho sg (EBin op t m e1 e2) r sg2
| E_BinRev1 : forall F rho sg op t m e1 e2 err sg1,
    eval_expr F rho sg e1 (XRev err) sg1 ->
    eval_expr F rho sg (EBin op t m e1 e2) (XRev err) sg1
| E_BinRev2 : forall F rho sg op t m e1 e2 v1 sg1 err sg2,
    eval_expr F rho sg e1 (XOk v1) sg1 ->
    eval_expr F rho sg1 e2 (XRev err) sg2 ->
    eval_expr F rho sg (EBin op t m e1 e2) (XRev err) sg2
| E_Conv : forall F rho sg t1 t2 e v sg' r,
    eval_expr F rho sg e (XOk v) sg' ->
    eval_conv t1 t2 v = Some r ->
    eval_expr F rho sg (EConv t1 t2 e) r sg'
| E_ConvRev : forall F rho sg t1 t2 e err sg',
    eval_expr F rho sg e (XRev err) sg' ->
    eval_expr F rho sg (EConv t1 t2 e) (XRev err) sg'
| E_ByteAt : forall F rho sg m e1 e2 z sg1 i sg2,
    eval_expr F rho sg e1 (XOk (VInt z)) sg1 ->
    eval_expr F rho sg1 e2 (XOk (VInt i)) sg2 ->
    eval_expr F rho sg (EByteAt m e1 e2) (byte_at m z i) sg2
| E_ByteAtRev1 : forall F rho sg m e1 e2 err sg1,
    eval_expr F rho sg e1 (XRev err) sg1 ->
    eval_expr F rho sg (EByteAt m e1 e2) (XRev err) sg1
| E_ByteAtRev2 : forall F rho sg m e1 e2 z sg1 err sg2,
    eval_expr F rho sg e1 (XOk (VInt z)) sg1 ->
    eval_expr F rho sg1 e2 (XRev err) sg2 ->
    eval_expr F rho sg (EByteAt m e1 e2) (XRev err) sg2
| E_CondT : forall F rho sg e0 e1 e2 sg1 r sg2,
    eval_expr F rho sg e0 (XOk (VBool true)) sg1 ->
    eval_expr F rho sg1 e1 r sg2 ->
    eval_expr F rho sg (ECond e0 e1 e2) r sg2
| E_CondF : forall F rho sg e0 e1 e2 sg1 r sg2,
    eval_expr F rho sg e0 (XOk (VBool false)) sg1 ->
    eval_expr F rho sg1 e2 r sg2 ->
    eval_expr F rho sg (ECond e0 e1 e2) r sg2
| E_CondRev : forall F rho sg e0 e1 e2 err sg1,
    eval_expr F rho sg e0 (XRev err) sg1 ->
    eval_expr F rho sg (ECond e0 e1 e2) (XRev err) sg1
| E_AndF : forall F rho sg e1 e2 sg1,
    eval_expr F rho sg e1 (XOk (VBool false)) sg1 ->
    eval_expr F rho sg (EAnd e1 e2) (XOk (VBool false)) sg1
| E_AndT : forall F rho sg e1 e2 sg1 b sg2,
    eval_expr F rho sg e1 (XOk (VBool true)) sg1 ->
    eval_expr F rho sg1 e2 (XOk (VBool b)) sg2 ->
    eval_expr F rho sg (EAnd e1 e2) (XOk (VBool b)) sg2
| E_AndRev1 : forall F rho sg e1 e2 err sg1,
    eval_expr F rho sg e1 (XRev err) sg1 ->
    eval_expr F rho sg (EAnd e1 e2) (XRev err) sg1
| E_AndRev2 : forall F rho sg e1 e2 sg1 err sg2,
    eval_expr F rho sg e1 (XOk (VBool true)) sg1 ->
    eval_expr F rho sg1 e2 (XRev err) sg2 ->
    eval_expr F rho sg (EAnd e1 e2) (XRev err) sg2
| E_OrT : forall F rho sg e1 e2 sg1,
    eval_expr F rho sg e1 (XOk (VBool true)) sg1 ->
    eval_expr F rho sg (EOr e1 e2) (XOk (VBool true)) sg1
| E_OrF : forall F rho sg e1 e2 sg1 b sg2,
    eval_expr F rho sg e1 (XOk (VBool false)) sg1 ->
    eval_expr F rho sg1 e2 (XOk (VBool b)) sg2 ->
    eval_expr F rho sg (EOr e1 e2) (XOk (VBool b)) sg2
| E_OrRev1 : forall F rho sg e1 e2 err sg1,
    eval_expr F rho sg e1 (XRev err) sg1 ->
    eval_expr F rho sg (EOr e1 e2) (XRev err) sg1
| E_OrRev2 : forall F rho sg e1 e2 sg1 err sg2,
    eval_expr F rho sg e1 (XOk (VBool false)) sg1 ->
    eval_expr F rho sg1 e2 (XRev err) sg2 ->
    eval_expr F rho sg (EOr e1 e2) (XRev err) sg2
| E_Length : forall F rho sg e s ks sg1 sv n,
    eval_expr F rho sg e (XOk (VPtr s ks)) sg1 ->
    read_storage (ms_st sg1) (fr_this F) s ks = Some sv ->
    sv_length sv = Some n ->
    eval_expr F rho sg (ELength e) (XOk (VInt n)) sg1
| E_LengthM : forall F rho sg e r sg1 n,
    eval_expr F rho sg e (XOk (VRef r)) sg1 ->
    h_length (ms_heap sg1) r = Some n ->
    eval_expr F rho sg (ELength e) (XOk (VInt n)) sg1
| E_LengthRev : forall F rho sg e err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    eval_expr F rho sg (ELength e) (XRev err) sg1
| E_Call : forall F rho sg f args vs sg1 v sg2,
    eval_list F rho sg args (XOk vs) sg1 ->
    call_fun F sg1 f vs (XOk [v]) sg2 ->
    eval_expr F rho sg (ECall f args) (XOk v) sg2
| E_CallRev : forall F rho sg f args vs sg1 err sg2,
    eval_list F rho sg args (XOk vs) sg1 ->
    call_fun F sg1 f vs (XRev err) sg2 ->
    eval_expr F rho sg (ECall f args) (XRev err) sg2
| E_CallArgsRev : forall F rho sg f args err sg1,
    eval_list F rho sg args (XRev err) sg1 ->
    eval_expr F rho sg (ECall f args) (XRev err) sg1
(** [passa] de storage para memória: cópia profunda ([test_copies]). *)
| E_ToMem : forall F rho sg t e s ks sg1 sv v h',
    eval_expr F rho sg e (XOk (VPtr s ks)) sg1 ->
    read_storage (ms_st sg1) (fr_this F) s ks = Some sv ->
    alloc_sv t sv (ms_heap sg1) = Some (v, h') ->
    eval_expr F rho sg (EToMem t e) (XOk v) (mkMS h' (ms_st sg1) (ms_log sg1))
| E_ToMemRev : forall F rho sg t e err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    eval_expr F rho sg (EToMem t e) (XRev err) sg1
(** E-Struct: os argumentos (já com as cópias explícitas) da esquerda para a
    direita, depois um objeto novo. *)
| E_Struct : forall F rho sg t args vs sg1 r h',
    eval_list F rho sg args (XOk vs) sg1 ->
    h_alloc (HObj t vs) (ms_heap sg1) = (r, h') ->
    eval_expr F rho sg (EStruct t args) (XOk (VRef r)) (mkMS h' (ms_st sg1) (ms_log sg1))
| E_StructRev : forall F rho sg t args err sg1,
    eval_list F rho sg args (XRev err) sg1 ->
    eval_expr F rho sg (EStruct t args) (XRev err) sg1
(** E-New: [Panic(0x41)] a partir de [2^64] elementos. *)
| E_New : forall F rho sg t e n sg1 v h',
    eval_expr F rho sg e (XOk (VInt n)) sg1 ->
    alloc_ok n = true ->
    alloc_new t n (ms_heap sg1) = (v, h') ->
    eval_expr F rho sg (ENew t e) (XOk v) (mkMS h' (ms_st sg1) (ms_log sg1))
| E_NewBig : forall F rho sg t e n sg1,
    eval_expr F rho sg e (XOk (VInt n)) sg1 ->
    alloc_ok n = false ->
    eval_expr F rho sg (ENew t e) (XRev (RPanic panic_alloc)) sg1
| E_NewRev : forall F rho sg t e err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    eval_expr F rho sg (ENew t e) (XRev err) sg1
(** [e.balance]: o saldo corrente da conta [e] [Ether: test_balanceOfAddress];
    o do próprio contrato já inclui o valor da transação
    [Ether: test_payableValue]. *)
| E_Balance : forall F rho sg e a sg1,
    eval_expr F rho sg e (XOk (VInt a)) sg1 ->
    eval_expr F rho sg (EBalance e) (XOk (VInt (balance_of (ms_st sg1) a))) sg1
| E_BalanceRev : forall F rho sg e err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    eval_expr F rho sg (EBalance e) (XRev err) sg1
(** E-Ext: a chamada externa com um retorno. *)
| E_Ext : forall F rho sg e0 f ps rs m ev args v sg1,
    ext_call F rho sg e0 f ps rs m ev args (COk [v]) sg1 ->
    eval_expr F rho sg (EExt e0 f ps rs m ev args) (XOk v) sg1
| E_ExtRev : forall F rho sg e0 f ps rs m ev args r err sg1,
    ext_call F rho sg e0 f ps rs m ev args r sg1 ->
    cres_err r = Some err ->
    eval_expr F rho sg (EExt e0 f ps rs m ev args) (XRev err) sg1
(** E-Keccak (ADR 0026): os argumentos da esquerda para a direita, depois o
    hash da codificação deles [Keccak: test_keccakValues]. *)
| E_Keccak : forall F rho sg p ts args vs sg1,
    eval_list F rho sg args (XOk vs) sg1 ->
    eval_expr F rho sg (EKeccak p ts args) (XOk (VInt (keccak_abi p ts vs))) sg1
| E_KeccakRev : forall F rho sg p ts args err sg1,
    eval_list F rho sg args (XRev err) sg1 ->
    eval_expr F rho sg (EKeccak p ts args) (XRev err) sg1

with eval_place
  : frame -> locals -> mstate -> expr -> xres place -> mstate -> Prop :=
| L_Var : forall F rho sg x,
    eval_place F rho sg (EVar x) (XOk (PVar x)) sg
| L_State : forall F rho sg s,
    eval_place F rho sg (EState s) (XOk (PSt s [])) sg
| L_Map : forall F rho sg e1 e2 s ks sg1 v sg2 k,
    eval_expr F rho sg e1 (XOk (VPtr s ks)) sg1 ->
    eval_expr F rho sg1 e2 (XOk v) sg2 ->
    key_of v = Some k ->
    eval_place F rho sg (EIndex e1 e2) (XOk (PSt s (ks ++ [SelKey k]))) sg2
| L_MapRev1 : forall F rho sg e1 e2 err sg1,
    eval_expr F rho sg e1 (XRev err) sg1 ->
    eval_place F rho sg (EIndex e1 e2) (XRev err) sg1
| L_MapRev2 : forall F rho sg e1 e2 s ks sg1 err sg2,
    eval_expr F rho sg e1 (XOk (VPtr s ks)) sg1 ->
    eval_expr F rho sg1 e2 (XRev err) sg2 ->
    eval_place F rho sg (EIndex e1 e2) (XRev err) sg2

(** L-CampoS e L-IdxS: o índice é verificado contra o comprimento no momento
    em que o caminho é criado. *)
| L_Field : forall F rho sg e i s ks sg1,
    eval_expr F rho sg e (XOk (VPtr s ks)) sg1 ->
    eval_place F rho sg (EField e i) (XOk (PSt s (ks ++ [SelField i]))) sg1
| L_FieldM : forall F rho sg e i r sg1,
    eval_expr F rho sg e (XOk (VRef r)) sg1 ->
    eval_place F rho sg (EField e i) (XOk (PMem r (Z.of_nat i))) sg1
| L_FieldRev : forall F rho sg e i err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    eval_place F rho sg (EField e i) (XRev err) sg1
| L_Idx : forall F rho sg e1 e2 s ks sg1 i sg2 sv n,
    eval_expr F rho sg e1 (XOk (VPtr s ks)) sg1 ->
    eval_expr F rho sg1 e2 (XOk (VInt i)) sg2 ->
    read_storage (ms_st sg2) (fr_this F) s ks = Some sv ->
    sv_length sv = Some n ->
    (0 <=? i) && (i <? n) = true ->
    eval_place F rho sg (EArrIdx e1 e2) (XOk (PSt s (ks ++ [SelIdx i]))) sg2
| L_IdxOut : forall F rho sg e1 e2 s ks sg1 i sg2 sv n,
    eval_expr F rho sg e1 (XOk (VPtr s ks)) sg1 ->
    eval_expr F rho sg1 e2 (XOk (VInt i)) sg2 ->
    read_storage (ms_st sg2) (fr_this F) s ks = Some sv ->
    sv_length sv = Some n ->
    (0 <=? i) && (i <? n) = false ->
    eval_place F rho sg (EArrIdx e1 e2) (XRev (RPanic panic_index)) sg2
| L_IdxRev1 : forall F rho sg e1 e2 err sg1,
    eval_expr F rho sg e1 (XRev err) sg1 ->
    eval_place F rho sg (EArrIdx e1 e2) (XRev err) sg1
| L_IdxRev2 : forall F rho sg e1 e2 s ks sg1 err sg2,
    eval_expr F rho sg e1 (XOk (VPtr s ks)) sg1 ->
    eval_expr F rho sg1 e2 (XRev err) sg2 ->
    eval_place F rho sg (EArrIdx e1 e2) (XRev err) sg2
(** L-IdxM: o índice é verificado contra o comprimento do objeto. *)
| L_IdxM : forall F rho sg e1 e2 r sg1 i sg2 n,
    eval_expr F rho sg e1 (XOk (VRef r)) sg1 ->
    eval_expr F rho sg1 e2 (XOk (VInt i)) sg2 ->
    h_length (ms_heap sg2) r = Some n ->
    (0 <=? i) && (i <? n) = true ->
    eval_place F rho sg (EArrIdx e1 e2) (XOk (PMem r i)) sg2
| L_IdxMOut : forall F rho sg e1 e2 r sg1 i sg2 n,
    eval_expr F rho sg e1 (XOk (VRef r)) sg1 ->
    eval_expr F rho sg1 e2 (XOk (VInt i)) sg2 ->
    h_length (ms_heap sg2) r = Some n ->
    (0 <=? i) && (i <? n) = false ->
    eval_place F rho sg (EArrIdx e1 e2) (XRev (RPanic panic_index)) sg2
| L_IdxMRev2 : forall F rho sg e1 e2 r sg1 err sg2,
    eval_expr F rho sg e1 (XOk (VRef r)) sg1 ->
    eval_expr F rho sg1 e2 (XRev err) sg2 ->
    eval_place F rho sg (EArrIdx e1 e2) (XRev err) sg2
with eval_list
  : frame -> locals -> mstate -> list expr -> xres (list value) -> mstate -> Prop :=
| EL_Nil : forall F rho sg,
    eval_list F rho sg [] (XOk []) sg
| EL_Cons : forall F rho sg e es v sg1 vs sg2,
    eval_expr F rho sg e (XOk v) sg1 ->
    eval_list F rho sg1 es (XOk vs) sg2 ->
    eval_list F rho sg (e :: es) (XOk (v :: vs)) sg2
| EL_ConsRev1 : forall F rho sg e es err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    eval_list F rho sg (e :: es) (XRev err) sg1
| EL_ConsRev2 : forall F rho sg e es v sg1 err sg2,
    eval_expr F rho sg e (XOk v) sg1 ->
    eval_list F rho sg1 es (XRev err) sg2 ->
    eval_list F rho sg (e :: es) (XRev err) sg2

(** E-Call e F-Corpo: ambiente novo com parâmetros e retornos zerados (os
    retornos em memória são objetos novos); o corpo termina com [norm] ou
    [ret]; o resultado são os retornos. O heap é o do chamador. *)
with call_fun
  : frame -> mstate -> ident -> list value -> xres (list value) -> mstate -> Prop :=
| Call_Ok : forall F sg f vs fd rho0 h0 o rhof sg' rets,
    find_fun (c_funs (fr_contract F)) f = Some fd ->
    init_locals (fd_params fd) (fd_rets fd) vs (ms_heap sg) = Some (rho0, h0) ->
    exec_stmt F (map fst (fd_rets fd)) rho0 (mkMS h0 (ms_st sg) (ms_log sg)) (SBlock (fd_body fd)) o rhof sg' ->
    (o = ONorm \/ o = ORet) ->
    get_rets rhof (fd_rets fd) = Some rets ->
    call_fun F sg f vs (XOk rets) sg'
| Call_Rev : forall F sg f vs fd rho0 h0 err rhof sg',
    find_fun (c_funs (fr_contract F)) f = Some fd ->
    init_locals (fd_params fd) (fd_rets fd) vs (ms_heap sg) = Some (rho0, h0) ->
    exec_stmt F (map fst (fd_rets fd)) rho0 (mkMS h0 (ms_st sg) (ms_log sg)) (SBlock (fd_body fd)) (ORev err) rhof sg' ->
    call_fun F sg f vs (XRev err) sg'

with exec_stmt
  : frame -> list ident -> locals -> mstate -> stmt -> outcome -> locals -> mstate -> Prop :=
| S_Decl : forall F ys rho sg t x e v sg1,
    eval_expr F rho sg e (XOk v) sg1 ->
    exec_stmt F ys rho sg (SDecl t x (Some e)) ONorm (SMap.set rho x v) sg1
| S_DeclRev : forall F ys rho sg t x e err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    exec_stmt F ys rho sg (SDecl t x (Some e)) (ORev err) rho sg1
| S_Decl0 : forall F ys rho sg t x v h',
    local_zero t (ms_heap sg) = (v, h') ->
    exec_stmt F ys rho sg (SDecl t x None) ONorm (SMap.set rho x v) (mkMS h' (ms_st sg) (ms_log sg))
| S_Assign : forall F ys rho sg lv e v sg1 l sg2 rho' sg3,
    eval_expr F rho sg e (XOk v) sg1 ->
    eval_place F rho sg1 lv (XOk l) sg2 ->
    static_block F l = false ->
    store F rho sg2 l v = Some (rho', sg3) ->
    exec_stmt F ys rho sg (SAssign lv e) ONorm rho' sg3
(** Escrita em storage em modo estático: revert sem dados no quadro corrente
    [Calls: test_staticCall, test_staticWrites]. *)
| S_AssignStatic : forall F ys rho sg lv e v sg1 l sg2,
    eval_expr F rho sg e (XOk v) sg1 ->
    eval_place F rho sg1 lv (XOk l) sg2 ->
    static_block F l = true ->
    exec_stmt F ys rho sg (SAssign lv e) (ORev RNone) rho sg2
| S_AssignRev1 : forall F ys rho sg lv e err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    exec_stmt F ys rho sg (SAssign lv e) (ORev err) rho sg1
| S_AssignRev2 : forall F ys rho sg lv e v sg1 err sg2,
    eval_expr F rho sg e (XOk v) sg1 ->
    eval_place F rho sg1 lv (XRev err) sg2 ->
    exec_stmt F ys rho sg (SAssign lv e) (ORev err) rho sg2
(** [lv op= e] (ADR 0027): [e] primeiro, depois o lugar [lv] (uma vez), a
    leitura dele, a operação e a gravação. Os dois geradores do solc avaliam
    nessa ordem, então uma falha em [e] vem antes de uma falha no lugar
    [Compound: test_rhsBeforePlace, test_placeOnce]. *)
| S_OpAssign : forall F ys rho sg op t m lv e v2 sg1 l sg2 v1 v rho' sg3,
    eval_expr F rho sg e (XOk v2) sg1 ->
    eval_place F rho sg1 lv (XOk l) sg2 ->
    load F rho sg2 l = Some v1 ->
    eval_binop op t m v1 v2 = Some (XOk v) ->
    static_block F l = false ->
    store F rho sg2 l v = Some (rho', sg3) ->
    exec_stmt F ys rho sg (SOpAssign op t m lv e) ONorm rho' sg3
| S_OpAssignStatic : forall F ys rho sg op t m lv e v2 sg1 l sg2 v1 v,
    eval_expr F rho sg e (XOk v2) sg1 ->
    eval_place F rho sg1 lv (XOk l) sg2 ->
    load F rho sg2 l = Some v1 ->
    eval_binop op t m v1 v2 = Some (XOk v) ->
    static_block F l = true ->
    exec_stmt F ys rho sg (SOpAssign op t m lv e) (ORev RNone) rho sg2
| S_OpAssignOp : forall F ys rho sg op t m lv e v2 sg1 l sg2 v1 err,
    eval_expr F rho sg e (XOk v2) sg1 ->
    eval_place F rho sg1 lv (XOk l) sg2 ->
    load F rho sg2 l = Some v1 ->
    eval_binop op t m v1 v2 = Some (XRev err) ->
    exec_stmt F ys rho sg (SOpAssign op t m lv e) (ORev err) rho sg2
| S_OpAssignRev1 : forall F ys rho sg op t m lv e err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    exec_stmt F ys rho sg (SOpAssign op t m lv e) (ORev err) rho sg1
| S_OpAssignRev2 : forall F ys rho sg op t m lv e v2 sg1 err sg2,
    eval_expr F rho sg e (XOk v2) sg1 ->
    eval_place F rho sg1 lv (XRev err) sg2 ->
    exec_stmt F ys rho sg (SOpAssign op t m lv e) (ORev err) rho sg2
(** A chamada como comando liga os retornos às locais novas de [xs]
    (F13b, ADR 0032). *)
| S_Call : forall F ys rho sg f args xs vs sg1 rets sg2,
    eval_list F rho sg args (XOk vs) sg1 ->
    call_fun F sg1 f vs (XOk rets) sg2 ->
    exec_stmt F ys rho sg (SCall f args xs) ONorm (bind_opt rho xs rets) sg2
| S_CallRev : forall F ys rho sg f args xs vs sg1 err sg2,
    eval_list F rho sg args (XOk vs) sg1 ->
    call_fun F sg1 f vs (XRev err) sg2 ->
    exec_stmt F ys rho sg (SCall f args xs) (ORev err) rho sg2
| S_CallArgsRev : forall F ys rho sg f args xs err sg1,
    eval_list F rho sg args (XRev err) sg1 ->
    exec_stmt F ys rho sg (SCall f args xs) (ORev err) rho sg1
| S_Block : forall F ys rho sg ss o rho' sg',
    exec_stmts F ys rho sg ss o rho' sg' ->
    exec_stmt F ys rho sg (SBlock ss) o (SMap.restrict rho' rho) sg'
| S_Unchecked : forall F ys rho sg ss o rho' sg',
    exec_stmts F ys rho sg ss o rho' sg' ->
    exec_stmt F ys rho sg (SUnchecked ss) o (SMap.restrict rho' rho) sg'
| S_If : forall F ys rho sg e s1 s2 b sg1 o rho' sg',
    eval_expr F rho sg e (XOk (VBool b)) sg1 ->
    exec_stmt F ys rho sg1 (if b then s1 else s2) o rho' sg' ->
    exec_stmt F ys rho sg (SIf e s1 s2) o rho' sg'
| S_IfRev : forall F ys rho sg e s1 s2 err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    exec_stmt F ys rho sg (SIf e s1 s2) (ORev err) rho sg1
| S_WhileF : forall F ys rho sg e s sg1,
    eval_expr F rho sg e (XOk (VBool false)) sg1 ->
    exec_stmt F ys rho sg (SWhile e s) ONorm rho sg1
| S_WhileT : forall F ys rho sg e s sg1 o rho1 sg2 o' rho' sg',
    eval_expr F rho sg e (XOk (VBool true)) sg1 ->
    exec_stmt F ys rho sg1 s o rho1 sg2 ->
    (o = ONorm \/ o = OCont) ->
    exec_stmt F ys rho1 sg2 (SWhile e s) o' rho' sg' ->
    exec_stmt F ys rho sg (SWhile e s) o' rho' sg'
| S_WhileExit : forall F ys rho sg e s sg1 o rho' sg' o',
    eval_expr F rho sg e (XOk (VBool true)) sg1 ->
    exec_stmt F ys rho sg1 s o rho' sg' ->
    loop_exit o = Some o' ->
    exec_stmt F ys rho sg (SWhile e s) o' rho' sg'
| S_WhileRev : forall F ys rho sg e s err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    exec_stmt F ys rho sg (SWhile e s) (ORev err) rho sg1
| S_Break : forall F ys rho sg,
    exec_stmt F ys rho sg SBreak OBrk rho sg
| S_Continue : forall F ys rho sg,
    exec_stmt F ys rho sg SContinue OCont rho sg
| S_Return0 : forall F ys rho sg,
    exec_stmt F ys rho sg (SReturn None) ORet rho sg
| S_Return : forall F y rho sg e v sg1,
    eval_expr F rho sg e (XOk v) sg1 ->
    exec_stmt F [y] rho sg (SReturn (Some e)) ORet (SMap.set rho y v) sg1
| S_ReturnRev : forall F ys rho sg e err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    exec_stmt F ys rho sg (SReturn (Some e)) (ORev err) rho sg1
(** S-Req: a mensagem é avaliada mesmo quando a condição é verdadeira
    ([test_requireEvaluatesArguments]). *)
| S_RequireT : forall F ys rho sg e m sg1 vs sg2 err,
    eval_expr F rho sg e (XOk (VBool true)) sg1 ->
    eval_list F rho sg1 (msg_args m) (XOk vs) sg2 ->
    msg_data vs = Some err ->
    exec_stmt F ys rho sg (SRequire e m) ONorm rho sg2
| S_RequireF : forall F ys rho sg e m sg1 vs sg2 err,
    eval_expr F rho sg e (XOk (VBool false)) sg1 ->
    eval_list F rho sg1 (msg_args m) (XOk vs) sg2 ->
    msg_data vs = Some err ->
    exec_stmt F ys rho sg (SRequire e m) (ORev err) rho sg2
| S_RequireMsgRev : forall F ys rho sg e m b sg1 err sg2,
    eval_expr F rho sg e (XOk (VBool b)) sg1 ->
    eval_list F rho sg1 (msg_args m) (XRev err) sg2 ->
    exec_stmt F ys rho sg (SRequire e m) (ORev err) rho sg2
| S_RequireRev : forall F ys rho sg e m err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    exec_stmt F ys rho sg (SRequire e m) (ORev err) rho sg1
| S_Revert : forall F ys rho sg m vs sg1 err,
    eval_list F rho sg (msg_args m) (XOk vs) sg1 ->
    msg_data vs = Some err ->
    exec_stmt F ys rho sg (SRevert m) (ORev err) rho sg1
| S_RevertMsgRev : forall F ys rho sg m err sg1,
    eval_list F rho sg (msg_args m) (XRev err) sg1 ->
    exec_stmt F ys rho sg (SRevert m) (ORev err) rho sg1
| S_AssertT : forall F ys rho sg e sg1,
    eval_expr F rho sg e (XOk (VBool true)) sg1 ->
    exec_stmt F ys rho sg (SAssert e) ONorm rho sg1
| S_AssertF : forall F ys rho sg e sg1,
    eval_expr F rho sg e (XOk (VBool false)) sg1 ->
    exec_stmt F ys rho sg (SAssert e) (ORev (RPanic panic_assert)) rho sg1
| S_AssertRev : forall F ys rho sg e err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    exec_stmt F ys rho sg (SAssert e) (ORev err) rho sg1

(** S-Del: [apaga]. *)
| S_Delete : forall F ys rho sg lv l sg1 rho' sg2,
    eval_place F rho sg lv (XOk l) sg1 ->
    static_block F l = false ->
    delete F rho sg1 l = Some (rho', sg2) ->
    exec_stmt F ys rho sg (SDelete lv) ONorm rho' sg2
| S_DeleteStatic : forall F ys rho sg lv l sg1,
    eval_place F rho sg lv (XOk l) sg1 ->
    static_block F l = true ->
    exec_stmt F ys rho sg (SDelete lv) (ORev RNone) rho sg1
| S_DeleteRev : forall F ys rho sg lv err sg1,
    eval_place F rho sg lv (XRev err) sg1 ->
    exec_stmt F ys rho sg (SDelete lv) (ORev err) rho sg1
(** S-Push: o array é avaliado como expressão (vale o seu caminho), depois o
    valor; um valor de tipo referência é copiado do storage. *)
| S_Push0 : forall F ys rho sg lv s ks sg1 sv sv' st2,
    eval_expr F rho sg lv (XOk (VPtr s ks)) sg1 ->
    read_storage (ms_st sg1) (fr_this F) s ks = Some sv ->
    push_sv None sv = Some (Some sv') ->
    fr_static F = false ->
    update_storage (ms_st sg1) (fr_this F) s ks (fun _ => Some sv') = Some st2 ->
    exec_stmt F ys rho sg (SPush lv None) ONorm rho (mkMS (ms_heap sg1) st2 (ms_log sg1))
(** Em modo estático, a escrita falha depois das verificações de [push] e
    [pop] [Calls: test_staticWrites]. *)
| S_Push0Static : forall F ys rho sg lv s ks sg1 sv sv',
    eval_expr F rho sg lv (XOk (VPtr s ks)) sg1 ->
    read_storage (ms_st sg1) (fr_this F) s ks = Some sv ->
    push_sv None sv = Some (Some sv') ->
    fr_static F = true ->
    exec_stmt F ys rho sg (SPush lv None) (ORev RNone) rho sg1
| S_Push0Full : forall F ys rho sg lv s ks sg1 sv,
    eval_expr F rho sg lv (XOk (VPtr s ks)) sg1 ->
    read_storage (ms_st sg1) (fr_this F) s ks = Some sv ->
    push_sv None sv = Some None ->
    exec_stmt F ys rho sg (SPush lv None) (ORev (RPanic panic_alloc)) rho sg1
| S_Push : forall F ys rho sg lv e s ks sg1 v sg2 y sv sv' st3,
    eval_expr F rho sg lv (XOk (VPtr s ks)) sg1 ->
    eval_expr F rho sg1 e (XOk v) sg2 ->
    src_sval F sg2 v = Some y ->
    read_storage (ms_st sg2) (fr_this F) s ks = Some sv ->
    push_sv (Some y) sv = Some (Some sv') ->
    fr_static F = false ->
    update_storage (ms_st sg2) (fr_this F) s ks (fun _ => Some sv') = Some st3 ->
    exec_stmt F ys rho sg (SPush lv (Some e)) ONorm rho (mkMS (ms_heap sg2) st3 (ms_log sg2))
| S_PushStatic : forall F ys rho sg lv e s ks sg1 v sg2 y sv sv',
    eval_expr F rho sg lv (XOk (VPtr s ks)) sg1 ->
    eval_expr F rho sg1 e (XOk v) sg2 ->
    src_sval F sg2 v = Some y ->
    read_storage (ms_st sg2) (fr_this F) s ks = Some sv ->
    push_sv (Some y) sv = Some (Some sv') ->
    fr_static F = true ->
    exec_stmt F ys rho sg (SPush lv (Some e)) (ORev RNone) rho sg2
| S_PushFull : forall F ys rho sg lv e s ks sg1 v sg2 y sv,
    eval_expr F rho sg lv (XOk (VPtr s ks)) sg1 ->
    eval_expr F rho sg1 e (XOk v) sg2 ->
    src_sval F sg2 v = Some y ->
    read_storage (ms_st sg2) (fr_this F) s ks = Some sv ->
    push_sv (Some y) sv = Some None ->
    exec_stmt F ys rho sg (SPush lv (Some e)) (ORev (RPanic panic_alloc)) rho sg2
| S_PushRev1 : forall F ys rho sg lv oe err sg1,
    eval_expr F rho sg lv (XRev err) sg1 ->
    exec_stmt F ys rho sg (SPush lv oe) (ORev err) rho sg1
| S_PushRev2 : forall F ys rho sg lv e s ks sg1 err sg2,
    eval_expr F rho sg lv (XOk (VPtr s ks)) sg1 ->
    eval_expr F rho sg1 e (XRev err) sg2 ->
    exec_stmt F ys rho sg (SPush lv (Some e)) (ORev err) rho sg2
(** S-Pop: [Panic(0x31)] num array vazio. *)
| S_Pop : forall F ys rho sg lv s ks sg1 sv sv' st2,
    eval_expr F rho sg lv (XOk (VPtr s ks)) sg1 ->
    read_storage (ms_st sg1) (fr_this F) s ks = Some sv ->
    pop_sv sv = Some (Some sv') ->
    fr_static F = false ->
    update_storage (ms_st sg1) (fr_this F) s ks (fun _ => Some sv') = Some st2 ->
    exec_stmt F ys rho sg (SPop lv) ONorm rho (mkMS (ms_heap sg1) st2 (ms_log sg1))
| S_PopStatic : forall F ys rho sg lv s ks sg1 sv sv',
    eval_expr F rho sg lv (XOk (VPtr s ks)) sg1 ->
    read_storage (ms_st sg1) (fr_this F) s ks = Some sv ->
    pop_sv sv = Some (Some sv') ->
    fr_static F = true ->
    exec_stmt F ys rho sg (SPop lv) (ORev RNone) rho sg1
| S_PopEmpty : forall F ys rho sg lv s ks sg1 sv,
    eval_expr F rho sg lv (XOk (VPtr s ks)) sg1 ->
    read_storage (ms_st sg1) (fr_this F) s ks = Some sv ->
    pop_sv sv = Some None ->
    exec_stmt F ys rho sg (SPop lv) (ORev (RPanic panic_pop)) rho sg1
| S_PopRev : forall F ys rho sg lv err sg1,
    eval_expr F rho sg lv (XRev err) sg1 ->
    exec_stmt F ys rho sg (SPop lv) (ORev err) rho sg1
(** S-Emit: os argumentos são avaliados e tomados como valores profundos no
    fim; o evento vai para o fim do log (ADR 0014). *)
| S_Emit : forall F ys rho sg ev args vs sg1 ed,
    eval_list F rho sg args (XOk vs) sg1 ->
    find_event (c_events (fr_contract F)) ev = Some ed ->
    fr_static F = false ->
    exec_stmt F ys rho sg (SEmit ev args) ONorm rho
      (emit_log sg1 (fr_this F) ev (prof_args (ms_heap sg1) (map fst (ev_params ed)) vs))
(** Evento em modo estático [Calls: test_staticEmitAndPay]. *)
| S_EmitStatic : forall F ys rho sg ev args vs sg1 ed,
    eval_list F rho sg args (XOk vs) sg1 ->
    find_event (c_events (fr_contract F)) ev = Some ed ->
    fr_static F = true ->
    exec_stmt F ys rho sg (SEmit ev args) (ORev RNone) rho sg1
| S_EmitRev : forall F ys rho sg ev args err sg1,
    eval_list F rho sg args (XRev err) sg1 ->
    exec_stmt F ys rho sg (SEmit ev args) (ORev err) rho sg1
(** S-Rev e S-Req com erro customizado: [Custom(sig, d⃗)]. Em [require], os
    argumentos são avaliados mesmo com a condição verdadeira
    ([test_requireEvaluatesArguments]). *)
| S_RevertErr : forall F ys rho sg er args vs sg1 ed,
    eval_list F rho sg args (XOk vs) sg1 ->
    find_error (c_errors (fr_contract F)) er = Some ed ->
    exec_stmt F ys rho sg (SRevertErr er args)
      (ORev (RCustom (err_sig ed) (prof_args (ms_heap sg1) (er_params ed) vs))) rho sg1
| S_RevertErrRev : forall F ys rho sg er args err sg1,
    eval_list F rho sg args (XRev err) sg1 ->
    exec_stmt F ys rho sg (SRevertErr er args) (ORev err) rho sg1
| S_RequireErrT : forall F ys rho sg e er args sg1 vs sg2,
    eval_expr F rho sg e (XOk (VBool true)) sg1 ->
    eval_list F rho sg1 args (XOk vs) sg2 ->
    exec_stmt F ys rho sg (SRequireErr e er args) ONorm rho sg2
| S_RequireErrF : forall F ys rho sg e er args sg1 vs sg2 ed,
    eval_expr F rho sg e (XOk (VBool false)) sg1 ->
    eval_list F rho sg1 args (XOk vs) sg2 ->
    find_error (c_errors (fr_contract F)) er = Some ed ->
    exec_stmt F ys rho sg (SRequireErr e er args)
      (ORev (RCustom (err_sig ed) (prof_args (ms_heap sg2) (er_params ed) vs))) rho sg2
| S_RequireErrRev1 : forall F ys rho sg e er args err sg1,
    eval_expr F rho sg e (XRev err) sg1 ->
    exec_stmt F ys rho sg (SRequireErr e er args) (ORev err) rho sg1
| S_RequireErrRev2 : forall F ys rho sg e er args b sg1 err sg2,
    eval_expr F rho sg e (XOk (VBool b)) sg1 ->
    eval_list F rho sg1 args (XRev err) sg2 ->
    exec_stmt F ys rho sg (SRequireErr e er args) (ORev err) rho sg2
(** S-Mod: os argumentos são avaliados na entrada da instância
    [Modifiers: test_modifierArgsAtEntry] e ligados aos parâmetros; o corpo
    executa como um bloco, e um [return] nele encerra só a instância. *)
| S_Mod : forall F ys rho sg ps args body vs sg1 rho1 o rho' sg',
    eval_list F rho sg args (XOk vs) sg1 ->
    bind_params rho ps vs = Some rho1 ->
    exec_stmts F ys rho1 sg1 body o rho' sg' ->
    exec_stmt F ys rho sg (SMod ps args body) (catch_ret o) (SMap.restrict rho' rho) sg'
| S_ModRev : forall F ys rho sg ps args body err sg1,
    eval_list F rho sg args (XRev err) sg1 ->
    exec_stmt F ys rho sg (SMod ps args body) (ORev err) rho sg1
(** S-Placeholder: o restante da cadeia; um [return] nele volta para depois
    do [_] [Control: test_modifierReturn]. *)
| S_Place : forall F ys rho sg ss o rho' sg',
    exec_stmts F ys rho sg ss o rho' sg' ->
    exec_stmt F ys rho sg (SPlace ss) (catch_ret o) (SMap.restrict rho' rho) sg'
(** A chamada externa como comando: os retornos ligam as locais de [xs]. *)
| S_Ext : forall F ys rho sg e0 f ps rs m ev args xs us sg1,
    ext_call F rho sg e0 f ps rs m ev args (COk us) sg1 ->
    exec_stmt F ys rho sg (SExt e0 f ps rs m ev args xs) ONorm (bind_opt rho xs us) sg1
| S_ExtRev : forall F ys rho sg e0 f ps rs m ev args xs r err sg1,
    ext_call F rho sg e0 f ps rs m ev args r sg1 ->
    cres_err r = Some err ->
    exec_stmt F ys rho sg (SExt e0 f ps rs m ev args xs) (ORev err) rho sg1
(** S-Low: o destino e o valor; valor em modo estático reverte no quadro
    corrente; a chamada de mensagem com dados vazios herda o modo estático e
    nunca reverte o chamador: uma falha vira [false], com o estado restaurado,
    e um destino sem código vira [true] [Calls: test_lowLevel]. *)
| S_LowRev : forall F ys rho sg k ea ev err sg1,
    eval_list F rho sg [ea; ev] (XRev err) sg1 ->
    exec_stmt F ys rho sg (SLow k ea ev) (ORev err) rho sg1
| S_LowStatic : forall F ys rho sg k ea ev a v sg1,
    eval_list F rho sg [ea; ev] (XOk [VInt a; VInt v]) sg1 ->
    fr_static F && negb (v =? 0) = true ->
    exec_stmt F ys rho sg (SLow k ea ev) (ORev RNone) rho sg1
| S_LowOk : forall F ys rho sg k ea ev a v sg1 res st' lg',
    eval_list F rho sg [ea; ev] (XOk [VInt a; VInt v]) sg1 ->
    fr_static F && negb (v =? 0) = false ->
    msg_call (mkMsg (fr_this F) a v EmptyString [] [] (fr_static F) (fr_block F) true)
      (ms_st sg1) (ms_log sg1) (XOk res) st' lg' ->
    exec_stmt F ys rho sg (SLow k ea ev) ONorm (low_bind rho k true) (mkMS (ms_heap sg1) st' lg')
| S_LowFail : forall F ys rho sg k ea ev a v sg1 err st' lg',
    eval_list F rho sg [ea; ev] (XOk [VInt a; VInt v]) sg1 ->
    fr_static F && negb (v =? 0) = false ->
    msg_call (mkMsg (fr_this F) a v EmptyString [] [] (fr_static F) (fr_block F) true)
      (ms_st sg1) (ms_log sg1) (XRev err) st' lg' ->
    exec_stmt F ys rho sg (SLow k ea ev) ONorm (low_bind rho k false) (mkMS (ms_heap sg1) st' lg')
(** S-Try: um revert antes da chamada, de destino sem código, de valor em
    modo estático ou de retorno incompatível não é capturado
    [Calls: test_noCode, test_returnDecoding]; no sucesso, os retornos são
    ligados e o bloco de sucesso executa (um revert nele não é capturado
    [Calls: test_tryCatch]); numa falha do chamado, com o estado já
    restaurado, executa a cláusula escolhida por [catch_sel], ou o [try]
    relança os mesmos dados. *)
| S_TryRev : forall F ys rho sg e0 f ps rs m ev args rets body cerr cpanic call err sg1,
    ext_call F rho sg e0 f ps rs m ev args (CRev err) sg1 ->
    exec_stmt F ys rho sg (STry e0 f ps rs m ev args rets body cerr cpanic call) (ORev err) rho sg1
| S_TryOk : forall F ys rho sg e0 f ps rs m ev args rets body cerr cpanic call us sg1 o rho' sg',
    ext_call F rho sg e0 f ps rs m ev args (COk us) sg1 ->
    exec_stmts F ys (bind_opt rho rets us) sg1 body o rho' sg' ->
    exec_stmt F ys rho sg (STry e0 f ps rs m ev args rets body cerr cpanic call) o
      (SMap.restrict rho' rho) sg'
| S_TryCatch : forall F ys rho sg e0 f ps rs m ev args rets body cerr cpanic call err sg1
    rho1 b o rho' sg',
    ext_call F rho sg e0 f ps rs m ev args (CFail err) sg1 ->
    catch_sel cerr cpanic call rho err = Some (rho1, b) ->
    exec_stmts F ys rho1 sg1 b o rho' sg' ->
    exec_stmt F ys rho sg (STry e0 f ps rs m ev args rets body cerr cpanic call) o
      (SMap.restrict rho' rho) sg'
| S_TryRethrow : forall F ys rho sg e0 f ps rs m ev args rets body cerr cpanic call err sg1,
    ext_call F rho sg e0 f ps rs m ev args (CFail err) sg1 ->
    catch_sel cerr cpanic call rho err = None ->
    exec_stmt F ys rho sg (STry e0 f ps rs m ev args rets body cerr cpanic call) (ORev err) rho sg1

with exec_stmts
  : frame -> list ident -> locals -> mstate -> list stmt -> outcome -> locals -> mstate -> Prop :=
| SS_Nil : forall F ys rho sg,
    exec_stmts F ys rho sg [] ONorm rho sg
| SS_Seq : forall F ys rho sg s ss rho1 sg1 o rho2 sg2,
    exec_stmt F ys rho sg s ONorm rho1 sg1 ->
    exec_stmts F ys rho1 sg1 ss o rho2 sg2 ->
    exec_stmts F ys rho sg (s :: ss) o rho2 sg2
| SS_Abrupt : forall F ys rho sg s ss o rho1 sg1,
    exec_stmt F ys rho sg s o rho1 sg1 ->
    o <> ONorm ->
    exec_stmts F ys rho sg (s :: ss) o rho1 sg1

(** E-Ext (seção "Chamadas de alto nível"): o alvo, o valor e os argumentos,
    da esquerda para a direita (pela disciplina de efeitos, a ordem não é
    observável); valor em modo estático e destino sem código revertem no
    chamador, antes de qualquer transferência [Calls: test_noCode]; a chamada
    usa [STATICCALL] se o quadro é estático ou se a função é [view]/[pure] no
    tipo do chamador [Calls: test_staticCall]; uma falha do chamado reverte o
    chamador com os mesmos dados [Calls: test_bubbling]; os retornos são
    traduzidos para os tipos esperados ([trad_l]), ou o chamador reverte sem
    dados [Calls: test_returnDecoding], e alocados no heap do chamador. *)
with ext_call
  : frame -> locals -> mstate -> expr -> ident -> list ty -> list ty -> mutability
    -> option expr -> list expr -> cres -> mstate -> Prop :=
| X_Rev : forall F rho sg e0 f ps rs m ev args err sg1,
    eval_list F rho sg (e0 :: value_expr ev :: args) (XRev err) sg1 ->
    ext_call F rho sg e0 f ps rs m ev args (CRev err) sg1
| X_StaticValue : forall F rho sg e0 f ps rs m ev args a v vs sg1,
    eval_list F rho sg (e0 :: value_expr ev :: args) (XOk (VInt a :: VInt v :: vs)) sg1 ->
    fr_static F && negb (v =? 0) = true ->
    ext_call F rho sg e0 f ps rs m ev args (CRev RNone) sg1
| X_NoCode : forall F rho sg e0 f ps rs m ev args a v vs sg1,
    eval_list F rho sg (e0 :: value_expr ev :: args) (XOk (VInt a :: VInt v :: vs)) sg1 ->
    fr_static F && negb (v =? 0) = false ->
    has_code (ms_st sg1) a = false ->
    ext_call F rho sg e0 f ps rs m ev args (CRev RNone) sg1
| X_Fail : forall F rho sg e0 f ps rs m ev args a v vs sg1 err st' lg',
    eval_list F rho sg (e0 :: value_expr ev :: args) (XOk (VInt a :: VInt v :: vs)) sg1 ->
    fr_static F && negb (v =? 0) = false ->
    has_code (ms_st sg1) a = true ->
    msg_call (mkMsg (fr_this F) a v f ps (prof_args (ms_heap sg1) ps vs)
                (fr_static F || is_static m) (fr_block F) false)
      (ms_st sg1) (ms_log sg1) (XRev err) st' lg' ->
    ext_call F rho sg e0 f ps rs m ev args (CFail err) (mkMS (ms_heap sg1) st' lg')
| X_BadReturn : forall F rho sg e0 f ps rs m ev args a v vs sg1 ts ds st' lg',
    eval_list F rho sg (e0 :: value_expr ev :: args) (XOk (VInt a :: VInt v :: vs)) sg1 ->
    fr_static F && negb (v =? 0) = false ->
    has_code (ms_st sg1) a = true ->
    msg_call (mkMsg (fr_this F) a v f ps (prof_args (ms_heap sg1) ps vs)
                (fr_static F || is_static m) (fr_block F) false)
      (ms_st sg1) (ms_log sg1) (XOk (ts, ds)) st' lg' ->
    trad_l rs ts ds = None ->
    ext_call F rho sg e0 f ps rs m ev args (CRev RNone) (mkMS (ms_heap sg1) st' lg')
| X_Ok : forall F rho sg e0 f ps rs m ev args a v vs sg1 ts ds st' lg' ds' us h2,
    eval_list F rho sg (e0 :: value_expr ev :: args) (XOk (VInt a :: VInt v :: vs)) sg1 ->
    fr_static F && negb (v =? 0) = false ->
    has_code (ms_st sg1) a = true ->
    msg_call (mkMsg (fr_this F) a v f ps (prof_args (ms_heap sg1) ps vs)
                (fr_static F || is_static m) (fr_block F) false)
      (ms_st sg1) (ms_log sg1) (XOk (ts, ds)) st' lg' ->
    trad_l rs ts ds = Some ds' ->
    alloc_rets rs ds' (ms_heap sg1) = (us, h2) ->
    ext_call F rho sg e0 f ps rs m ev args (COk us) (mkMS h2 st' lg')

(** Chamada de mensagem (regras M1–M5 da seção "Chamada de mensagem"): o
    ponto de atomicidade. O chamado executa com um heap vazio; numa falha, o
    estado e o log voltam a ser os anteriores à transferência de valor. O
    resultado [XOk (ts, ds)] traz os retornos e os seus tipos segundo o
    chamado. Ainda não há [receive] nem [fallback] (ADR 0018). *)
with msg_call
  : msg -> state -> list log_entry -> xres (list ty * list dval) -> state
    -> list log_entry -> Prop :=
(** M1: saldo insuficiente (ou saldo do destino fora de [uint256]). *)
| M_Value : forall m st lg,
    value_ok st (m_from m) (m_to m) (m_value m) = false ->
    msg_call m st lg (XRev RNone) st lg
(** M2: destino sem código; o valor é transferido e nenhum código roda. *)
| M_NoCode : forall m st lg,
    value_ok st (m_from m) (m_to m) (m_value m) = true ->
    has_code st (m_to m) = false ->
    msg_call m st lg (XOk ([], [])) (transfer st (m_from m) (m_to m) (m_value m)) lg
(** M3: função [public]/[external]. *)
| M_Fun : forall m st lg acc cn C fd ds vs h0 rets sg',
    value_ok st (m_from m) (m_to m) (m_value m) = true ->
    ZMap.get st (m_to m) = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    entry_of C m = Some (EntFun fd) ->
    payable_ok (m_value m) (is_payable (fd_mut fd)) = true ->
    trad_l (map snd (fd_params fd)) (m_tys m) (m_args m) = Some ds ->
    alloc_args (fd_params fd) ds empty_heap = (vs, h0) ->
    call_fun (mkFrame (m_to m) C (m_from m) (m_value m) (m_static m) (m_block m))
      (mkMS h0 (transfer st (m_from m) (m_to m) (m_value m)) lg) (m_fun m) vs (XOk rets) sg' ->
    msg_call m st lg
      (XOk (map snd (fd_rets fd), prof_rets (ms_heap sg') (fd_rets fd) rets))
      (ms_st sg') (ms_log sg')
| M_FunRev : forall m st lg acc cn C fd ds vs h0 err sg',
    value_ok st (m_from m) (m_to m) (m_value m) = true ->
    ZMap.get st (m_to m) = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    entry_of C m = Some (EntFun fd) ->
    payable_ok (m_value m) (is_payable (fd_mut fd)) = true ->
    trad_l (map snd (fd_params fd)) (m_tys m) (m_args m) = Some ds ->
    alloc_args (fd_params fd) ds empty_heap = (vs, h0) ->
    call_fun (mkFrame (m_to m) C (m_from m) (m_value m) (m_static m) (m_block m))
      (mkMS h0 (transfer st (m_from m) (m_to m) (m_value m)) lg) (m_fun m) vs (XRev err) sg' ->
    msg_call m st lg (XRev err) st lg
(** Argumento que não decodifica para o tipo do chamado
    [Calls: test_argumentDecoding]. *)
| M_FunBadArgs : forall m st lg acc cn C fd,
    value_ok st (m_from m) (m_to m) (m_value m) = true ->
    ZMap.get st (m_to m) = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    entry_of C m = Some (EntFun fd) ->
    payable_ok (m_value m) (is_payable (fd_mut fd)) = true ->
    trad_l (map snd (fd_params fd)) (m_tys m) (m_args m) = None ->
    msg_call m st lg (XRev RNone) st lg
(** Valor para uma função que não é [payable] [Calls: test_value]. *)
| M_NotPayable : forall m st lg acc cn C fd,
    value_ok st (m_from m) (m_to m) (m_value m) = true ->
    ZMap.get st (m_to m) = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    entry_of C m = Some (EntFun fd) ->
    payable_ok (m_value m) (is_payable (fd_mut fd)) = false ->
    msg_call m st lg (XRev RNone) st lg
(** M4: getter. Getters não são [payable] [Calls: test_value]; um índice
    fora dos limites reverte sem dados [Calls: test_getterOutOfBounds]. *)
| M_Getter : forall m st lg acc cn C vd ds sv ds',
    value_ok st (m_from m) (m_to m) (m_value m) = true ->
    ZMap.get st (m_to m) = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    entry_of C m = Some (EntGetter vd) ->
    (m_value m =? 0) = true ->
    trad_l (fst (getter_sig (vd_type vd))) (m_tys m) (m_args m) = Some ds ->
    read_storage st (m_to m) (vd_name vd) [] = Some sv ->
    getter_read (vd_type vd) sv ds = Some (XOk ds') ->
    msg_call m st lg (XOk (snd (getter_sig (vd_type vd)), ds')) st lg
| M_GetterRev : forall m st lg acc cn C vd ds sv err,
    value_ok st (m_from m) (m_to m) (m_value m) = true ->
    ZMap.get st (m_to m) = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    entry_of C m = Some (EntGetter vd) ->
    (m_value m =? 0) = true ->
    trad_l (fst (getter_sig (vd_type vd))) (m_tys m) (m_args m) = Some ds ->
    read_storage st (m_to m) (vd_name vd) [] = Some sv ->
    getter_read (vd_type vd) sv ds = Some (XRev err) ->
    msg_call m st lg (XRev err) st lg
| M_GetterBadArgs : forall m st lg acc cn C vd,
    value_ok st (m_from m) (m_to m) (m_value m) = true ->
    ZMap.get st (m_to m) = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    entry_of C m = Some (EntGetter vd) ->
    (m_value m =? 0) = true ->
    trad_l (fst (getter_sig (vd_type vd))) (m_tys m) (m_args m) = None ->
    msg_call m st lg (XRev RNone) st lg
| M_GetterValue : forall m st lg acc cn C vd,
    value_ok st (m_from m) (m_to m) (m_value m) = true ->
    ZMap.get st (m_to m) = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    entry_of C m = Some (EntGetter vd) ->
    (m_value m =? 0) = false ->
    msg_call m st lg (XRev RNone) st lg
(** M5 e M6 (ADR 0019): sem entrada, [fallback] (com dados) ou [receive] e
    depois [fallback] (dados vazios); com valor, a entrada alternativa precisa
    ser [payable]. O resultado não tem retornos [Calls: test_fallbackDispatch,
    test_lowLevel]. Sem entrada alternativa, a chamada falha sem dados. *)
| M_Alt : forall m st lg acc cn C fd o rho' sg',
    value_ok st (m_from m) (m_to m) (m_value m) = true ->
    ZMap.get st (m_to m) = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    entry_of C m = None ->
    alt_entry C (m_empty m) = Some fd ->
    payable_ok (m_value m) (is_payable (fd_mut fd)) = true ->
    exec_stmt (mkFrame (m_to m) C (m_from m) (m_value m) (m_static m) (m_block m)) []
      SMap.empty (mkMS empty_heap (transfer st (m_from m) (m_to m) (m_value m)) lg)
      (SBlock (fd_body fd)) o rho' sg' ->
    (o = ONorm \/ o = ORet) ->
    msg_call m st lg (XOk ([], [])) (ms_st sg') (ms_log sg')
| M_AltRev : forall m st lg acc cn C fd err rho' sg',
    value_ok st (m_from m) (m_to m) (m_value m) = true ->
    ZMap.get st (m_to m) = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    entry_of C m = None ->
    alt_entry C (m_empty m) = Some fd ->
    payable_ok (m_value m) (is_payable (fd_mut fd)) = true ->
    exec_stmt (mkFrame (m_to m) C (m_from m) (m_value m) (m_static m) (m_block m)) []
      SMap.empty (mkMS empty_heap (transfer st (m_from m) (m_to m) (m_value m)) lg)
      (SBlock (fd_body fd)) (ORev err) rho' sg' ->
    msg_call m st lg (XRev err) st lg
| M_AltNotPayable : forall m st lg acc cn C fd,
    value_ok st (m_from m) (m_to m) (m_value m) = true ->
    ZMap.get st (m_to m) = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    entry_of C m = None ->
    alt_entry C (m_empty m) = Some fd ->
    payable_ok (m_value m) (is_payable (fd_mut fd)) = false ->
    msg_call m st lg (XRev RNone) st lg
| M_NoEntry : forall m st lg acc cn C,
    value_ok st (m_from m) (m_to m) (m_value m) = true ->
    ZMap.get st (m_to m) = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    entry_of C m = None ->
    alt_entry C (m_empty m) = None ->
    msg_call m st lg (XRev RNone) st lg.

Scheme eval_expr_mut := Induction for eval_expr Sort Prop
with eval_place_mut := Induction for eval_place Sort Prop
with eval_list_mut := Induction for eval_list Sort Prop
with call_fun_mut := Induction for call_fun Sort Prop
with exec_stmt_mut := Induction for exec_stmt Sort Prop
with exec_stmts_mut := Induction for exec_stmts Sort Prop
with ext_call_mut := Induction for ext_call Sort Prop
with msg_call_mut := Induction for msg_call Sort Prop.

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

Inductive exec_tx : state -> tx -> tx_result -> state -> Prop :=
| Tx_CallInvalid : forall sg from to f args v b,
    call_valid sg from to v b = false ->
    exec_tx sg (TxCall from to f args v b) TxInvalid sg
(** M2: destino sem código. *)
| Tx_NoCode : forall sg from to f args v b,
    call_valid sg from to v b = true ->
    has_code sg to = false ->
    exec_tx sg (TxCall from to f args v b) (TxSuccess [] []) (transfer sg from to v)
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
    call_fun (mkFrame to C from v false b) (mkMS h0 (transfer sg from to v) []) f vs (XOk rets) sg' ->
    exec_tx sg (TxCall from to f args v b)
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
    call_fun (mkFrame to C from v false b) (mkMS h0 (transfer sg from to v) []) f vs (XRev err) sg' ->
    exec_tx sg (TxCall from to f args v b) (TxReverted err) sg
(** Argumentos que não decodificam para os tipos do chamado. *)
| Tx_FunBadArgs : forall sg from to f args v b acc cn C fd,
    call_valid sg from to v b = true ->
    ZMap.get sg to = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    dispatch C f = Some (EntFun fd) ->
    payable_ok v (is_payable (fd_mut fd)) = true ->
    dvals_ok (fd_params fd) args = false ->
    exec_tx sg (TxCall from to f args v b) (TxReverted RNone) sg
(** Valor enviado a uma função que não é [payable]. *)
| Tx_NotPayable : forall sg from to f args v b acc cn C fd,
    call_valid sg from to v b = true ->
    ZMap.get sg to = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    dispatch C f = Some (EntFun fd) ->
    payable_ok v (is_payable (fd_mut fd)) = false ->
    exec_tx sg (TxCall from to f args v b) (TxReverted RNone) sg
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
    exec_tx sg (TxCall from to f args v b) (TxSuccess vs []) sg
| Tx_GetterRev : forall sg from to f args v b acc cn C vd sv err,
    call_valid sg from to v b = true ->
    ZMap.get sg to = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    dispatch C f = Some (EntGetter vd) ->
    (v =? 0) = true ->
    read_storage sg to (vd_name vd) [] = Some sv ->
    getter_read (vd_type vd) sv args = Some (XRev err) ->
    exec_tx sg (TxCall from to f args v b) (TxReverted err) sg
(** Getters não são [payable] [Calls: test_value]. *)
| Tx_GetterValue : forall sg from to f args v b acc cn C vd,
    call_valid sg from to v b = true ->
    ZMap.get sg to = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    dispatch C f = Some (EntGetter vd) ->
    (v =? 0) = false ->
    exec_tx sg (TxCall from to f args v b) (TxReverted RNone) sg
(** Sem entrada com esse nome: a chamada de mensagem, que executa o
    [fallback] (ADR 0019). *)
| Tx_Alt : forall sg from to f args v b acc cn C ts ds st' lg',
    call_valid sg from to v b = true ->
    ZMap.get sg to = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    dispatch C f = None ->
    msg_call (mkMsg from to v f [] args false b false) sg [] (XOk (ts, ds)) st' lg' ->
    exec_tx sg (TxCall from to f args v b) (TxSuccess ds lg') st'
| Tx_AltRev : forall sg from to f args v b acc cn C err st' lg',
    call_valid sg from to v b = true ->
    ZMap.get sg to = Some acc ->
    acc_code acc = Some cn ->
    find_contract P cn = Some C ->
    dispatch C f = None ->
    msg_call (mkMsg from to v f [] args false b false) sg [] (XRev err) st' lg' ->
    exec_tx sg (TxCall from to f args v b) (TxReverted err) sg
(** Transação com dados vazios: [receive], [fallback], ou só a transferência
    se o destino não tem código. *)
| Tx_SendInvalid : forall sg from to v b,
    call_valid sg from to v b = false ->
    exec_tx sg (TxSend from to v b) TxInvalid sg
| Tx_Send : forall sg from to v b ts ds st' lg',
    call_valid sg from to v b = true ->
    msg_call (mkMsg from to v EmptyString [] [] false b true) sg [] (XOk (ts, ds)) st' lg' ->
    exec_tx sg (TxSend from to v b) (TxSuccess ds lg') st'
| Tx_SendRev : forall sg from to v b err st' lg',
    call_valid sg from to v b = true ->
    msg_call (mkMsg from to v EmptyString [] [] false b true) sg [] (XRev err) st' lg' ->
    exec_tx sg (TxSend from to v b) (TxReverted err) sg
(** Implantação. *)
| Tx_DeployInvalid : forall sg from a c args v b,
    deploy_valid sg from a v b = false ->
    exec_tx sg (TxDeploy from a c args v b) TxInvalid sg
| Tx_DeployUnknown : forall sg from a c args v b,
    deploy_valid sg from a v b = true ->
    find_contract P c = None ->
    exec_tx sg (TxDeploy from a c args v b) TxInvalid sg
| Tx_DeployBadArgs : forall sg from a c args v b C,
    deploy_valid sg from a v b = true ->
    find_contract P c = Some C ->
    payable_ok v (ctor_payable C) = true ->
    dvals_ok (ctor_params C) args = false ->
    exec_tx sg (TxDeploy from a c args v b) (TxReverted RNone) sg
| Tx_DeployNotPayable : forall sg from a c args v b C,
    deploy_valid sg from a v b = true ->
    find_contract P c = Some C ->
    payable_ok v (ctor_payable C) = false ->
    exec_tx sg (TxDeploy from a c args v b) (TxReverted RNone) sg
| Tx_Deploy : forall sg from a c args v b C sg1 vs h1 sg2,
    deploy_valid sg from a v b = true ->
    find_contract P c = Some C ->
    payable_ok v (ctor_payable C) = true ->
    dvals_ok (ctor_params C) args = true ->
    exec_inits (mkFrame a C from v false b)
      (mkMS empty_heap (new_account (transfer sg from a v) a C) [])
      (c_vars C) (XOk tt) sg1 ->
    alloc_args (ctor_params C) args (ms_heap sg1) = (vs, h1) ->
    exec_ctor (mkFrame a C from v false b) (mkMS h1 (ms_st sg1) (ms_log sg1)) (c_ctor C) vs (XOk tt) sg2 ->
    exec_tx sg (TxDeploy from a c args v b) (TxSuccess [] (ms_log sg2)) (set_code (ms_st sg2) a c)
| Tx_DeployInitRev : forall sg from a c args v b C err sg1,
    deploy_valid sg from a v b = true ->
    find_contract P c = Some C ->
    payable_ok v (ctor_payable C) = true ->
    dvals_ok (ctor_params C) args = true ->
    exec_inits (mkFrame a C from v false b)
      (mkMS empty_heap (new_account (transfer sg from a v) a C) [])
      (c_vars C) (XRev err) sg1 ->
    exec_tx sg (TxDeploy from a c args v b) (TxReverted err) sg
| Tx_DeployCtorRev : forall sg from a c args v b C sg1 vs h1 err sg2,
    deploy_valid sg from a v b = true ->
    find_contract P c = Some C ->
    payable_ok v (ctor_payable C) = true ->
    dvals_ok (ctor_params C) args = true ->
    exec_inits (mkFrame a C from v false b)
      (mkMS empty_heap (new_account (transfer sg from a v) a C) [])
      (c_vars C) (XOk tt) sg1 ->
    alloc_args (ctor_params C) args (ms_heap sg1) = (vs, h1) ->
    exec_ctor (mkFrame a C from v false b) (mkMS h1 (ms_st sg1) (ms_log sg1)) (c_ctor C) vs (XRev err) sg2 ->
    exec_tx sg (TxDeploy from a c args v b) (TxReverted err) sg.

End Sem.
