(** * Typing — relação de tipagem do MiniSol anotado

    Transcrição das regras T-*, L-*, S-* e F-* da seção "Regras de tipagem"
    e das restrições R-EFFECTS, R-SIMPLE-TARGET e R-SHADOW, sobre a sintaxe
    anotada de [Syntax.v]. Como as conversões implícitas já estão explícitas
    na forma anotada ([EConv]), os operandos de uma operação têm o tipo
    anotado nela (exceto o segundo operando de [**], [<<] e [>>], que é
    qualquer [uintN]), e cada argumento tem exatamente o tipo do parâmetro.
    Os tipos dos operadores e as conversões admitidas ([unop_ty],
    [binop_ty], [conv_ok]) estão em [Values.v].

    O type checker executável está em [Typecheck.v], com a prova de que
    coincide com esta relação (T4). *)

From Stdlib Require Import ZArith String List Bool.
From SolPbt Require Import Maps Syntax Values State.
Import ListNotations.

(** ** Mutabilidade: [pure ⊏ view ⊏ mut] *)

Inductive mut : Type := MPure | MView | MMut.

Definition mut_rank (m : mut) : nat :=
  match m with MPure => 0 | MView => 1 | MMut => 2 end.

Definition mut_join (m1 m2 : mut) : mut :=
  if Nat.leb (mut_rank m1) (mut_rank m2) then m2 else m1.

Definition mut_le (m1 m2 : mut) : bool := Nat.leb (mut_rank m1) (mut_rank m2).

(** $\overline{\mu_d}$ *)
Definition mut_of (m : mutability) : mut :=
  match m with Pure => MPure | View => MView | Nonpayable | Payable => MMut end.

(** ** Contextos *)

Definition tenv : Type := SMap.t ty.

(** Contexto de comando κ: retornos da função (nomes e tipos), dentro de um
    laço, dentro de [unchecked], no corpo do construtor e, no corpo de uma
    instância de modificador, os retornos e o [k_ctor] da função, que o [_]
    restaura (ADR 0016). *)
Record kctx : Type := mkK {
  k_rets : list (ident * ty);
  k_loop : bool;
  k_unck : bool;
  k_ctor : bool;         (** no corpo do próprio construtor (L-Imut) *)
  k_mod : option (list (ident * ty) * bool)
}.

Definition set_loop (k : kctx) : kctx := mkK (k_rets k) true (k_unck k) (k_ctor k) (k_mod k).
Definition set_unck (k : kctx) : kctx := mkK (k_rets k) (k_loop k) true (k_ctor k) (k_mod k).

(** O corpo de um modificador ([κ = mod]): sem retornos, fora de laço e de
    [unchecked], e sem atribuir imutáveis ([type/immutable-in-modifier]). *)
Definition kmod (k : kctx) : kctx := mkK [] false false false (Some (k_rets k, k_ctor k)).

(** O [_]: o contexto da função. *)
Definition kplace (rs : list (ident * ty)) (c : bool) : kctx := mkK rs false false c None.

Definition mode_of (unck : bool) : mode := if unck then Wrap else Chk.

Definition env_ty (a : env_var) : ty :=
  match a with
  | EvSender | EvThis => TAddress
  | EvTimestamp | EvNumber | EvPrevrandao | EvValue => TUint 256
  end.

(** T-IdxB: um índice literal de [bytesM] precisa ser menor que [M]. *)
Definition lit_index_ok (m : Z) (e : expr) : bool :=
  match e with
  | ELit _ (VInt z) => Z.ltb z m
  | _ => true
  end.

(** ** Localização (ADR 0012)

    [TMem τ] é uma referência para um objeto em memória; um tipo referência
    sem marcador está em storage. Os componentes de um objeto em memória têm
    os tipos [mem_of τ_i]. *)
Definition is_mem (t : ty) : bool := match t with TMem _ => true | _ => false end.

(** O tipo dos elementos de um array. *)
Definition elem_ty (t : ty) : option ty :=
  match t with
  | TArray et _ | TDArray et => Some et
  | TMem (TArray et _) | TMem (TDArray et) => Some (mem_of et)
  | _ => None
  end.

(** O tipo do campo [i] de uma struct. *)
Definition field_ty (t : ty) (i : nat) : option ty :=
  match t with
  | TStruct _ fs => nth_error fs i
  | TMem (TStruct _ fs) => option_map mem_of (nth_error fs i)
  | _ => None
  end.

(** Ler um componente de storage exige [view]; de memória, não. *)
Definition loc_mut (t : ty) : mut := if is_mem t then MPure else MView.

(** [temMap(τ)]: [τ] é ou contém um mapeamento. *)
Fixpoint has_map (t : ty) : bool :=
  match t with
  | TMapping _ _ => true
  | TStruct _ fs =>
      (fix go (l : list ty) : bool :=
         match l with [] => false | t1 :: l' => has_map t1 || go l' end) fs
  | TArray et _ | TDArray et | TMem et => has_map et
  | _ => false
  end.

Definition is_struct (t : ty) : bool := match t with TStruct _ _ => true | _ => false end.

(** [τ] contém um array de structs (R-STRUCT-ARRAY-COPY). *)
Fixpoint has_struct_array (t : ty) : bool :=
  match t with
  | TStruct _ fs =>
      (fix go (l : list ty) : bool :=
         match l with [] => false | t1 :: l' => has_struct_array t1 || go l' end) fs
  | TArray et _ | TDArray et => is_struct et || has_struct_array et
  | _ => false
  end.

(** Tipos que um alvo de storage aceita numa atribuição: tipos valor, ou tipos
    referência sem mapeamentos (copiados com [atrib]). *)
Definition copyable (t : ty) : bool := is_value_type t || negb (has_map t).

(** Tipos que podem estar em memória: referências bem formadas sem
    mapeamentos. *)
Definition mem_ok (t : ty) : bool :=
  wf_ty t && negb (is_value_type t) && negb (has_map t).

(** Tipos de locais, parâmetros e retornos: os de storage (tipos valor e
    ponteiros) e os em memória. *)
Definition wf_lty (t : ty) : bool :=
  match t with TMem t1 => mem_ok t1 | _ => wf_ty t end.

(** Declaração sem inicializador: tipo valor, ou tipo em memória (um objeto
    novo zerado). *)
Definition decl0_ok (t : ty) : bool := wf_vty t || (is_mem t && wf_lty t).

Definition ext_only (v : visibility) : bool :=
  match v with External => true | _ => false end.

(** ** Disciplina de efeitos (seção "Disciplina de efeitos")

    [eff e]: [e] contém uma chamada interna a uma função que modifica o
    estado ou que tem um parâmetro em memória (mesmo [pure], ela pode alterar
    o conteúdo de um argumento). [est e]: o valor de [e] não pode ser alterado
    pelo efeito de outra expressão do mesmo quadro. *)

Definition fun_eff (C : contract) (f : ident) : bool :=
  match find_fun (c_funs C) f with
  | Some fd =>
      match fd_mut fd with Nonpayable | Payable => true | _ => false end
      || existsb (fun p => is_mem (snd p)) (fd_params fd)
  | None => false
  end.

Fixpoint eff (C : contract) (e : expr) : bool :=
  match e with
  | ELit _ _ | EVar _ | EState _ | EEnv _ => false
  | EUn _ _ _ e1 | EConv _ _ e1 | EField e1 _ | ELength e1 | EToMem _ e1 | ENew _ e1
  | EBalance e1 =>
      eff C e1
  | EBin _ _ _ e1 e2 | EAnd e1 e2 | EOr e1 e2 | EIndex e1 e2 | EByteAt _ e1 e2
  | EArrIdx e1 e2 =>
      eff C e1 || eff C e2
  | ECond e0 e1 e2 => eff C e0 || eff C e1 || eff C e2
  | ECall f args => fun_eff C f || existsb (eff C) args
  | EStruct _ args | EKeccak _ _ args => existsb (eff C) args
  | EExt e0 _ _ _ m ev args =>
      negb (is_static m) || eff C e0 || match ev with Some e1 => eff C e1 | None => false end
      || existsb (eff C) args
  end.

Fixpoint est (e : expr) : bool :=
  match e with
  | ELit _ _ | EVar _ | EEnv _ => true
  | EUn _ _ _ e1 | EConv _ _ e1 => est e1
  | EBin _ _ _ e1 e2 | EAnd e1 e2 | EOr e1 e2 | EByteAt _ e1 e2 => est e1 && est e2
  | ECond e0 e1 e2 => est e0 && est e1 && est e2
  | EKeccak _ _ args => forallb est args
  | EState _ | EIndex _ _ | EArrIdx _ _ | EField _ _ | ELength _ | ECall _ _
  | EToMem _ _ | EStruct _ _ | ENew _ _ | EBalance _ | EExt _ _ _ _ _ _ _ => false
  end.

(** R-EFFECTS num grupo: no máximo um membro com efeito, e, se houver um,
    os demais são estáveis. *)
Definition group_ok (C : contract) (g : list expr) : bool :=
  let n := List.length (filter (eff C) g) in
  Nat.leb n 1 && (Nat.eqb n 0 || forallb (fun e => eff C e || est e) g).

(** R-EFFECTS em todos os grupos de uma expressão. [&&], [||] e [?:] não
    formam grupo (a ordem é garantida). *)
Fixpoint effects_ok (C : contract) (e : expr) : bool :=
  match e with
  | ELit _ _ | EVar _ | EState _ | EEnv _ => true
  | EUn _ _ _ e1 | EConv _ _ e1 | EField e1 _ | ELength e1 | EToMem _ e1 | ENew _ e1
  | EBalance e1 =>
      effects_ok C e1
  | EBin _ _ _ e1 e2 | EIndex e1 e2 | EByteAt _ e1 e2 | EArrIdx e1 e2 =>
      group_ok C [e1; e2] && effects_ok C e1 && effects_ok C e2
  | EAnd e1 e2 | EOr e1 e2 => effects_ok C e1 && effects_ok C e2
  | ECond e0 e1 e2 => effects_ok C e0 && effects_ok C e1 && effects_ok C e2
  | ECall _ args | EStruct _ args | EKeccak _ _ args =>
      group_ok C args && forallb (effects_ok C) args
  | EExt e0 _ _ _ _ ev args =>
      group_ok C (e0 :: value_expr ev :: args) && effects_ok C e0
      && match ev with Some e1 => effects_ok C e1 | None => true end
      && forallb (effects_ok C) args
  end.

(** R-INDEXED-REF (ADR 0014): se um argumento de [emit] tem efeito, nenhum
    outro argumento corresponde a um parâmetro [indexed] de tipo referência.
    O gerador legado calcula o hash desses argumentos antes de avaliar os
    demais, e o via-IR depois ([test_indexedReferenceTopic]). *)
Definition indexed_ref (p : ty * bool) : bool := snd p && negb (is_value_type (fst p)).

Definition indexed_ok (C : contract) (ps : list (ty * bool)) (args : list expr) : bool :=
  Nat.eqb (List.length (filter (eff C) args)) 0
  || forallb (fun pe => negb (indexed_ref (fst pe)) || eff C (snd pe)) (combine ps args).

(** ** Nomes (R-SHADOW e F-Contrato)

    Um nome declarado dentro de um contrato não pode coincidir com variáveis
    de estado, funções ou contratos do programa. *)
Definition name_free (P : program) (C : contract) (x : ident) : bool :=
  match find_var (c_vars C) x, find_fun (c_funs C) x, find_contract P x,
        find_event (c_events C) x, find_error (c_errors C) x with
  | None, None, None, None, None => true
  | _, _, _, _, _ => false
  end.

Definition fresh (P : program) (C : contract) (G : tenv) (x : ident) : Prop :=
  SMap.get G x = None /\ name_free P C x = true.

(** ** Expressões: [has_type C unck Γ e τ μ] *)

Inductive has_type (C : contract) (u : bool) (G : tenv) : expr -> ty -> mut -> Prop :=
| T_Lit : forall t v,
    wf_vty t = true ->
    vtype_ok t v = true ->
    has_type C u G (ELit t v) t MPure
| T_Var : forall x t,
    SMap.get G x = Some t ->
    has_type C u G (EVar x) t MPure
| T_State : forall s vd,
    find_var (c_vars C) s = Some vd ->
    has_type C u G (EState s) (vd_type vd) MView
| T_Env : forall a,
    has_type C u G (EEnv a) (env_ty a) MView
| T_Un : forall op t tr e mu,
    unop_ty op t = Some tr ->
    wf_vty t = true ->
    has_type C u G e t mu ->
    has_type C u G (EUn op t (mode_of u) e) tr mu
| T_Bin : forall op t t2 tr e1 e2 mu1 mu2,
    binop_ty op t t2 = Some tr ->
    wf_vty t = true ->
    wf_vty t2 = true ->
    has_type C u G e1 t mu1 ->
    has_type C u G e2 t2 mu2 ->
    has_type C u G (EBin op t (mode_of u) e1 e2) tr (mut_join mu1 mu2)
| T_Conv : forall t1 t2 e mu,
    conv_ok t1 t2 = true ->
    wf_vty t1 = true ->
    wf_vty t2 = true ->
    has_type C u G e t1 mu ->
    has_type C u G (EConv t1 t2 e) t2 mu
| T_ByteAt : forall m e1 e2 mu1 mu2,
    wf_vty (TBytes m) = true ->
    lit_index_ok m e2 = true ->
    has_type C u G e1 (TBytes m) mu1 ->
    has_type C u G e2 (TUint 256) mu2 ->
    has_type C u G (EByteAt m e1 e2) (TBytes 1) (mut_join mu1 mu2)
(** Os ramos têm um tipo valor do Solidity (R-TERNARY-REF), o que exclui
    [string]. *)
| T_Cond : forall e0 e1 e2 t mu0 mu1 mu2,
    wf_wty t = true ->
    has_type C u G e0 TBool mu0 ->
    has_type C u G e1 t mu1 ->
    has_type C u G e2 t mu2 ->
    has_type C u G (ECond e0 e1 e2) t (mut_join (mut_join mu0 mu1) mu2)
| T_And : forall e1 e2 mu1 mu2,
    has_type C u G e1 TBool mu1 ->
    has_type C u G e2 TBool mu2 ->
    has_type C u G (EAnd e1 e2) TBool (mut_join mu1 mu2)
| T_Or : forall e1 e2 mu1 mu2,
    has_type C u G e1 TBool mu1 ->
    has_type C u G e2 TBool mu2 ->
    has_type C u G (EOr e1 e2) TBool (mut_join mu1 mu2)
| T_Index : forall e1 e2 kt vt mu1 mu2,
    has_type C u G e1 (TMapping kt vt) mu1 ->
    has_type C u G e2 kt mu2 ->
    has_type C u G (EIndex e1 e2) vt (mut_join (mut_join mu1 mu2) MView)
| T_ArrIdx : forall e1 e2 t et mu1 mu2,
    elem_ty t = Some et ->
    has_type C u G e1 t mu1 ->
    has_type C u G e2 (TUint 256) mu2 ->
    has_type C u G (EArrIdx e1 e2) et (mut_join (mut_join mu1 mu2) (loc_mut t))
| T_Field : forall e i t ft mu,
    field_ty t i = Some ft ->
    has_type C u G e t mu ->
    has_type C u G (EField e i) ft (mut_join mu (loc_mut t))
| T_Length : forall e t et mu,
    elem_ty t = Some et ->
    has_type C u G e t mu ->
    has_type C u G (ELength e) (TUint 256) (mut_join mu (loc_mut t))
| T_Call : forall f args fd y t mu,
    find_fun (c_funs C) f = Some fd ->
    ext_only (fd_vis fd) = false ->
    fd_rets fd = [(y, t)] ->
    args_typed C u G args (map snd (fd_params fd)) mu ->
    has_type C u G (ECall f args) t (mut_join mu (mut_of (fd_mut fd)))
(** [passa] de storage para memória (explícita na forma anotada). Como no
    solc, a cópia em si não exige [view]: só o acesso a um membro através de
    um ponteiro de storage exige ([type/pure-storage-pointer],
    [accept/29-memory]). *)
| T_ToMem : forall e t mu,
    mem_ok t = true ->
    has_type C u G e t mu ->
    has_type C u G (EToMem t e) (TMem t) mu
| T_Struct : forall s fs args mu,
    mem_ok (TStruct s fs) = true ->
    args_typed C u G args (map mem_of fs) mu ->
    has_type C u G (EStruct (TStruct s fs) args) (TMem (TStruct s fs)) mu
| T_New : forall et e mu,
    mem_ok (TDArray et) = true ->
    has_type C u G e (TUint 256) mu ->
    has_type C u G (ENew et e) (TMem (TDArray et)) mu
(** T-Bal: ler um saldo é [view]. *)
| T_Balance : forall e mu,
    has_type C u G e TAddress mu ->
    has_type C u G (EBalance e) (TUint 256) (mut_join mu MView)
(** T-Ext: o alvo, o valor (sem a opção, o literal [0]) e os argumentos
    formam a lista avaliada pela semântica; a opção de valor exige uma função
    [payable]; o resultado é o único retorno, já em memória. *)
| T_Ext : forall e0 d f ps rs m ev args t mu,
    args_typed C u G (e0 :: value_expr ev :: args) (TContract d :: TUint 256 :: ps) mu ->
    forallb decl0_ok ps = true ->
    forallb decl0_ok rs = true ->
    (ev = None \/ m = Payable) ->
    rs = [t] ->
    has_type C u G (EExt e0 f ps rs m ev args) t (mut_join mu (mut_of m))

(** T-Keccak (ADR 0026): os argumentos são de tipo valor (sem [string],
    R-KECCAK-VALUE), e o resultado é [bytes32]; calcular o hash é [pure]. *)
| T_Keccak : forall p ts args mu,
    forallb wf_wty ts = true ->
    args_typed C u G args ts mu ->
    has_type C u G (EKeccak p ts args) (TBytes 32) mu
with args_typed (C : contract) (u : bool) (G : tenv)
  : list expr -> list ty -> mut -> Prop :=
| A_Nil : args_typed C u G [] [] MPure
| A_Cons : forall e es t ts mu1 mu2,
    has_type C u G e t mu1 ->
    args_typed C u G es ts mu2 ->
    args_typed C u G (e :: es) (t :: ts) (mut_join mu1 mu2).

Scheme has_type_mut := Induction for has_type Sort Prop
with args_typed_mut := Induction for args_typed Sort Prop.
Combined Scheme typing_mutind from has_type_mut, args_typed_mut.

(** ** Alvos de atribuição: [lv_type C unck Γ lv τ k μ]

    Caminhos a partir de uma variável (R-LVALUE); as chaves e os índices não
    têm efeito (L-Idx). A escrita num alvo de storage é [mut]. Atribuir a uma
    local a liga ([KLocal]): um ponteiro de storage é reapontado, e uma
    referência de memória é compartilhada. Atribuir a um campo ou elemento
    escreve no storage ([KStore]) ou na memória ([KMem]), conforme a base. *)

Inductive lkind : Type := KLocal | KStore | KMem.

Definition wr (k : lkind) : mut :=
  match k with KLocal | KMem => MPure | KStore => MMut end.

Definition kind_of (t : ty) : lkind := if is_mem t then KMem else KStore.

Inductive lv_type (C : contract) (u : bool) (G : tenv) : expr -> ty -> lkind -> mut -> Prop :=
| LT_Var : forall x t,
    SMap.get G x = Some t ->
    lv_type C u G (EVar x) t KLocal MPure
| LT_State : forall s vd,
    find_var (c_vars C) s = Some vd ->
    lv_type C u G (EState s) (vd_type vd) KStore MPure
| LT_Index : forall lv e kt vt k mu1 mu2,
    lv_type C u G lv (TMapping kt vt) k mu1 ->
    has_type C u G e kt mu2 ->
    eff C e = false ->
    lv_type C u G (EIndex lv e) vt KStore (mut_join (mut_join mu1 mu2) MView)
| LT_ArrIdx : forall lv e t et k mu1 mu2,
    elem_ty t = Some et ->
    lv_type C u G lv t k mu1 ->
    has_type C u G e (TUint 256) mu2 ->
    eff C e = false ->
    lv_type C u G (EArrIdx lv e) et (kind_of t) (mut_join (mut_join mu1 mu2) (loc_mut t))
| LT_Field : forall lv i t ft k mu,
    field_ty t i = Some ft ->
    lv_type C u G lv t k mu ->
    lv_type C u G (EField lv i) ft (kind_of t) (mut_join mu (loc_mut t)).

(** A origem [te] de uma atribuição a um alvo de tipo [t]: o próprio tipo
    (um alvo de storage exige um tipo copiável), ou, num alvo de storage, o
    tipo em memória correspondente (cópia de memória para storage, sem array
    de structs: R-STRUCT-ARRAY-COPY). *)
Definition assign_ok (k : lkind) (t te : ty) : bool :=
  match k with
  | KStore =>
      (ty_eqb te t && copyable t) || (ty_eqb te (TMem t) && negb (has_struct_array t))
  | KLocal | KMem => ty_eqb te t
  end.

Arguments assign_ok : simpl never.

(** [delete]: um alvo de storage ou de memória, ou uma local de tipo valor ou
    em memória (não um ponteiro de storage). *)
Definition delete_ok (k : lkind) (t : ty) : bool :=
  match k with
  | KStore | KMem => true
  | KLocal => is_value_type t || is_mem t
  end.


(** L-Imut: o alvo é uma variável [immutable]. Imutáveis são tipos valor,
    então só aparecem como alvo inteiro, nunca como raiz de um caminho. *)
Definition imm_target (C : contract) (lv : expr) : bool :=
  match lv with
  | EState s => match find_var (c_vars C) s with Some vd => vd_immut vd | None => false end
  | _ => false
  end.

Definition is_simple (lv : expr) : bool :=
  match lv with EVar _ | EState _ => true | _ => false end.

(** Corpos de [if] e [while] não podem ser declarações: o solc exige um bloco
    ("Variable declarations can only be used inside blocks"). *)
Definition not_decl (s : stmt) : bool :=
  match s with SDecl _ _ _ => false | _ => true end.

Fixpoint tenv_of (G : tenv) (ps : list (ident * ty)) : tenv :=
  match ps with
  | [] => G
  | (x, t) :: ps' => tenv_of (SMap.set G x t) ps'
  end.

(** ** Chamada de baixo nível e [try] (ADR 0019) *)

(** O destino do resultado de uma chamada de baixo nível: uma local [bool]
    nova e fresca, ou uma local [bool] existente. *)
Definition lt_ok (P : program) (C : contract) (G : tenv) (k : ltarget) (G' : tenv) : Prop :=
  match k with
  | LtNone => G' = G
  | LtDecl x => fresh P C G x /\ G' = SMap.set G x TBool
  | LtSet x => SMap.get G x = Some TBool /\ G' = G
  end.

Fixpoint somes (xs : list (option ident)) : list ident :=
  match xs with
  | Some x :: xs' => x :: somes xs'
  | None :: xs' => somes xs'
  | [] => []
  end.

(** O ambiente do bloco de sucesso de um [try]: os nomes de [returns] com os
    tipos dos retornos. *)
Fixpoint tenv_opt (G : tenv) (xs : list (option ident)) (ts : list ty) : tenv :=
  match xs, ts with
  | Some x :: xs', t :: ts' => tenv_opt (SMap.set G x t) xs' ts'
  | None :: xs', _ :: ts' => tenv_opt G xs' ts'
  | _, _ => G
  end.

Definition opt_body (o : option (list stmt)) : list stmt :=
  match o with Some b => b | None => [] end.

Definition pbody (o : option (option ident * list stmt)) : list stmt :=
  match o with Some (_, b) => b | None => [] end.

Definition pbind (G : tenv) (o : option (option ident * list stmt)) : tenv :=
  match o with Some (Some x, _) => SMap.set G x (TUint 256) | _ => G end.

(** A cláusula [Error] liga a mensagem a [string] (ADR 0031). *)
Definition ebind (G : tenv) (o : option (option ident * list stmt)) : tenv :=
  match o with Some (Some x, _) => SMap.set G x TString | _ => G end.

(** Os tipos de uma mensagem de [require] ou [revert]: [string]. *)
Definition msg_tys (m : option expr) : list ty := map (fun _ => TString) (msg_args m).

Definition pfresh (P : program) (C : contract) (G : tenv) (o : option (option ident * list stmt))
    : Prop :=
  match o with Some (Some x, _) => fresh P C G x | _ => True end.

(** ** Comandos: [wt_stmt P C κ Γ s Γ' μ] *)

Inductive wt_stmt (P : program) (C : contract)
  : kctx -> tenv -> stmt -> tenv -> mut -> Prop :=
| W_Decl0 : forall k G t x,
    fresh P C G x ->
    decl0_ok t = true ->
    wt_stmt P C k G (SDecl t x None) (SMap.set G x t) MPure
| W_Decl : forall k G t x e mu,
    fresh P C G x ->
    wf_lty t = true ->
    has_type C (k_unck k) G e t mu ->
    effects_ok C e = true ->
    wt_stmt P C k G (SDecl t x (Some e)) (SMap.set G x t) mu
| W_Assign : forall k G lv e t te kd mu1 mu2,
    lv_type C (k_unck k) G lv t kd mu1 ->
    assign_ok kd t te = true ->
    has_type C (k_unck k) G e te mu2 ->
    effects_ok C e = true ->
    (eff C e = true -> is_simple lv = true) ->
    (imm_target C lv = true -> k_ctor k = true) ->
    wt_stmt P C k G (SAssign lv e) G (mut_join (mut_join mu1 mu2) (wr kd))
(** A chamada como comando: com [xs] não vazia, um nome novo (ou nenhum) por
    retorno (F13b, ADR 0032). *)
| W_Call : forall k G f args xs fd mu,
    find_fun (c_funs C) f = Some fd ->
    ext_only (fd_vis fd) = false ->
    args_typed C (k_unck k) G args (map snd (fd_params fd)) mu ->
    group_ok C args = true ->
    forallb (effects_ok C) args = true ->
    (xs = [] \/ List.length xs = List.length (fd_rets fd)) ->
    NoDup (somes xs) ->
    Forall (fresh P C G) (somes xs) ->
    wt_stmt P C k G (SCall f args xs) (tenv_opt G xs (map snd (fd_rets fd)))
      (mut_join mu (mut_of (fd_mut fd)))
| W_Block : forall k G ss G' mu,
    wt_stmts P C k G ss G' mu ->
    wt_stmt P C k G (SBlock ss) G mu
| W_Unchecked : forall k G ss G' mu,
    k_unck k = false ->
    wt_stmts P C (set_unck k) G ss G' mu ->
    wt_stmt P C k G (SUnchecked ss) G mu
| W_If : forall k G e s1 s2 mu0 G1 mu1 G2 mu2,
    has_type C (k_unck k) G e TBool mu0 ->
    effects_ok C e = true ->
    not_decl s1 = true ->
    not_decl s2 = true ->
    wt_stmt P C k G s1 G1 mu1 ->
    wt_stmt P C k G s2 G2 mu2 ->
    wt_stmt P C k G (SIf e s1 s2) G (mut_join mu0 (mut_join mu1 mu2))
| W_While : forall k G e s mu0 G1 mu1,
    has_type C (k_unck k) G e TBool mu0 ->
    effects_ok C e = true ->
    not_decl s = true ->
    wt_stmt P C (set_loop k) G s G1 mu1 ->
    wt_stmt P C k G (SWhile e s) G (mut_join mu0 mu1)
| W_Break : forall k G,
    k_loop k = true ->
    wt_stmt P C k G SBreak G MPure
| W_Continue : forall k G,
    k_loop k = true ->
    wt_stmt P C k G SContinue G MPure
(** [return;] encerra a função com os valores correntes dos retornos. Na forma
    anotada vale também numa função com retornos: a elaboração o produz para
    o [return] de tupla (F13b, ADR 0032), e é ela que rejeita o [return;] do
    programa numa função com retornos, como o solc
    ([type/return-without-values]). *)
| W_Return0 : forall k G,
    wt_stmt P C k G (SReturn None) G MPure
| W_Return : forall k G y t e mu,
    k_rets k = [(y, t)] ->
    has_type C (k_unck k) G e t mu ->
    effects_ok C e = true ->
    wt_stmt P C k G (SReturn (Some e)) G mu
(** S-Req e S-Rev com mensagem (M-Msg): a condição e a mensagem formam um
    grupo (R-EFFECTS). *)
| W_Require : forall k G e m mu mu',
    has_type C (k_unck k) G e TBool mu ->
    args_typed C (k_unck k) G (msg_args m) (msg_tys m) mu' ->
    group_ok C (e :: msg_args m) = true ->
    forallb (effects_ok C) (e :: msg_args m) = true ->
    wt_stmt P C k G (SRequire e m) G (mut_join mu mu')
| W_Revert : forall k G m mu,
    args_typed C (k_unck k) G (msg_args m) (msg_tys m) mu ->
    forallb (effects_ok C) (msg_args m) = true ->
    wt_stmt P C k G (SRevert m) G mu
| W_Assert : forall k G e mu,
    has_type C (k_unck k) G e TBool mu ->
    effects_ok C e = true ->
    wt_stmt P C k G (SAssert e) G mu
| W_Delete : forall k G lv t kd mu,
    lv_type C (k_unck k) G lv t kd mu ->
    delete_ok kd t = true ->
    (forall kt vt, t <> TMapping kt vt) ->
    (imm_target C lv = true -> k_ctor k = true) ->
    wt_stmt P C k G (SDelete lv) G (mut_join mu (wr kd))
| W_Push0 : forall k G lv et kd mu,
    lv_type C (k_unck k) G lv (TDArray et) kd mu ->
    wt_stmt P C k G (SPush lv None) G (mut_join mu MMut)
| W_Push : forall k G lv et te kd mu e mu',
    lv_type C (k_unck k) G lv (TDArray et) kd mu ->
    assign_ok KStore et te = true ->
    has_type C (k_unck k) G e te mu' ->
    effects_ok C e = true ->
    (eff C e = true -> is_simple lv = true) ->
    wt_stmt P C k G (SPush lv (Some e)) G (mut_join (mut_join mu mu') MMut)
| W_Pop : forall k G lv et kd mu,
    lv_type C (k_unck k) G lv (TDArray et) kd mu ->
    wt_stmt P C k G (SPop lv) G (mut_join mu MMut)
(** S-Emit: emitir um evento é [mut]. Os argumentos formam um grupo
    (R-EFFECTS) e respeitam R-INDEXED-REF. *)
| W_Emit : forall k G ev args ed mu,
    find_event (c_events C) ev = Some ed ->
    args_typed C (k_unck k) G args (map fst (ev_params ed)) mu ->
    group_ok C args = true ->
    forallb (effects_ok C) args = true ->
    indexed_ok C (ev_params ed) args = true ->
    wt_stmt P C k G (SEmit ev args) G (mut_join mu MMut)
(** S-Rev e S-Req com erro customizado (M-Erro). Em [require], a condição e
    os argumentos formam um grupo. *)
| W_RevertErr : forall k G er args ed mu,
    find_error (c_errors C) er = Some ed ->
    args_typed C (k_unck k) G args (er_params ed) mu ->
    group_ok C args = true ->
    forallb (effects_ok C) args = true ->
    wt_stmt P C k G (SRevertErr er args) G mu
| W_RequireErr : forall k G e er args ed mu1 mu2,
    has_type C (k_unck k) G e TBool mu1 ->
    find_error (c_errors C) er = Some ed ->
    args_typed C (k_unck k) G args (er_params ed) mu2 ->
    group_ok C (e :: args) = true ->
    forallb (effects_ok C) (e :: args) = true ->
    wt_stmt P C k G (SRequireErr e er args) G (mut_join mu1 mu2)
(** F-Fun, item 3, e F-Mod: os argumentos formam um grupo (R-EFFECTS) e são
    tipados no ambiente do ponto de aplicação; os parâmetros são frescos; o
    corpo é tipado com [κ = mod]. *)
| W_Mod : forall k G ps args body mu1 G' mu2,
    NoDup (map fst ps) ->
    Forall (fun p => fresh P C G (fst p)) ps ->
    Forall (fun p => wf_lty (snd p) = true) ps ->
    args_typed C (k_unck k) G args (map snd ps) mu1 ->
    group_ok C args = true ->
    forallb (effects_ok C) args = true ->
    wt_stmts P C (kmod k) (tenv_of G ps) body G' mu2 ->
    wt_stmt P C k G (SMod ps args body) G (mut_join mu1 mu2)
(** O [_] só ocorre no corpo de um modificador, fora de laços
    (R-PLACEHOLDER) e de [unchecked] ([type/placeholder-unchecked]). *)
| W_Place : forall k G ss rs c G' mu,
    k_mod k = Some (rs, c) ->
    k_loop k = false ->
    k_unck k = false ->
    wt_stmts P C (kplace rs c) G ss G' mu ->
    wt_stmt P C k G (SPlace ss) G mu
(** S-Do com uma chamada externa: os retornos (no máximo um) são
    descartados. *)
| W_Ext : forall k G e0 d f ps rs m ev args xs mu,
    args_typed C (k_unck k) G (e0 :: value_expr ev :: args) (TContract d :: TUint 256 :: ps) mu ->
    forallb decl0_ok ps = true ->
    forallb decl0_ok rs = true ->
    (ev = None \/ m = Payable) ->
    effects_ok C (EExt e0 f ps rs m ev args) = true ->
    (xs = [] \/ List.length xs = List.length rs) ->
    NoDup (somes xs) ->
    Forall (fresh P C G) (somes xs) ->
    wt_stmt P C k G (SExt e0 f ps rs m ev args xs) (tenv_opt G xs rs) (mut_join mu (mut_of m))
(** S-Low: o destino é um [address] (um [address payable] converte); a
    chamada pode alterar o estado ([mut]); o resultado vai para [k]. *)
| W_Low : forall k G kt ea ev mu G',
    args_typed C (k_unck k) G [ea; ev] [TAddress; TUint 256] mu ->
    group_ok C [ea; ev] = true ->
    forallb (effects_ok C) [ea; ev] = true ->
    lt_ok P C G kt G' ->
    wt_stmt P C k G (SLow kt ea ev) G' (mut_join mu MMut)
(** S-Try: a chamada como em T-Ext; os nomes de [returns] (todos ou nenhum)
    são frescos e distintos, com os tipos dos retornos; cada cláusula é
    tipada no ambiente do [try], a de [Error] com o seu nome ligado a
    [string] e a de [Panic] com o seu nome ligado a [uint256]; há ao menos
    uma cláusula. *)
| W_Try : forall k G e0 d f ps rs m ev args rets body cerr cpanic call mu0 G1 mu1 Ge mue Gp mup
    Ga mua,
    args_typed C (k_unck k) G (e0 :: value_expr ev :: args) (TContract d :: TUint 256 :: ps) mu0 ->
    forallb decl0_ok ps = true ->
    forallb decl0_ok rs = true ->
    (ev = None \/ m = Payable) ->
    effects_ok C (EExt e0 f ps rs m ev args) = true ->
    (rets = [] \/ List.length rets = List.length rs) ->
    NoDup (somes rets) ->
    Forall (fresh P C G) (somes rets) ->
    wt_stmts P C k (tenv_opt G rets rs) body G1 mu1 ->
    pfresh P C G cerr ->
    wt_stmts P C k (ebind G cerr) (pbody cerr) Ge mue ->
    pfresh P C G cpanic ->
    wt_stmts P C k (pbind G cpanic) (pbody cpanic) Gp mup ->
    wt_stmts P C k G (opt_body call) Ga mua ->
    (cerr <> None \/ cpanic <> None \/ call <> None) ->
    wt_stmt P C k G (STry e0 f ps rs m ev args rets body cerr cpanic call) G
      (mut_join (mut_join mu0 (mut_of m)) (mut_join mu1 (mut_join mue (mut_join mup mua))))
(** [lv op= e] (ADR 0027) é tipado como [lv = lv op e]: a mesma disciplina de
    efeitos e a mesma mutabilidade; só a ordem de avaliação muda. *)
| W_OpAssign : forall k G op t m lv e tl te kd mu1 mu2,
    lv_type C (k_unck k) G lv tl kd mu1 ->
    assign_ok kd tl te = true ->
    has_type C (k_unck k) G (EBin op t m lv e) te mu2 ->
    effects_ok C (EBin op t m lv e) = true ->
    (eff C (EBin op t m lv e) = true -> is_simple lv = true) ->
    (imm_target C lv = true -> k_ctor k = true) ->
    wt_stmt P C k G (SOpAssign op t m lv e) G (mut_join (mut_join mu1 mu2) (wr kd))

with wt_stmts (P : program) (C : contract)
  : kctx -> tenv -> list stmt -> tenv -> mut -> Prop :=
| WS_Nil : forall k G,
    wt_stmts P C k G [] G MPure
| WS_Cons : forall k G s ss G1 mu1 G2 mu2,
    wt_stmt P C k G s G1 mu1 ->
    wt_stmts P C k G1 ss G2 mu2 ->
    wt_stmts P C k G (s :: ss) G2 (mut_join mu1 mu2).

Scheme wt_stmt_mut := Induction for wt_stmt Sort Prop
with wt_stmts_mut := Induction for wt_stmts Sort Prop.
Combined Scheme wt_mutind from wt_stmt_mut, wt_stmts_mut.

(** ** Declarações *)

(** Parâmetros e retornos: nomes distintos e livres e tipos bem formados.
    Parâmetros e retornos são tipos valor ou referências em memória
    ([decl0_ok]); funções [internal]/[private] também aceitam ponteiros de
    storage como parâmetros (R-STORAGE-RETURN proíbe retornos em storage). Na
    fronteira ABI, as referências em memória viram valores profundos
    (ADR 0013). *)
Definition names_ok (P : program) (C : contract) (ps : list (ident * ty)) : Prop :=
  NoDup (map fst ps) /\ Forall (fun p => name_free P C (fst p) = true) ps.

Definition params_ok (P : program) (C : contract) (ps : list (ident * ty)) : Prop :=
  names_ok P C ps /\ Forall (fun p => decl0_ok (snd p) = true) ps.

Definition param_ty_ok (vis : visibility) (t : ty) : bool :=
  if is_external vis then decl0_ok t else wf_lty t.

Definition ret_ty_ok (vis : visibility) (t : ty) : bool := decl0_ok t.

(** [usaval]: o comando contém sintaticamente [msg.value] (F-Fun, item 6). A
    verificação não atravessa chamadas; os modificadores já estão expandidos
    no corpo, inclusive os argumentos deles ([type/msg-value-modifier-arg]). *)
Fixpoint e_uses_value (e : expr) : bool :=
  match e with
  | EEnv EvValue => true
  | ELit _ _ | EVar _ | EState _ | EEnv _ => false
  | EUn _ _ _ e1 | EConv _ _ e1 | EField e1 _ | ELength e1 | EToMem _ e1 | ENew _ e1
  | EBalance e1 => e_uses_value e1
  | EBin _ _ _ e1 e2 | EAnd e1 e2 | EOr e1 e2 | EIndex e1 e2 | EByteAt _ e1 e2
  | EArrIdx e1 e2 => e_uses_value e1 || e_uses_value e2
  | ECond e0 e1 e2 => e_uses_value e0 || e_uses_value e1 || e_uses_value e2
  | ECall _ args | EStruct _ args | EKeccak _ _ args => existsb e_uses_value args
  | EExt e0 _ _ _ _ ev args =>
      e_uses_value e0 || match ev with Some e1 => e_uses_value e1 | None => false end
      || existsb e_uses_value args
  end.

Definition o_uses_value (o : option expr) : bool :=
  match o with Some e => e_uses_value e | None => false end.

Fixpoint s_uses_value (s : stmt) : bool :=
  match s with
  | SDecl _ _ o | SReturn o => o_uses_value o
  | SAssign lv e | SOpAssign _ _ _ lv e => e_uses_value lv || e_uses_value e
  | SCall _ args _ | SEmit _ args | SRevertErr _ args => existsb e_uses_value args
  | SBlock ss | SUnchecked ss | SPlace ss => existsb s_uses_value ss
  | SIf e s1 s2 => e_uses_value e || s_uses_value s1 || s_uses_value s2
  | SWhile e s1 => e_uses_value e || s_uses_value s1
  | SBreak | SContinue => false
  | SRevert m => o_uses_value m
  | SRequire e m => e_uses_value e || o_uses_value m
  | SAssert e => e_uses_value e
  | SDelete lv | SPop lv => e_uses_value lv
  | SPush lv o => e_uses_value lv || o_uses_value o
  | SRequireErr e _ args => e_uses_value e || existsb e_uses_value args
  | SMod _ args body => existsb e_uses_value args || existsb s_uses_value body
  | SExt e0 _ _ _ _ ev args _ =>
      e_uses_value e0 || o_uses_value ev || existsb e_uses_value args
  | SLow _ ea ev => e_uses_value ea || e_uses_value ev
  | STry e0 _ _ _ _ ev args _ body cerr cpanic call =>
      e_uses_value e0 || o_uses_value ev || existsb e_uses_value args
      || existsb s_uses_value body
      || match cerr with Some (_, b) => existsb s_uses_value b | None => false end
      || match cpanic with Some (_, b) => existsb s_uses_value b | None => false end
      || match call with Some b => existsb s_uses_value b | None => false end
  end.

(** F-Fun, item 6, e as funções [payable]: só funções [public] e
    [external] são [payable] ([type/internal-payable]), e uma função
    [public]/[external] que não é [payable] não usa [msg.value]
    ([type/msg-value-nonpayable]). Funções internas podem ler [msg.value]
    ([Ether: test_internalReadsValue]). *)
Definition fun_value_ok (fd : fun_decl) : bool :=
  (negb (is_payable (fd_mut fd)) || is_external (fd_vis fd)) &&
  (negb (is_external (fd_vis fd)) || is_payable (fd_mut fd)
   || negb (existsb s_uses_value (fd_body fd))).

(** F-Fun. Desde a F13b (ADR 0032), qualquer número de retornos. *)
Definition wt_fun (P : program) (C : contract) (fd : fun_decl) : Prop :=
  names_ok P C (fd_params fd ++ fd_rets fd) /\
  Forall (fun p => param_ty_ok (fd_vis fd) (snd p) = true) (fd_params fd) /\
  Forall (fun p => ret_ty_ok (fd_vis fd) (snd p) = true) (fd_rets fd) /\
  fun_value_ok fd = true /\
  exists G' mu,
    wt_stmts P C (mkK (fd_rets fd) false false false None)
      (tenv_of SMap.empty (fd_params fd ++ fd_rets fd)) (fd_body fd) G' mu /\
    mut_le mu (mut_of (fd_mut fd)) = true.

(** F-Ctor: como uma função [public] sem retornos; um construtor que não é
    [payable] não usa [msg.value] ([type/msg-value-ctor-nonpayable]). *)
Definition wt_ctor (P : program) (C : contract) (cd : ctor_decl) : Prop :=
  params_ok P C (cd_params cd) /\
  (cd_payable cd || negb (existsb s_uses_value (cd_body cd))) = true /\
  exists G' mu,
    wt_stmts P C (mkK [] false false true None) (tenv_of SMap.empty (cd_params cd)) (cd_body cd) G' mu.

(** F-Var. O getter de uma variável pública devolve algum valor
    ([type/getter-all-members-omitted]), e cada retorno é um tipo valor ou
    uma struct que pode estar em memória, sem mapeamentos
    ([type/getter-nested-mapping]). *)
Definition getter_ret_ok (t : ty) : bool := is_value_type t || mem_ok t.

Definition getter_ok (vd : var_decl) : bool :=
  match vd_vis vd with
  | Public =>
      let rs := snd (getter_sig (vd_type vd)) in
      negb (Nat.eqb (List.length rs) 0) && forallb getter_ret_ok rs
  | _ => true
  end.

Definition wt_var (C : contract) (vd : var_decl) : Prop :=
  wf_ty (vd_type vd) = true /\
  ext_only (vd_vis vd) = false /\
  getter_ok vd = true /\
  (vd_immut vd = true -> is_word (vd_type vd) = true) /\
  match vd_init vd with
  | None => True
  | Some e =>
      is_value_type (vd_type vd) = true /\
      (exists mu, has_type C false SMap.empty e (vd_type vd) mu) /\
      effects_ok C e = true
  end.

Definition member_names (C : contract) : list ident :=
  map vd_name (c_vars C) ++ map fd_name (c_funs C)
  ++ map ev_name (c_events C) ++ map er_name (c_errors C).

(** Eventos e erros (ADR 0014): parâmetros de tipo valor ou referências em
    memória sem mapeamentos, e no máximo três parâmetros [indexed]
    ([type/four-indexed], [type/event-param-mapping]). *)
Definition wt_event (ed : event_decl) : Prop :=
  Forall (fun p => decl0_ok (fst p) = true) (ev_params ed) /\
  List.length (filter snd (ev_params ed)) <= 3.

Definition wt_error (ed : error_decl) : Prop :=
  Forall (fun t => decl0_ok t = true) (er_params ed).

(** F-Recv e F-Fb: [receive] e [fallback] são funções [external] sem
    parâmetros nem retornos; [receive] é [payable], e [fallback] pode ser
    ([type/receive-nonpayable], R-FALLBACK-ARGS). *)
Definition alt_ok (P : program) (C : contract) (o : option fun_decl) (recv : bool) : Prop :=
  match o with
  | None => True
  | Some fd =>
      wt_fun P C fd /\ fd_params fd = [] /\ fd_rets fd = [] /\ fd_vis fd = External /\
      (if recv then fd_mut fd = Payable else fd_mut fd = Payable \/ fd_mut fd = Nonpayable)
  end.

(** F-Contrato: membros (inclusive eventos e erros) com nomes distintos entre
    si (sem sobrecarga, R-OVERLOAD) e distintos dos nomes de contratos. *)
Definition wt_contract (P : program) (C : contract) : Prop :=
  NoDup (member_names C) /\
  Forall (fun x => find_contract P x = None) (member_names C) /\
  Forall (wt_var C) (c_vars C) /\
  Forall (wt_fun P C) (c_funs C) /\
  Forall wt_event (c_events C) /\
  Forall wt_error (c_errors C) /\
  match c_ctor C with
  | None => True
  | Some cd => wt_ctor P C cd
  end /\
  alt_ok P C (c_receive C) true /\
  alt_ok P C (c_fallback C) false.

Definition wt_program (P : program) : Prop :=
  NoDup (map c_name P) /\ Forall (wt_contract P) P.
