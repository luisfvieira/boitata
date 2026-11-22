(** * State — storage, estado global, contexto do quadro e lugares

    Seções "Storage", "Estado global, contexto e resultados", "Operações de
    storage" e "Lugares" da especificação, restritas ao M1 (sem heap, saldos
    nem log). *)

From Stdlib Require Import ZArith String List Bool.
From SolPbt Require Import Maps Syntax Values.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Valores de storage

    [SMap vt K] é um mapeamento cujos valores têm tipo [vt]; chaves ausentes
    valem o padrão de [vt]. *)
Inductive sval : Type :=
| SVal (v : value)
| SMap (vt : ty) (m : ZMap.t sval).

Definition zero_sv (t : ty) : sval :=
  match t with
  | TMapping _ v => SMap v ZMap.empty
  | _ => SVal (zero_value t)
  end.

Definition storage : Type := SMap.t sval.

Record account : Type := mkAccount {
  acc_code : option ident;   (** [None]: sem código (EOA, ou contrato em construção) *)
  acc_store : storage
}.

(** $\sigma = A : \mathit{Addr} \rightharpoonup \mathit{acc}$. *)
Definition state : Type := ZMap.t account.

Record block : Type := mkBlock {
  blk_timestamp : Z;
  blk_number : Z;
  blk_prevrandao : Z
}.

(** $\Phi = \langle \mathit{this}, C, \mathit{sender}, \mathit{blk} \rangle$; [value] e
    [static] ficam para depois do M1. *)
Record frame : Type := mkFrame {
  fr_this : Z;
  fr_contract : contract;
  fr_sender : Z;
  fr_block : block
}.

Definition locals : Type := SMap.t value.

Definition env_value (F : frame) (a : env_var) : value :=
  match a with
  | EvSender => VInt (fr_sender F)
  | EvTimestamp => VInt (blk_timestamp (fr_block F))
  | EvNumber => VInt (blk_number (fr_block F))
  | EvPrevrandao => VInt (blk_prevrandao (fr_block F))
  end.

(** ** Operações de storage *)

Definition get_or_zero (vt : ty) (m : ZMap.t sval) (k : Z) : sval :=
  match ZMap.get m k with
  | Some sv => sv
  | None => zero_sv vt
  end.

(** [lê]: segue os seletores a partir de um valor de storage. *)
Fixpoint read_sv (sv : sval) (ks : list selector) : option sval :=
  match ks with
  | [] => Some sv
  | SelKey k :: ks' =>
      match sv with
      | SMap vt m => read_sv (get_or_zero vt m k) ks'
      | SVal _ => None
      end
  end.

(** [escreve]: atualização funcional de um valor escalar no fim do caminho. *)
Fixpoint write_sv (sv : sval) (ks : list selector) (v : value) : option sval :=
  match ks with
  | [] =>
      match sv with
      | SVal _ => Some (SVal v)
      | SMap _ _ => None
      end
  | SelKey k :: ks' =>
      match sv with
      | SMap vt m =>
          match write_sv (get_or_zero vt m k) ks' v with
          | Some sv' => Some (SMap vt (ZMap.set m k sv'))
          | None => None
          end
      | SVal _ => None
      end
  end.

Definition read_storage (sg : state) (a : Z) (s : ident) (ks : list selector)
    : option sval :=
  match ZMap.get sg a with
  | Some acc =>
      match SMap.get (acc_store acc) s with
      | Some sv => read_sv sv ks
      | None => None
      end
  | None => None
  end.

Definition write_storage (sg : state) (a : Z) (s : ident) (ks : list selector)
    (v : value) : option state :=
  match ZMap.get sg a with
  | Some acc =>
      match SMap.get (acc_store acc) s with
      | Some sv =>
          match write_sv sv ks v with
          | Some sv' =>
              Some (ZMap.set sg a (mkAccount (acc_code acc)
                                             (SMap.set (acc_store acc) s sv')))
          | None => None
          end
      | None => None
      end
  | None => None
  end.

(** ** Lugares

    $\lambda ::= \mathsf{var}(x) \mid \mathsf{st}(p)$. *)
Inductive place : Type :=
| PVar (x : ident)
| PSt (s : ident) (ks : list selector).

(** [carrega]: o conteúdo de um lugar. Um valor de storage escalar é lido;
    um mapeamento vale o seu próprio caminho (não há cópia ao ler). A árvore
    de storage determina o caso, o que dispensa o tipo anotado de [e]. *)
Definition load (F : frame) (rho : locals) (sg : state) (l : place) : option value :=
  match l with
  | PVar x => SMap.get rho x
  | PSt s ks =>
      match read_storage sg (fr_this F) s ks with
      | Some (SVal v) => Some v
      | Some (SMap _ _) => Some (VPtr s ks)
      | None => None
      end
  end.

(** [grava] para tipos valor (no M1 não há modo estático). *)
Definition store (F : frame) (rho : locals) (sg : state) (l : place) (v : value)
    : option (locals * state) :=
  match l with
  | PVar x => Some (SMap.set rho x v, sg)
  | PSt s ks =>
      match write_storage sg (fr_this F) s ks v with
      | Some sg' => Some (rho, sg')
      | None => None
      end
  end.

(** ** Resultados de comandos

    $o ::= \mathsf{norm} \mid \mathsf{brk} \mid \mathsf{cont} \mid \mathsf{ret} \mid
    \mathsf{rev}(\varepsilon)$. *)
Inductive outcome : Type :=
| ONorm
| OBrk
| OCont
| ORet
| ORev (e : revdata).

(** Como um laço trata o resultado do corpo que o encerra (S-WhileSai). *)
Definition loop_exit (o : outcome) : option outcome :=
  match o with
  | OBrk => Some ONorm
  | ORet => Some ORet
  | ORev e => Some (ORev e)
  | ONorm | OCont => None
  end.

Lemma loop_exit_none : forall o, loop_exit o = None -> o = ONorm \/ o = OCont.
Proof. intros [] H; simpl in H; try discriminate; auto. Qed.

(** ** Ligação de parâmetros e retornos *)

Fixpoint bind_params (rho : locals) (ps : list (ident * ty)) (vs : list value)
    : option locals :=
  match ps, vs with
  | [], [] => Some rho
  | (x, _) :: ps', v :: vs' => bind_params (SMap.set rho x v) ps' vs'
  | _, _ => None
  end.

Fixpoint bind_zero (rho : locals) (rs : list (ident * ty)) : locals :=
  match rs with
  | [] => rho
  | (y, t) :: rs' => bind_zero (SMap.set rho y (zero_value t)) rs'
  end.

(** Ambiente inicial de uma chamada: parâmetros, depois retornos zerados. *)
Definition init_locals (ps rs : list (ident * ty)) (vs : list value) : option locals :=
  match bind_params SMap.empty ps vs with
  | Some rho => Some (bind_zero rho rs)
  | None => None
  end.

Fixpoint get_rets (rho : locals) (rs : list (ident * ty)) : option (list value) :=
  match rs with
  | [] => Some []
  | (y, _) :: rs' =>
      match SMap.get rho y, get_rets rho rs' with
      | Some v, Some vs => Some (v :: vs)
      | _, _ => None
      end
  end.

(** ** Storage inicial de um contrato *)

Fixpoint default_storage (vs : list var_decl) : storage :=
  match vs with
  | [] => SMap.empty
  | vd :: vs' => SMap.set (default_storage vs') (vd_name vd) (zero_sv (vd_type vd))
  end.

(** Parâmetros do construtor (nenhum, se não houver construtor). *)
Definition ctor_params (C : contract) : list (ident * ty) :=
  match c_ctor C with
  | Some cd => cd_params cd
  | None => []
  end.

(** ** Despacho externo

    A interface externa de um contrato: funções [public]/[external] e os
    getters das variáveis [public] (seção "Getters"). Como não há sobrecarga
    (R-OVERLOAD), o nome identifica a entrada, e o despacho por assinatura
    canônica se reduz a ele mais a validação dos argumentos. *)
Inductive entry : Type :=
| EntFun (fd : fun_decl)
| EntGetter (vd : var_decl).

Definition is_external (v : visibility) : bool :=
  match v with Public | External => true | Internal | Private => false end.

Definition dispatch (C : contract) (f : ident) : option entry :=
  match find_fun (c_funs C) f with
  | Some fd => if is_external (fd_vis fd) then Some (EntFun fd) else None
  | None =>
      match find_var (c_vars C) f with
      | Some vd =>
          match vd_vis vd with Public => Some (EntGetter vd) | _ => None end
      | None => None
      end
  end.

(** Validação abstrata da ABI ([trad]): cada argumento deve ser um valor do
    tipo do parâmetro. *)
Fixpoint args_ok (ps : list (ident * ty)) (vs : list value) : bool :=
  match ps, vs with
  | [], [] => true
  | (_, t) :: ps', v :: vs' => vtype_ok t v && args_ok ps' vs'
  | _, _ => false
  end.

(** Caminho lido por um getter: uma chave por nível de mapeamento. *)
Fixpoint getter_path (t : ty) (vs : list value) : option (list selector) :=
  match t, vs with
  | TMapping k v, a :: vs' =>
      if vtype_ok k a then
        match key_of a, getter_path v vs' with
        | Some z, Some ks => Some (SelKey z :: ks)
        | _, _ => None
        end
      else None
  | TMapping _ _, [] => None
  | _, [] => Some []
  | _, _ :: _ => None
  end.

(** ** Transações *)

Inductive tx : Type :=
| TxCall (from to : Z) (f : ident) (args : list value) (b : block)
| TxDeploy (from addr : Z) (c : ident) (args : list value) (b : block).

Inductive tx_result : Type :=
| TxSuccess (rets : list value)
| TxReverted (e : revdata)
| TxInvalid.

Definition valid_addr (a : Z) : bool := fits_uint addr_bits a.

Definition valid_block (b : block) : bool :=
  fits_uint 256 (blk_timestamp b) && fits_uint 256 (blk_number b)
  && fits_uint 256 (blk_prevrandao b).

Definition has_code (sg : state) (a : Z) : bool :=
  match ZMap.get sg a with
  | Some acc => match acc_code acc with Some _ => true | None => false end
  | None => false
  end.

(** Remetente e bloco válidos, remetente sem código (seção "Validade"). *)
Definition tx_valid_common (sg : state) (from : Z) (b : block) : bool :=
  valid_addr from && valid_block b && negb (has_code sg from).

Lemma has_code_true : forall sg a acc cn,
  ZMap.get sg a = Some acc -> acc_code acc = Some cn -> has_code sg a = true.
Proof. intros. unfold has_code. now rewrite H, H0. Qed.

Definition set_code (sg : state) (a : Z) (c : ident) : state :=
  match ZMap.get sg a with
  | Some acc => ZMap.set sg a (mkAccount (Some c) (acc_store acc))
  | None => sg
  end.
