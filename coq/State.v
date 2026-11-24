(** * State — storage, estado global, contexto do quadro e lugares

    Seções "Storage", "Estado global, contexto e resultados", "Operações de
    storage" e "Lugares" da especificação, restritas ao M1 (sem heap, saldos
    nem log). *)

From Stdlib Require Import ZArith String List Bool.
From SolPbt Require Import Maps Syntax Values.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Valores de storage

    [SMap vt K] é um mapeamento cujos valores têm tipo [vt]; [SStruct] é uma
    struct; [SFix τ n E] e [SDyn τ n E] são arrays fixos e dinâmicos com
    comprimento [n] e elementos esparsos [E]. Chaves e posições ausentes valem
    o padrão do tipo dos elementos. [E] pode ter entradas em posições [>= n]
    (seção "Storage" da especificação). *)
Inductive sval : Type :=
| SVal (v : value)
| SMap (vt : ty) (m : ZMap.t sval)
| SStruct (fs : list sval)
| SFix (et : ty) (n : Z) (m : ZMap.t sval)
| SDyn (et : ty) (n : Z) (m : ZMap.t sval).

Fixpoint zero_sv (t : ty) : sval :=
  match t with
  | TMapping _ v => SMap v ZMap.empty
  | TStruct _ fs => SStruct (map zero_sv fs)
  | TArray et n => SFix et n ZMap.empty
  | TDArray et => SDyn et 0 ZMap.empty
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

(** Um seletor aplicado a um valor de storage. *)
Definition step (sv : sval) (k : selector) : option sval :=
  match sv, k with
  | SMap vt m, SelKey z => Some (get_or_zero vt m z)
  | SStruct fs, SelField i => nth_error fs i
  | SFix et _ m, SelIdx i | SDyn et _ m, SelIdx i => Some (get_or_zero et m i)
  | _, _ => None
  end.

Fixpoint replace_nth {A : Type} (l : list A) (i : nat) (x : A) : list A :=
  match l, i with
  | [], _ => []
  | _ :: l', O => x :: l'
  | y :: l', S i' => y :: replace_nth l' i' x
  end.

(** Substitui o componente selecionado por [k]. *)
Definition put (sv : sval) (k : selector) (x : sval) : option sval :=
  match sv, k with
  | SMap vt m, SelKey z => Some (SMap vt (ZMap.set m z x))
  | SStruct fs, SelField i => Some (SStruct (replace_nth fs i x))
  | SFix et n m, SelIdx i => Some (SFix et n (ZMap.set m i x))
  | SDyn et n m, SelIdx i => Some (SDyn et n (ZMap.set m i x))
  | _, _ => None
  end.

(** [lê]: segue os seletores a partir de um valor de storage. *)
Fixpoint read_sv (sv : sval) (ks : list selector) : option sval :=
  match ks with
  | [] => Some sv
  | k :: ks' =>
      match step sv k with
      | Some sv1 => read_sv sv1 ks'
      | None => None
      end
  end.

(** Atualização funcional do valor no fim do caminho por [f]. *)
Fixpoint update_sv (sv : sval) (ks : list selector) (f : sval -> option sval)
    : option sval :=
  match ks with
  | [] => f sv
  | k :: ks' =>
      match step sv k with
      | Some sv1 =>
          match update_sv sv1 ks' f with
          | Some sv1' => put sv k sv1'
          | None => None
          end
      | None => None
      end
  end.

(** [escreve] de um valor escalar no fim do caminho. *)
Definition write_leaf (v : value) (old : sval) : option sval :=
  match old with SVal _ => Some (SVal v) | _ => None end.

Definition write_sv (sv : sval) (ks : list selector) (v : value) : option sval :=
  update_sv sv ks (write_leaf v).

(** [limpa] ([delete] e [pop]): zera tudo, exceto o conteúdo de mapeamentos. Num
    array dinâmico, o comprimento vai a zero, e as posições além do comprimento
    antigo ficam como estão. *)
Fixpoint clear_sv (sv : sval) : sval :=
  match sv with
  | SVal (VBool _) => SVal (VBool false)
  | SVal _ => SVal (VInt 0)
  | SMap vt m => SMap vt m
  | SStruct fs => SStruct (map clear_sv fs)
  | SFix et n m => SFix et n (ZMap.mapi (fun _ x => Some (clear_sv x)) m)
  | SDyn et n m =>
      SDyn et 0 (ZMap.mapi (fun i x => Some (if i <? n then clear_sv x else x)) m)
  end.

(** Cópia de um valor de storage sem as posições além do comprimento dos
    arrays: é [atrib] sobre o valor padrão. *)
Fixpoint copy_sv (y : sval) : sval :=
  match y with
  | SStruct fs => SStruct (map copy_sv fs)
  | SFix et n s => SFix et n (ZMap.mapi (fun i x => if i <? n then Some (copy_sv x) else None) s)
  | SDyn et n s => SDyn et n (ZMap.mapi (fun i x => if i <? n then Some (copy_sv x) else None) s)
  | _ => y
  end.

(** [atrib(τ, sv, d)]: grava o valor da origem [src] sobre [old], componente a
    componente. Encolher um array dinâmico zera o excedente; posições além dos
    dois comprimentos ficam como estão (seção "Operações de storage"). *)
Fixpoint assign_sv (old src : sval) : sval :=
  match old, src with
  | SStruct olds, SStruct srcs =>
      SStruct ((fix go (l1 l2 : list sval) : list sval :=
                  match l1, l2 with
                  | a :: l1', b :: l2' => assign_sv a b :: go l1' l2'
                  | _, _ => []
                  end) olds srcs)
  | SFix et n m, SFix _ _ s =>
      SFix et n (ZMap.union
        (ZMap.mapi (fun i x => Some (if i <? n then assign_sv x (get_or_zero et s i) else x)) m)
        (ZMap.mapi (fun i y =>
           if (i <? n) && match ZMap.get m i with Some _ => false | None => true end
           then Some (copy_sv y) else None) s))
  | SDyn et n m, SDyn _ k s =>
      SDyn et k (ZMap.union
        (ZMap.mapi (fun i x =>
           Some (if i <? k then assign_sv x (get_or_zero et s i)
                 else if i <? n then clear_sv x else x)) m)
        (ZMap.mapi (fun i y =>
           if (i <? k) && match ZMap.get m i with Some _ => false | None => true end
           then Some (copy_sv y) else None) s))
  | _, _ => src
  end.

(** Gravação num alvo de storage: um valor escalar substitui o antigo; um
    valor de tipo referência é copiado com [atrib]. Mapeamentos não são
    atribuíveis. *)
Definition store_into (src old : sval) : option sval :=
  match old, src with
  | SVal _, SVal v => Some (SVal v)
  | SMap _ _, _ | SVal _, _ => None
  | _, SVal _ | _, SMap _ _ => None
  | _, _ => Some (assign_sv old src)
  end.

(** [push]: o comprimento cresce sem zerar a posição nova; com valor, ela
    recebe [atrib]. Como no gerador via-IR, [push] num array com [2^64]
    elementos ou mais reverte com [Panic(0x41)] ([Some None]); o gerador
    legado não verifica, mas o caso exige [2^64] chamadas (ADR 0011). [pop]:
    [Some None] num array vazio ([Panic(0x31)]). *)
Definition push_sv (src : option sval) (sv : sval) : option (option sval) :=
  match sv with
  | SDyn et n m =>
      if n <? 2 ^ 64 then
        match src with
        | None => Some (Some (SDyn et (n + 1) m))
        | Some y =>
            Some (Some (SDyn et (n + 1) (ZMap.set m n (assign_sv (get_or_zero et m n) y))))
        end
      else Some None
  | _ => None
  end.

Definition pop_sv (sv : sval) : option (option sval) :=
  match sv with
  | SDyn et n m =>
      if n <=? 0 then Some None
      else Some (Some (SDyn et (n - 1) (ZMap.set m (n - 1) (clear_sv (get_or_zero et m (n - 1))))))
  | _ => None
  end.

(** [len] de um array. *)
Definition sv_length (sv : sval) : option Z :=
  match sv with
  | SFix _ n _ | SDyn _ n _ => Some n
  | _ => None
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

Definition update_storage (sg : state) (a : Z) (s : ident) (ks : list selector)
    (f : sval -> option sval) : option state :=
  match ZMap.get sg a with
  | Some acc =>
      match SMap.get (acc_store acc) s with
      | Some sv =>
          match update_sv sv ks f with
          | Some sv' =>
              Some (ZMap.set sg a (mkAccount (acc_code acc)
                                             (SMap.set (acc_store acc) s sv')))
          | None => None
          end
      | None => None
      end
  | None => None
  end.

Definition write_storage (sg : state) (a : Z) (s : ident) (ks : list selector)
    (v : value) : option state :=
  update_storage sg a s ks (write_leaf v).

(** ** Lugares

    $\lambda ::= \mathsf{var}(x) \mid \mathsf{st}(p)$. *)
Inductive place : Type :=
| PVar (x : ident)
| PSt (s : ident) (ks : list selector).

(** [carrega]: o conteúdo de um lugar. Um valor de storage escalar é lido;
    um valor de tipo referência vale o seu próprio caminho (não há cópia ao
    ler). A árvore de storage determina o caso, o que dispensa o tipo anotado
    de [e]. *)
Definition load (F : frame) (rho : locals) (sg : state) (l : place) : option value :=
  match l with
  | PVar x => SMap.get rho x
  | PSt s ks =>
      match read_storage sg (fr_this F) s ks with
      | Some (SVal v) => Some v
      | Some _ => Some (VPtr s ks)
      | None => None
      end
  end.

(** O valor de storage que [v] grava: o próprio valor escalar, ou o valor
    para onde aponta um caminho (cópia de storage para storage). *)
Definition src_sval (F : frame) (sg : state) (v : value) : option sval :=
  match v with
  | VPtr s ks => read_storage sg (fr_this F) s ks
  | _ => Some (SVal v)
  end.

(** [grava] (no M1 não há modo estático). Numa local, o valor é ligado (um
    ponteiro de storage é reapontado); num alvo de storage, o valor escalar é
    escrito, ou o valor de tipo referência é copiado. *)
Definition store (F : frame) (rho : locals) (sg : state) (l : place) (v : value)
    : option (locals * state) :=
  match l with
  | PVar x => Some (SMap.set rho x v, sg)
  | PSt s ks =>
      match src_sval F sg v with
      | Some src =>
          match update_storage sg (fr_this F) s ks (store_into src) with
          | Some sg' => Some (rho, sg')
          | None => None
          end
      | None => None
      end
  end.

(** [apaga]: numa local de tipo valor, o padrão; num alvo de storage, [limpa]. *)
Definition clear_value (v : value) : value :=
  match v with VBool _ => VBool false | _ => VInt 0 end.

Definition delete (F : frame) (rho : locals) (sg : state) (l : place)
    : option (locals * state) :=
  match l with
  | PVar x =>
      match SMap.get rho x with
      | Some v => Some (SMap.set rho x (clear_value v), sg)
      | None => None
      end
  | PSt s ks =>
      match update_storage sg (fr_this F) s ks (fun old => Some (clear_sv old)) with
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

(** Componentes que o getter de uma struct omite: arrays e mapeamentos. *)
Definition getter_skips (t : ty) : bool :=
  match t with TMapping _ _ | TArray _ _ | TDArray _ => true | _ => false end.

(** [G(τ)]: parâmetros e retornos do getter de uma variável de tipo [τ] (seção
    "Getters"): uma chave por nível de mapeamento, um índice [uint256] por
    nível de array, e os campos de uma struct, exceto arrays e mapeamentos. *)
Fixpoint getter_sig (t : ty) : list ty * list ty :=
  match t with
  | TMapping k v => let (ps, rs) := getter_sig v in (k :: ps, rs)
  | TArray et _ | TDArray et => let (ps, rs) := getter_sig et in (TUint 256 :: ps, rs)
  | TStruct _ fs => ([], filter (fun t1 => negb (getter_skips t1)) fs)
  | _ => ([], [t])
  end.

Fixpoint struct_getter_vals (ts : list ty) (svs : list sval) : option (list value) :=
  match ts, svs with
  | [], [] => Some []
  | t :: ts', sv :: svs' =>
      match struct_getter_vals ts' svs' with
      | Some vs =>
          if getter_skips t then Some vs
          else match sv with SVal v => Some (v :: vs) | _ => None end
      | None => None
      end
  | _, _ => None
  end.

(** O resultado do getter de uma variável de tipo [t], com valor [sv], para os
    argumentos [vs]. Argumentos fora dos tipos revertem sem dados (ABI), e
    um índice fora do comprimento atual também: o getter gerado pelo solc não
    usa [Panic(0x32)] ([test_getterOutOfRange]). [None] só para valores de
    storage que não são do tipo [t]. *)
Fixpoint getter_read (t : ty) (sv : sval) (vs : list value) : option (xres (list value)) :=
  match t, vs with
  | TMapping kt vt, a :: vs' =>
      if vtype_ok kt a then
        match key_of a with
        | Some z =>
            match step sv (SelKey z) with
            | Some sv1 => getter_read vt sv1 vs'
            | None => None
            end
        | None => None
        end
      else Some (XRev RNone)
  | TArray et _, a :: vs' | TDArray et, a :: vs' =>
      match a with
      | VInt i =>
          if fits (TUint 256) i then
            match sv_length sv with
            | Some n =>
                if i <? n then
                  match step sv (SelIdx i) with
                  | Some sv1 => getter_read et sv1 vs'
                  | None => None
                  end
                else Some (XRev RNone)
            | None => None
            end
          else Some (XRev RNone)
      | _ => Some (XRev RNone)
      end
  | TStruct _ fs, [] =>
      match sv with
      | SStruct svs => option_map XOk (struct_getter_vals fs svs)
      | _ => None
      end
  | (TMapping _ _ | TArray _ _ | TDArray _), [] => Some (XRev RNone)
  | _, [] => match sv with SVal v => Some (XOk [v]) | _ => None end
  | _, _ :: _ => Some (XRev RNone)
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
