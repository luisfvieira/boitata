(** * State — storage, estado global, contexto do quadro e lugares

    Seções "Storage", "Estado global, contexto e resultados", "Operações de
    storage", "Memória" e "Lugares" da especificação, sem saldos nem log. *)

From Stdlib Require Import ZArith String List Bool Lia.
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
  acc_store : storage;
  acc_balance : Z            (** saldo em wei (ADR 0017) *)
}.

(** $\sigma = A : \mathit{Addr} \rightharpoonup \mathit{acc}$. *)
Definition state : Type := ZMap.t account.

Record block : Type := mkBlock {
  blk_timestamp : Z;
  blk_number : Z;
  blk_prevrandao : Z
}.

(** $\Phi = \langle \mathit{this}, C, \mathit{sender}, \mathit{value},
    \mathit{static}, \mathit{blk} \rangle$. Em modo estático ([STATICCALL],
    ADR 0018), escritas em storage, eventos e transferências de valor
    revertem. *)
Record frame : Type := mkFrame {
  fr_this : Z;
  fr_contract : contract;
  fr_sender : Z;
  fr_value : Z;
  fr_static : bool;
  fr_block : block
}.

Definition locals : Type := SMap.t value.

(** ** Memória (seção "Memória" da especificação, ADR 0012)

    Um objeto em memória guarda o seu tipo (o tipo em storage da struct ou do
    array) e os seus componentes; componentes de tipo referência são
    referências. O comprimento de um array em memória é fixo. A alocação é
    determinística: [h_next] é a próxima referência livre. *)
Inductive hobj : Type := HObj (t : ty) (vs : list value).

Record heap : Type := mkHeap {
  h_next : Z;
  h_objs : ZMap.t hobj
}.

Definition empty_heap : heap := mkHeap 0 ZMap.empty.

Definition h_get (h : heap) (r : Z) : option hobj := ZMap.get (h_objs h) r.

Definition h_set (h : heap) (r : Z) (o : hobj) : heap :=
  mkHeap (h_next h) (ZMap.set (h_objs h) r o).

(** [novo]: o objeto [o] na próxima referência livre. *)
Definition h_alloc (o : hobj) (h : heap) : Z * heap :=
  (h_next h, mkHeap (h_next h + 1) (ZMap.set (h_objs h) (h_next h) o)).

(** Um evento emitido: o emissor, o nome do evento e os argumentos como
    valores profundos (ADR 0014). *)
Record log_entry : Type := mkLog {
  log_addr : Z;
  log_event : ident;
  log_args : list dval
}.

(** $\Sigma = (h, \sigma)$: o estado dos juízos de uma transação. [ms_log] é
    o log da transação, em ordem de emissão: o log global [L] da
    especificação é a concatenação dos logs das transações bem-sucedidas
    (ADR 0014). *)
Record mstate : Type := mkMS {
  ms_heap : heap;
  ms_st : state;
  ms_log : list log_entry
}.

(** [aloca(τ, zero(τ))]: objetos novos zerados para o tipo em storage [t],
    os componentes antes do objeto que os contém. Cada elemento de tipo
    referência é um objeto próprio ([test_distinctElements]). *)
Fixpoint alloc_zero (t : ty) (h : heap) : value * heap :=
  match t with
  | TStruct _ fs =>
      let '(vs, h1) :=
        (fix go (l : list ty) (h : heap) : list value * heap :=
           match l with
           | [] => ([], h)
           | t1 :: l' =>
               let '(v, h1) := alloc_zero t1 h in
               let '(vs, h2) := go l' h1 in (v :: vs, h2)
           end) fs h in
      let '(r, h2) := h_alloc (HObj t vs) h1 in (VRef r, h2)
  | TArray et n =>
      let '(vs, h1) :=
        (fix go (k : nat) (h : heap) : list value * heap :=
           match k with
           | O => ([], h)
           | S k' =>
               let '(v, h1) := alloc_zero et h in
               let '(vs, h2) := go k' h1 in (v :: vs, h2)
           end) (Z.to_nat n) h in
      let '(r, h2) := h_alloc (HObj t vs) h1 in (VRef r, h2)
  | TDArray _ => let '(r, h1) := h_alloc (HObj t []) h in (VRef r, h1)
  | _ => (zero_value t, h)
  end.

(** [k] elementos zerados de tipo [et] (o laço interno de [alloc_zero]). *)
Definition alloc_zeros (et : ty) : nat -> heap -> list value * heap :=
  fix go (k : nat) (h : heap) : list value * heap :=
    match k with
    | O => ([], h)
    | S k' =>
        let '(v, h1) := alloc_zero et h in
        let '(vs, h2) := go k' h1 in (v :: vs, h2)
    end.

(** E-New: [new et[](n)], um array dinâmico com [n] elementos zerados, se
    [n < 2^64] ([alloc_ok]); senão, [Panic(0x41)]. *)
Definition alloc_new (et : ty) (n : Z) (h : heap) : value * heap :=
  let '(vs, h1) := alloc_zeros et (Z.to_nat n) h in
  let '(r, h2) := h_alloc (HObj (TDArray et) vs) h1 in (VRef r, h2).

Definition alloc_ok (n : Z) : bool := n <? 2 ^ 64.

(** O valor inicial de uma local sem inicializador: o padrão de um tipo
    valor, ou um objeto novo zerado para um tipo em memória (S-Decl0). *)
Definition local_zero (t : ty) (h : heap) : value * heap :=
  match t with
  | TMem t1 => alloc_zero t1 h
  | _ => (zero_value t, h)
  end.

(** Custo de [alloc_zero t], cobrado pelo interpretador em fuel (seção
    "Fidelidade", item "Alocação de memória"). *)
Fixpoint zero_cost (t : ty) : Z :=
  match t with
  | TStruct _ fs =>
      1 + (fix go (l : list ty) : Z :=
             match l with [] => 0 | t1 :: l' => zero_cost t1 + go l' end) fs
  | TArray et n => 1 + n * zero_cost et
  | _ => 1
  end.

Definition local_cost (t : ty) : Z :=
  match t with TMem t1 => zero_cost t1 | _ => 1 end.

Definition new_cost (et : ty) (n : Z) : Z := 1 + n * zero_cost et.

(** As provas reescrevem estas funções pelos seus resultados, sem expandi-las. *)
Arguments h_alloc : simpl never.
Arguments alloc_new : simpl never.
Arguments alloc_ok : simpl never.
Arguments local_zero : simpl never.
Arguments new_cost : simpl never.

Definition env_value (F : frame) (a : env_var) : value :=
  match a with
  | EvSender => VInt (fr_sender F)
  | EvTimestamp => VInt (blk_timestamp (fr_block F))
  | EvNumber => VInt (blk_number (fr_block F))
  | EvPrevrandao => VInt (blk_prevrandao (fr_block F))
  | EvValue => VInt (fr_value F)
  | EvThis => VInt (fr_this F)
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
  | SVal (VStr _) => SVal (VStr EmptyString)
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

(** ** Cópias entre storage e memória *)

(** [aloca(τ, prof_S(sv))]: a cópia para a memória do valor de storage [sv],
    de tipo [t] (cópia profunda, [test_copies]). *)
Fixpoint alloc_sv (t : ty) (sv : sval) (h : heap) : option (value * heap) :=
  match t, sv with
  | TStruct _ fs, SStruct svs =>
      match (fix go (l : list ty) (svs : list sval) (h : heap)
               : option (list value * heap) :=
               match l, svs with
               | [], [] => Some ([], h)
               | t1 :: l', sv1 :: svs' =>
                   match alloc_sv t1 sv1 h with
                   | Some (v, h1) =>
                       match go l' svs' h1 with
                       | Some (vs, h2) => Some (v :: vs, h2)
                       | None => None
                       end
                   | None => None
                   end
               | _, _ => None
               end) fs svs h with
      | Some (vs, h1) => let '(r, h2) := h_alloc (HObj t vs) h1 in Some (VRef r, h2)
      | None => None
      end
  | TArray et _, SFix _ n m | TDArray et, SDyn _ n m =>
      match (fix go (k : nat) (i : Z) (h : heap) : option (list value * heap) :=
               match k with
               | O => Some ([], h)
               | S k' =>
                   match alloc_sv et (get_or_zero et m i) h with
                   | Some (v, h1) =>
                       match go k' (i + 1) h1 with
                       | Some (vs, h2) => Some (v :: vs, h2)
                       | None => None
                       end
                   | None => None
                   end
               end) (Z.to_nat n) 0 h with
      | Some (vs, h1) => let '(r, h2) := h_alloc (HObj t vs) h1 in Some (VRef r, h2)
      | None => None
      end
  | _, SVal v => Some (v, h)
  | _, _ => None
  end.

(** Custo de [alloc_sv t sv], calculado sobre a árvore esparsa: as posições
    ausentes de um array custam o padrão, sem ser percorridas. *)
Fixpoint sv_cost (t : ty) (sv : sval) : Z :=
  match t, sv with
  | TStruct _ fs, SStruct svs =>
      1 + (fix go (l : list ty) (svs : list sval) : Z :=
             match l, svs with
             | t1 :: l', sv1 :: svs' => sv_cost t1 sv1 + go l' svs'
             | _, _ => 0
             end) fs svs
  | TArray et _, SFix _ n m | TDArray et, SDyn _ n m =>
      1 + n * zero_cost et
        + ZMap.sum (fun i x => if (0 <=? i) && (i <? n) then sv_cost et x else 0) m
  | _, _ => 1
  end.

Fixpoint zmap_of_list {A : Type} (i : Z) (l : list A) : ZMap.t A :=
  match l with
  | [] => ZMap.empty
  | x :: l' => ZMap.set (zmap_of_list (i + 1) l') i x
  end.

(** [prof]: o valor de storage que um valor [v] de tipo [t] em memória
    representa, seguindo as referências (para a cópia de memória para
    storage). *)
Fixpoint mem_sv (h : heap) (t : ty) (v : value) : option sval :=
  match t with
  | TStruct _ fs =>
      match v with
      | VRef r =>
          match h_get h r with
          | Some (HObj _ vs) =>
              match (fix go (l : list ty) (vs : list value) : option (list sval) :=
                       match l, vs with
                       | [], [] => Some []
                       | t1 :: l', v1 :: vs' =>
                           match mem_sv h t1 v1, go l' vs' with
                           | Some sv1, Some svs => Some (sv1 :: svs)
                           | _, _ => None
                           end
                       | _, _ => None
                       end) fs vs with
              | Some svs => Some (SStruct svs)
              | None => None
              end
          | None => None
          end
      | _ => None
      end
  | TArray et _ | TDArray et =>
      match v with
      | VRef r =>
          match h_get h r with
          | Some (HObj _ vs) =>
              match (fix go (vs : list value) : option (list sval) :=
                       match vs with
                       | [] => Some []
                       | v1 :: vs' =>
                           match mem_sv h et v1, go vs' with
                           | Some sv1, Some svs => Some (sv1 :: svs)
                           | _, _ => None
                           end
                       end) vs with
              | Some svs =>
                  let m := zmap_of_list 0 svs in
                  let n := Z.of_nat (List.length vs) in
                  match t with
                  | TArray _ _ => Some (SFix et n m)
                  | _ => Some (SDyn et n m)
                  end
              | None => None
              end
          | None => None
          end
      | _ => None
      end
  | TMapping _ _ | TMem _ => None
  | _ => Some (SVal v)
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
                                             (SMap.set (acc_store acc) s sv')
                                             (acc_balance acc)))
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

    $\lambda ::= \mathsf{var}(x) \mid \mathsf{st}(p) \mid \mathsf{mem}(r, i)$. *)
Inductive place : Type :=
| PVar (x : ident)
| PSt (s : ident) (ks : list selector)
| PMem (r : Z) (i : Z).

(** Uma escrita no lugar [l] é proibida no quadro [F]: [l] está em storage e
    [F] está em modo estático (ADR 0018). *)
Definition static_block (F : frame) (l : place) : bool :=
  fr_static F && match l with PSt _ _ => true | _ => false end.

(** O componente [i] de um objeto em memória. *)
Definition h_comp (h : heap) (r i : Z) : option value :=
  match h_get h r with
  | Some (HObj _ vs) => nth_error vs (Z.to_nat i)
  | None => None
  end.

(** Grava [v] no componente [i] do objeto [r]. *)
Definition h_write (h : heap) (r i : Z) (v : value) : option heap :=
  match h_get h r with
  | Some (HObj t vs) => Some (h_set h r (HObj t (replace_nth vs (Z.to_nat i) v)))
  | None => None
  end.

(** O comprimento de um array em memória. *)
Definition h_length (h : heap) (r : Z) : option Z :=
  match h_get h r with
  | Some (HObj _ vs) => Some (Z.of_nat (List.length vs))
  | None => None
  end.

(** [carrega]: o conteúdo de um lugar. Um valor de storage escalar é lido;
    um valor de tipo referência vale o seu próprio caminho (não há cópia ao
    ler). A árvore de storage determina o caso, o que dispensa o tipo anotado
    de [e]. *)
Definition load (F : frame) (rho : locals) (ms : mstate) (l : place) : option value :=
  match l with
  | PVar x => SMap.get rho x
  | PSt s ks =>
      match read_storage (ms_st ms) (fr_this F) s ks with
      | Some (SVal v) => Some v
      | Some _ => Some (VPtr s ks)
      | None => None
      end
  | PMem r i => h_comp (ms_heap ms) r i
  end.

(** O valor de storage que [v] grava: o próprio valor escalar, o valor para
    onde aponta um caminho (cópia de storage para storage) ou o conteúdo de
    um objeto em memória (cópia de memória para storage). *)
Definition src_sval (F : frame) (ms : mstate) (v : value) : option sval :=
  match v with
  | VPtr s ks => read_storage (ms_st ms) (fr_this F) s ks
  | VRef r =>
      match h_get (ms_heap ms) r with
      | Some (HObj t _) => mem_sv (ms_heap ms) t v
      | None => None
      end
  | _ => Some (SVal v)
  end.

(** [grava]; o modo estático é uma premissa das regras ([static_block]). Numa
    local ou num lugar em memória, o
    valor é ligado: um ponteiro de storage é reapontado, e uma referência de
    memória é compartilhada (a cópia de storage para memória já está explícita
    na forma anotada, [EToMem]). Num alvo de storage, o valor escalar é
    escrito, ou o valor de tipo referência é copiado. *)
Definition store (F : frame) (rho : locals) (ms : mstate) (l : place) (v : value)
    : option (locals * mstate) :=
  match l with
  | PVar x => Some (SMap.set rho x v, ms)
  | PSt s ks =>
      match src_sval F ms v with
      | Some src =>
          match update_storage (ms_st ms) (fr_this F) s ks (store_into src) with
          | Some sg' => Some (rho, mkMS (ms_heap ms) sg' (ms_log ms))
          | None => None
          end
      | None => None
      end
  | PMem r i =>
      match h_write (ms_heap ms) r i v with
      | Some h' => Some (rho, mkMS h' (ms_st ms) (ms_log ms))
      | None => None
      end
  end.

(** [apaga]: num alvo de storage, [limpa]; numa local ou num lugar em memória
    de tipo valor, o padrão; e, se o tipo é referência em memória, um objeto
    novo zerado, sem alterar o antigo ([test_deleteMemory]). *)
Definition clear_value (v : value) : value :=
  match v with VBool _ => VBool false | VStr _ => VStr EmptyString | _ => VInt 0 end.

(** O valor que [delete] grava no lugar do valor antigo [v]. *)
Definition cleared (h : heap) (v : value) : option (value * heap) :=
  match v with
  | VRef r =>
      match h_get h r with
      | Some (HObj t _) => Some (alloc_zero t h)
      | None => None
      end
  | _ => Some (clear_value v, h)
  end.

(** Custo de [delete] num lugar, cobrado pelo interpretador: o objeto novo
    zerado, quando o valor antigo é uma referência de memória. *)
Definition cleared_cost (h : heap) (ov : option value) : Z :=
  match ov with
  | Some (VRef r) =>
      match h_get h r with Some (HObj t _) => zero_cost t | None => 1 end
  | _ => 1
  end.

Definition delete_cost (rho : locals) (ms : mstate) (l : place) : Z :=
  match l with
  | PVar x => cleared_cost (ms_heap ms) (SMap.get rho x)
  | PSt _ _ => 1
  | PMem r i => cleared_cost (ms_heap ms) (h_comp (ms_heap ms) r i)
  end.

Definition delete (F : frame) (rho : locals) (ms : mstate) (l : place)
    : option (locals * mstate) :=
  match l with
  | PVar x =>
      match SMap.get rho x with
      | Some v =>
          match cleared (ms_heap ms) v with
          | Some (v', h') => Some (SMap.set rho x v', mkMS h' (ms_st ms) (ms_log ms))
          | None => None
          end
      | None => None
      end
  | PSt s ks =>
      match update_storage (ms_st ms) (fr_this F) s ks (fun old => Some (clear_sv old)) with
      | Some sg' => Some (rho, mkMS (ms_heap ms) sg' (ms_log ms))
      | None => None
      end
  | PMem r i =>
      match h_comp (ms_heap ms) r i with
      | Some v =>
          match cleared (ms_heap ms) v with
          | Some (v', h1) =>
              match h_write h1 r i v' with
              | Some h2 => Some (rho, mkMS h2 (ms_st ms) (ms_log ms))
              | None => None
              end
          | None => None
          end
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

(** Como uma instância de modificador ou o [_] trata o resultado da parte
    que executou (S-Mod e S-Placeholder): um [return] encerra só aquela parte. *)
Definition catch_ret (o : outcome) : outcome :=
  match o with
  | ORet => ONorm
  | _ => o
  end.

(** ** Ligação de parâmetros e retornos *)

Fixpoint bind_params (rho : locals) (ps : list (ident * ty)) (vs : list value)
    : option locals :=
  match ps, vs with
  | [], [] => Some rho
  | (x, _) :: ps', v :: vs' => bind_params (SMap.set rho x v) ps' vs'
  | _, _ => None
  end.

(** Retornos zerados; um retorno em memória começa como um objeto novo a
    cada chamada ([test_memoryReturns]). *)
Fixpoint bind_zero (rho : locals) (rs : list (ident * ty)) (h : heap) : locals * heap :=
  match rs with
  | [] => (rho, h)
  | (y, t) :: rs' =>
      let '(v, h1) := local_zero t h in bind_zero (SMap.set rho y v) rs' h1
  end.

Fixpoint rets_cost (rs : list (ident * ty)) : Z :=
  match rs with
  | [] => 0
  | (_, t) :: rs' => local_cost t + rets_cost rs'
  end.

(** Ambiente inicial de uma chamada: parâmetros, depois retornos zerados. *)
Definition init_locals (ps rs : list (ident * ty)) (vs : list value) (h : heap)
    : option (locals * heap) :=
  match bind_params SMap.empty ps vs with
  | Some rho => Some (bind_zero rho rs h)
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

(** ** A fronteira ABI (seção "A fronteira ABI", ADR 0013)

    Os valores profundos ([dval], em [Values.v]) atravessam a fronteira de uma
    transação: argumentos, retornos e resultados de getters. *)

(** Validação abstrata da ABI ([trad]): [d] é um valor profundo do tipo [t].
    Cada componente de tipo valor é validado, mesmo os que a função não lê
    ([test_deepArgumentDecoding]); um array fixo tem exatamente [n] elementos e
    uma struct, um valor por campo. Um array dinâmico tem no máximo [2^64]
    elementos, como os criados por [new] (um argumento maior não cabe nos
    dados de uma transação). [TMem t] (parâmetros em memória) valida como
    [t]. *)
Fixpoint dval_ok (t : ty) (d : dval) {struct t} : bool :=
  match t, d with
  | TStruct _ fs, DTup ds =>
      (fix go (l : list ty) (ds : list dval) : bool :=
         match l, ds with
         | [], [] => true
         | t1 :: l', d1 :: ds' => dval_ok t1 d1 && go l' ds'
         | _, _ => false
         end) fs ds
  | TArray et n, DArr ds => (Z.of_nat (List.length ds) =? n) && forallb (dval_ok et) ds
  | TDArray et, DArr ds =>
      (Z.of_nat (List.length ds) <=? 2 ^ 64) && forallb (dval_ok et) ds
  | TMem t1, _ => dval_ok t1 d
  | _, DVal v => vtype_ok t v
  | _, _ => false
  end.

Fixpoint dvals_ok (ps : list (ident * ty)) (ds : list dval) : bool :=
  match ps, ds with
  | [], [] => true
  | (_, t) :: ps', d :: ds' => dval_ok t d && dvals_ok ps' ds'
  | _, _ => false
  end.

(** [aloca(τ, d, h)]: objetos novos para o valor profundo [d], os componentes
    antes do objeto que os contém, como em [alloc_zero]. Só é usada com
    [dval_ok t d = true]; nos demais casos o resultado é irrelevante. *)
Fixpoint alloc_d (t : ty) (d : dval) (h : heap) {struct t} : value * heap :=
  match t, d with
  | TStruct _ fs, DTup ds =>
      let '(vs, h1) :=
        (fix go (l : list ty) (ds : list dval) (h : heap) : list value * heap :=
           match l, ds with
           | t1 :: l', d1 :: ds' =>
               let '(v, h1) := alloc_d t1 d1 h in
               let '(vs, h2) := go l' ds' h1 in (v :: vs, h2)
           | _, _ => ([], h)
           end) fs ds h in
      let '(r, h2) := h_alloc (HObj t vs) h1 in (VRef r, h2)
  | TArray et _, DArr ds | TDArray et, DArr ds =>
      let '(vs, h1) :=
        (fix go (ds : list dval) (h : heap) : list value * heap :=
           match ds with
           | [] => ([], h)
           | d1 :: ds' =>
               let '(v, h1) := alloc_d et d1 h in
               let '(vs, h2) := go ds' h1 in (v :: vs, h2)
           end) ds h in
      let '(r, h2) := h_alloc (HObj t vs) h1 in (VRef r, h2)
  | TMem t1, _ => alloc_d t1 d h
  | _, DVal v => (v, h)
  | _, _ => (zero_value t, h)
  end.

(** Os argumentos de uma transação, alocados na ordem dos parâmetros. *)
Fixpoint alloc_args (ps : list (ident * ty)) (ds : list dval) (h : heap)
    : list value * heap :=
  match ps, ds with
  | (_, t) :: ps', d :: ds' =>
      let '(v, h1) := alloc_d t d h in
      let '(vs, h2) := alloc_args ps' ds' h1 in (v :: vs, h2)
  | _, _ => ([], h)
  end.

(** [prof(τ, v, h)]: o valor profundo de [v], de tipo [t] em memória, seguindo
    as referências. Um objeto compartilhado aparece por inteiro em cada posição
    ([test_deepReturns]). Total: num heap mal formado (que T3 exclui) o
    resultado é irrelevante. *)
Fixpoint prof (h : heap) (t : ty) (v : value) {struct t} : dval :=
  match t with
  | TStruct _ fs =>
      match v with
      | VRef r =>
          match h_get h r with
          | Some (HObj _ vs) =>
              DTup ((fix go (l : list ty) (vs : list value) : list dval :=
                       match l, vs with
                       | t1 :: l', v1 :: vs' => prof h t1 v1 :: go l' vs'
                       | _, _ => []
                       end) fs vs)
          | None => DTup []
          end
      | _ => DTup []
      end
  | TArray et _ | TDArray et =>
      match v with
      | VRef r =>
          match h_get h r with
          | Some (HObj _ vs) => DArr (map (prof h et) vs)
          | None => DArr []
          end
      | _ => DArr []
      end
  | TMem t1 => prof h t1 v
  | _ => DVal v
  end.

(** Os retornos de uma função [public]/[external], como valores profundos. *)
Fixpoint prof_rets (h : heap) (rs : list (ident * ty)) (vs : list value) : list dval :=
  match rs, vs with
  | (_, t) :: rs', v :: vs' => prof h t v :: prof_rets h rs' vs'
  | _, _ => []
  end.

(** Os argumentos de um evento ou de um erro customizado, de tipos [ts],
    como valores profundos (S-Emit e [Custom], ADR 0014). *)
Fixpoint prof_args (h : heap) (ts : list ty) (vs : list value) : list dval :=
  match ts, vs with
  | t :: ts', v :: vs' => prof h t v :: prof_args h ts' vs'
  | _, _ => []
  end.

(** O estado com o evento [ev] de argumentos [ds], emitido por [a], no fim
    do log. *)
Definition emit_log (ms : mstate) (a : Z) (ev : ident) (ds : list dval) : mstate :=
  mkMS (ms_heap ms) (ms_st ms) (ms_log ms ++ [mkLog a ev ds]).

(** [prof_S(sv)]: o valor profundo de um valor de storage de tipo [t]; num
    array, só as posições [< n], com o padrão nas ausentes. *)
Fixpoint sv_prof (t : ty) (sv : sval) {struct t} : dval :=
  match t, sv with
  | TStruct _ fs, SStruct svs =>
      DTup ((fix go (l : list ty) (svs : list sval) : list dval :=
               match l, svs with
               | t1 :: l', sv1 :: svs' => sv_prof t1 sv1 :: go l' svs'
               | _, _ => []
               end) fs svs)
  | TArray et _, SFix _ n m | TDArray et, SDyn _ n m =>
      DArr ((fix go (k : nat) (i : Z) : list dval :=
               match k with
               | O => []
               | S k' => sv_prof et (get_or_zero et m i) :: go k' (i + 1)
               end) (Z.to_nat n) 0)
  | _, SVal v => DVal v
  | _, _ => DTup []
  end.

(** Tamanho de um valor profundo: o custo, em fuel, de alocá-lo ou de
    devolvê-lo (seção "Fidelidade", item "Alocação de memória"). *)
Fixpoint dsize (d : dval) : Z :=
  match d with
  | DVal _ => 1
  | DArr ds | DTup ds =>
      1 + (fix go (l : list dval) : Z :=
             match l with [] => 0 | d1 :: l' => dsize d1 + go l' end) ds
  end.

Fixpoint dsizes (ds : list dval) : Z :=
  match ds with [] => 0 | d :: ds' => dsize d + dsizes ds' end.

(** [dfit d b]: o que sobra do orçamento [b] depois de percorrer [d], ou um
    valor negativo se ele não basta. Para assim que o orçamento acaba, sem
    percorrer o resto: um retorno com objetos compartilhados pode ser
    exponencialmente maior que o heap, e o código extraído, preguiçoso, só
    constrói a parte percorrida. *)
Fixpoint dfit (d : dval) (b : Z) : Z :=
  match d with
  | DVal _ => b - 1
  | DArr ds | DTup ds =>
      if b <=? 0 then -1
      else
        (fix go (l : list dval) (b : Z) : Z :=
           match l with
           | [] => b
           | d1 :: l' => let b1 := dfit d1 b in if b1 <? 0 then b1 else go l' b1
           end) ds (b - 1)
  end.

Fixpoint dfits_go (ds : list dval) (b : Z) : Z :=
  match ds with
  | [] => b
  | d :: ds' => let b1 := dfit d b in if b1 <? 0 then b1 else dfits_go ds' b1
  end.

Definition dfits (ds : list dval) (b : Z) : bool := 0 <=? dfits_go ds b.

Lemma dsize_arr : forall ds, dsize (DArr ds) = 1 + dsizes ds.
Proof. reflexivity. Qed.

Lemma dsize_tup : forall ds, dsize (DTup ds) = 1 + dsizes ds.
Proof. reflexivity. Qed.

Lemma dfit_arr : forall ds b,
  dfit (DArr ds) b = if b <=? 0 then -1 else dfits_go ds (b - 1).
Proof. reflexivity. Qed.

Lemma dfit_tup : forall ds b,
  dfit (DTup ds) b = if b <=? 0 then -1 else dfits_go ds (b - 1).
Proof. reflexivity. Qed.

Lemma dsize_pos : forall d, 1 <= dsize d.
Proof.
  induction d using dval_ind'; [simpl; lia | rewrite dsize_arr | rewrite dsize_tup];
    induction H; cbn [dsizes] in *; lia.
Qed.

Lemma dsizes_nonneg : forall ds, 0 <= dsizes ds.
Proof. induction ds as [|d ds IH]; cbn [dsizes]; [lia|]. pose proof (dsize_pos d). lia. Qed.

Lemma dfits_go_ge : forall ds,
  Forall (fun d => forall b, dsize d <= b -> dfit d b = b - dsize d) ds ->
  forall b, dsizes ds <= b -> dfits_go ds b = b - dsizes ds.
Proof.
  induction 1 as [|d ds Hd _ IH]; intros b Hb; cbn [dsizes dfits_go] in *; [lia|].
  pose proof (dsizes_nonneg ds). rewrite Hd by lia.
  destruct (Z.ltb_spec (b - dsize d) 0); [lia|]. rewrite IH by lia. lia.
Qed.

Lemma dfit_ge : forall d b, dsize d <= b -> dfit d b = b - dsize d.
Proof.
  induction d using dval_ind'; intros b Hb;
    [simpl in *; lia | rewrite dsize_arr in * | rewrite dsize_tup in *];
    rewrite ?dfit_arr, ?dfit_tup; pose proof (dsizes_nonneg ds);
    (destruct (Z.leb_spec b 0); [lia|]); rewrite (dfits_go_ge ds H) by lia; lia.
Qed.

(** Com fuel a partir do tamanho dos valores, [dfits] passa (completude). *)
Lemma dfits_ge : forall ds b, dsizes ds <= b -> dfits ds b = true.
Proof.
  intros ds b Hb. unfold dfits. apply Z.leb_le.
  assert (Hf : Forall (fun d => forall b, dsize d <= b -> dfit d b = b - dsize d) ds)
    by (apply Forall_forall; intros; apply dfit_ge; auto).
  rewrite (dfits_go_ge ds Hf b Hb). lia.
Qed.

(** Componentes que o getter de uma struct omite: arrays e mapeamentos. *)
Definition getter_skips (t : ty) : bool :=
  match t with TMapping _ _ | TArray _ _ | TDArray _ => true | _ => false end.

(** [G(τ)]: parâmetros e retornos do getter de uma variável de tipo [τ] (seção
    "Getters"): uma chave por nível de mapeamento, um índice [uint256] por
    nível de array, e os campos de uma struct, exceto arrays e mapeamentos. Um
    campo struct é devolvido por inteiro, inclusive os arrays dele
    ([test_structGetter]). *)
Fixpoint getter_sig (t : ty) : list ty * list ty :=
  match t with
  | TMapping k v => let (ps, rs) := getter_sig v in (k :: ps, rs)
  | TArray et _ | TDArray et => let (ps, rs) := getter_sig et in (TUint 256 :: ps, rs)
  | TStruct _ fs => ([], filter (fun t1 => negb (getter_skips t1)) fs)
  | _ => ([], [t])
  end.

Fixpoint struct_getter_vals (ts : list ty) (svs : list sval) : option (list dval) :=
  match ts, svs with
  | [], [] => Some []
  | t :: ts', sv :: svs' =>
      match struct_getter_vals ts' svs' with
      | Some ds => if getter_skips t then Some ds else Some (sv_prof t sv :: ds)
      | None => None
      end
  | _, _ => None
  end.

(** O resultado do getter de uma variável de tipo [t], com valor [sv], para os
    argumentos [ds]. Argumentos fora dos tipos revertem sem dados (ABI), e
    um índice fora do comprimento atual também: o getter gerado pelo solc não
    usa [Panic(0x32)] ([test_getterOutOfRange]). [None] só para valores de
    storage que não são do tipo [t]. *)
Fixpoint getter_read (t : ty) (sv : sval) (ds : list dval) : option (xres (list dval)) :=
  match t, ds with
  | TMapping kt vt, DVal a :: ds' =>
      if vtype_ok kt a then
        match key_of a with
        | Some z =>
            match step sv (SelKey z) with
            | Some sv1 => getter_read vt sv1 ds'
            | None => None
            end
        | None => None
        end
      else Some (XRev RNone)
  | TArray et _, DVal a :: ds' | TDArray et, DVal a :: ds' =>
      match a with
      | VInt i =>
          if fits (TUint 256) i then
            match sv_length sv with
            | Some n =>
                if i <? n then
                  match step sv (SelIdx i) with
                  | Some sv1 => getter_read et sv1 ds'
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
  | _, [] => match sv with SVal v => Some (XOk [DVal v]) | _ => None end
  | _, _ :: _ => Some (XRev RNone)
  end.

(** ** Transações *)

(** Cada transação leva um valor [v] em wei (ADR 0017). *)
Inductive tx : Type :=
| TxCall (from to : Z) (f : ident) (args : list dval) (v : Z) (b : block)
| TxDeploy (from addr : Z) (c : ident) (args : list dval) (v : Z) (b : block)
| TxSend (from to : Z) (v : Z) (b : block).   (** dados vazios (ADR 0019) *)

Inductive tx_result : Type :=
| TxSuccess (rets : list dval) (log : list log_entry)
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
  | Some acc => ZMap.set sg a (mkAccount (Some c) (acc_store acc) (acc_balance acc))
  | None => sg
  end.

(** ** Saldos (ADR 0017)

    [saldo(σ, a)]: uma conta ausente tem saldo 0. *)
Definition balance_of (sg : state) (a : Z) : Z :=
  match ZMap.get sg a with
  | Some acc => acc_balance acc
  | None => 0
  end.

(** Uma conta ausente passa a existir como EOA, sem código e sem storage. *)
Definition set_balance (sg : state) (a : Z) (n : Z) : state :=
  match ZMap.get sg a with
  | Some acc => ZMap.set sg a (mkAccount (acc_code acc) (acc_store acc) n)
  | None => ZMap.set sg a (mkAccount None SMap.empty n)
  end.

(** [transfere(σ, a_o, a, v)]: para si mesmo, os saldos não mudam
    [Calls: test_selfPay]. *)
Definition transfer (sg : state) (from to : Z) (v : Z) : state :=
  let sg1 := set_balance sg from (balance_of sg from - v) in
  set_balance sg1 to (balance_of sg1 to + v).

(** O valor cabe em [uint256], o remetente tem saldo, e o saldo do destino
    continua cabendo em [uint256]. A última condição nunca falha numa rede
    real (todo o ether existente é muito menor que [2^256] wei); ela mantém
    todo saldo em [uint256] sem modelar o total de ether. *)
Definition value_ok (sg : state) (from to v : Z) : bool :=
  fits_uint 256 v && (v <=? balance_of sg from) && fits_uint 256 (balance_of sg to + v).

(** Uma entrada não [payable] rejeita valor. *)
Definition payable_ok (v : Z) (p : bool) : bool := (v =? 0) || p.

Definition ctor_payable (C : contract) : bool :=
  match c_ctor C with Some cd => cd_payable cd | None => false end.

Definition call_valid (sg : state) (from to v : Z) (b : block) : bool :=
  tx_valid_common sg from b && valid_addr to && value_ok sg from to v.

Definition deploy_valid (sg : state) (from a v : Z) (b : block) : bool :=
  tx_valid_common sg from b && valid_addr a && negb (has_code sg a) && value_ok sg from a v.

(** A conta do contrato em construção: o saldo que [a] já tinha mais o
    valor transferido, e o storage com os valores padrão. *)
Definition new_account (sg : state) (a : Z) (C : contract) : state :=
  ZMap.set sg a (mkAccount None (default_storage (c_vars C)) (balance_of sg a)).

(** ** Chamadas de mensagem (ADR 0018)

    A ABI abstrata dos valores tipo valor (seção "A fronteira ABI"): [enc]
    dá a palavra de 256 bits, e [dec] é a operação inversa, que valida. A
    validação é a ida e volta: a palavra representa um valor de [t] que se
    codifica nela de novo. Assim [dec] falha para [w >= 2^N] em [uintN], bits
    sujos à direita em [bytesM], [w ∉ {0, 1}] em [bool] e [w >= n] num enum
    de [n] membros [Calls: test_returnDecoding, test_argumentDecoding]. *)
Definition enc (t : ty) (v : value) : Z :=
  match v with
  | VBool b => if b then 1 else 0
  | VInt z =>
      match t with
      | TInt _ => z mod 2 ^ 256
      | TBytes m => z * 2 ^ (8 * (32 - m))
      | _ => z
      end
  | _ => 0
  end.

Definition dec (t : ty) (w : Z) : option value :=
  let v := match t with
           | TBool => VBool (w =? 1)
           | TInt _ => VInt (if w <? 2 ^ 255 then w else w - 2 ^ 256)
           | TBytes m => VInt (w / 2 ^ (8 * (32 - m)))
           | _ => VInt w
           end in
  if vtype_ok t v && (enc t v =? w) then Some v else None.

(** [trad(τ_o, d, τ_d)]: o valor profundo [d], produzido com o tipo [to],
    traduzido para o tipo esperado [td]. Tipos valor passam por [enc] e
    [dec]; uma string passa como está (o decodificador ABI não valida
    UTF-8); tipos referência exigem a mesma forma (arrays fixos do mesmo
    comprimento, structs com o mesmo número de campos) e são traduzidos
    componente a componente. [TMem] não importa. *)
Definition unmem (t : ty) : ty := match t with TMem t1 => t1 | _ => t end.

Fixpoint trad (td to : ty) (d : dval) {struct td} : option dval :=
  match td, unmem to, d with
  | TStruct _ fs, TStruct _ fo, DTup ds =>
      match (fix go (l lo : list ty) (ds : list dval) : option (list dval) :=
               match l, lo, ds with
               | [], [], [] => Some []
               | t1 :: l', o1 :: lo', d1 :: ds' =>
                   match trad t1 o1 d1, go l' lo' ds' with
                   | Some x, Some xs => Some (x :: xs)
                   | _, _ => None
                   end
               | _, _, _ => None
               end) fs fo ds with
      | Some xs => Some (DTup xs)
      | None => None
      end
  | TArray et n, TArray eo _, DArr ds =>
      if Z.of_nat (List.length ds) =? n then
        match (fix go (ds : list dval) : option (list dval) :=
                 match ds with
                 | [] => Some []
                 | d1 :: ds' =>
                     match trad et eo d1, go ds' with
                     | Some x, Some xs => Some (x :: xs)
                     | _, _ => None
                     end
                 end) ds with
        | Some xs => Some (DArr xs)
        | None => None
        end
      else None
  | TDArray et, TDArray eo, DArr ds =>
      if Z.of_nat (List.length ds) <=? 2 ^ 64 then
        match (fix go (ds : list dval) : option (list dval) :=
                 match ds with
                 | [] => Some []
                 | d1 :: ds' =>
                     match trad et eo d1, go ds' with
                     | Some x, Some xs => Some (x :: xs)
                     | _, _ => None
                     end
                 end) ds with
        | Some xs => Some (DArr xs)
        | None => None
        end
      else None
  | TMem t1, _, _ => trad t1 to d
  | TString, TString, DVal (VStr s) => Some (DVal (VStr s))
  | _, o, DVal v =>
      if is_word td && is_word o then
        match dec td (enc o v) with Some v' => Some (DVal v') | None => None end
      else None
  | _, _, _ => None
  end.

(** Uma lista de valores: faltar um valor é falha; valores excedentes são
    ignorados, como no decodificador ABI. *)
Fixpoint trad_l (td to : list ty) (ds : list dval) : option (list dval) :=
  match td, to, ds with
  | [], _, _ => Some []
  | t :: td', o :: to', d :: ds' =>
      match trad t o d, trad_l td' to' ds' with
      | Some x, Some xs => Some (x :: xs)
      | _, _ => None
      end
  | _, _, _ => None
  end.

(** [can(τ)]: o tipo ABI canônico. A assinatura de uma função é o nome com
    os tipos canônicos dos parâmetros; o despacho compara assinaturas. *)
Fixpoint can (t : ty) : ty :=
  match t with
  | TAddrPay | TContract _ => TAddress
  | TEnum _ _ => TUint 8
  | TStruct _ fs => TStruct EmptyString (map can fs)
  | TArray et n => TArray (can et) n
  | TDArray et => TDArray (can et)
  | TMem t1 => can t1
  | TMapping k v => TMapping (can k) (can v)
  | _ => t
  end.

Fixpoint sig_eqb (ts1 ts2 : list ty) : bool :=
  match ts1, ts2 with
  | [], [] => true
  | t1 :: l1, t2 :: l2 => ty_eqb (can t1) (can t2) && sig_eqb l1 l2
  | _, _ => false
  end.

(** Os parâmetros de uma entrada externa. *)
Definition entry_params (e : entry) : list ty :=
  match e with
  | EntFun fd => map snd (fd_params fd)
  | EntGetter vd => fst (getter_sig (vd_type vd))
  end.

(** O despacho de uma chamada de mensagem: pelo nome e pela assinatura. *)
Definition dispatch_sig (C : contract) (f : ident) (ts : list ty) : option entry :=
  match dispatch C f with
  | Some e => if sig_eqb (entry_params e) ts then Some e else None
  | None => None
  end.

(** Os dados de uma chamada de mensagem: remetente, destino, valor, função
    com os tipos dos argumentos segundo o chamador e os argumentos, modo
    estático e bloco. *)
Record msg : Type := mkMsg {
  m_from : Z;
  m_to : Z;
  m_value : Z;
  m_fun : ident;
  m_tys : list ty;
  m_args : list dval;
  m_static : bool;
  m_block : block;
  m_empty : bool      (** dados vazios (chamada de baixo nível): [receive] ou [fallback] *)
}.

(** A entrada da chamada: a função ou o getter com a assinatura dada; com
    dados vazios, nenhuma. *)
Definition entry_of (C : contract) (m : msg) : option entry :=
  if m_empty m then None else dispatch_sig C (m_fun m) (m_tys m).

(** M5 e M6 (ADR 0019): sem entrada, os dados vazios executam [receive], se
    houver, senão [fallback]; os demais, [fallback]. *)
Definition alt_entry (C : contract) (empty : bool) : option fun_decl :=
  if empty then match c_receive C with Some fd => Some fd | None => c_fallback C end
  else c_fallback C.

(** O resultado de uma chamada externa vista do chamador: os retornos, um
    revert do próprio chamador (na avaliação, destino sem código, valor em
    modo estático, retorno incompatível) ou a falha do chamado, a única que
    [try] captura. *)
Inductive cres : Type :=
| COk (us : list value)
| CRev (e : revdata)
| CFail (e : revdata).

Definition cres_err (r : cres) : option revdata :=
  match r with COk _ => None | CRev e | CFail e => Some e end.

(** Liga os nomes de [returns] de um [try] aos retornos; sem nome, o valor é
    descartado. *)
Fixpoint bind_opt (rho : locals) (xs : list (option ident)) (vs : list value) : locals :=
  match xs, vs with
  | Some x :: xs', v :: vs' => bind_opt (SMap.set rho x v) xs' vs'
  | None :: xs', _ :: vs' => bind_opt rho xs' vs'
  | _, _ => rho
  end.

(** A cláusula de [catch] para os dados [e] (seção "[try]/[catch]"):
    [Error] para [Error(string)] (com a mensagem ligada), [Panic] para
    [Panic(n)] (com o código ligado),
    senão a cláusula geral; sem cláusula, o [try] relança os dados. Os códigos
    de [Panic] são constantes menores que 256: tomar o resto por [2^256] não
    os altera e mantém o valor ligado em [uint256]. *)
Definition catch_sel (cerr : option (option ident * list stmt))
    (cpanic : option (option ident * list stmt))
    (call : option (list stmt)) (rho : locals) (e : revdata) : option (locals * list stmt) :=
  match e, cerr, cpanic with
  | RError m, Some (x, b), _ =>
      Some (match x with Some y => SMap.set rho y (VStr m) | None => rho end, b)
  | RPanic n, _, Some (x, b) =>
      Some (match x with Some y => SMap.set rho y (VInt (n mod 2 ^ 256)) | None => rho end, b)
  | _, _, _ => match call with Some b => Some (rho, b) | None => None end
  end.

(** Retornos de uma chamada externa, alocados no heap do chamador. *)
Definition alloc_rets (rs : list ty) (ds : list dval) (h : heap) : list value * heap :=
  alloc_args (map (fun t => (EmptyString, t)) rs) ds h.

(** O resultado de uma chamada de baixo nível no destino [k]. *)
Definition low_bind (rho : locals) (k : ltarget) (b : bool) : locals :=
  match k with
  | LtNone => rho
  | LtDecl x | LtSet x => SMap.set rho x (VBool b)
  end.

(** A expressão do valor de uma chamada externa: sem a opção, [0]. *)
Definition value_expr (ev : option expr) : expr :=
  match ev with Some e => e | None => ELit (TUint 256) (VInt 0) end.

Arguments enc : simpl never.
Arguments dec : simpl never.
