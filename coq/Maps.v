(** * Maps — mapas finitos realizados com [Data.Map] na extração

    Dois mapas, um com chaves [Z] (contas, conteúdo de mapeamentos) e outro com
    chaves [string] (variáveis de estado, ambiente local). Em Coq eles são
    listas de associação; na extração, [ExtrSolPbt.v] os realiza com
    [Data.Map.Strict] (ADR 0006).

    Disciplina obrigatória: fora deste arquivo, nenhum código pode depender da
    representação (casar padrão na lista, comparar mapas, medir tamanho). Só as
    operações abaixo existem, e cada uma tem realizador. As provas usam apenas
    os lemas [get_*]: eles valem tanto para as listas quanto para [Data.Map].
    O tipo é transparente porque [sval] (em [State.v]) é um indutivo aninhado
    através dele, e a positividade estrita exige ver a definição. *)

From Stdlib Require Import ZArith String List Bool.
Import ListNotations.

Module ZMap.
  Definition t (A : Type) : Type := list (Z * A).

  Definition empty {A : Type} : t A := [].

  Fixpoint get {A : Type} (m : t A) (k : Z) : option A :=
    match m with
    | [] => None
    | (k', v) :: m' => if Z.eqb k k' then Some v else get m' k
    end.

  Definition set {A : Type} (m : t A) (k : Z) (v : A) : t A := (k, v) :: m.

  Lemma get_empty : forall A k, get (@empty A) k = None.
  Proof. reflexivity. Qed.

  Lemma get_set_eq : forall A (m : t A) k v, get (set m k v) k = Some v.
  Proof. intros. simpl. now rewrite Z.eqb_refl. Qed.

  Lemma get_set_neq : forall A (m : t A) k k' v,
    k' <> k -> get (set m k v) k' = get m k'.
  Proof.
    intros. simpl. destruct (Z.eqb_spec k' k); [contradiction | reflexivity].
  Qed.

  Lemma get_set : forall A (m : t A) k k' v,
    get (set m k v) k' = if Z.eqb k' k then Some v else get m k'.
  Proof. reflexivity. Qed.

  (** [mapi f m] aplica [f] a cada entrada e remove as que dão [None] (é
      [Data.Map.mapMaybeWithKey]). Na lista, só a primeira ocorrência de cada
      chave conta, como em [get]. *)
  Fixpoint mapi_aux {A : Type} (f : Z -> A -> option A) (seen : list Z) (m : t A) : t A :=
    match m with
    | [] => []
    | (k, v) :: m' =>
        if existsb (Z.eqb k) seen then mapi_aux f seen m'
        else match f k v with
             | Some v' => (k, v') :: mapi_aux f (k :: seen) m'
             | None => mapi_aux f (k :: seen) m'
             end
    end.

  Definition mapi {A : Type} (f : Z -> A -> option A) (m : t A) : t A := mapi_aux f [] m.

  (** [union m1 m2]: as entradas de [m1] e as de [m2] cujas chaves não estão
      em [m1] (é [Data.Map.union]). *)
  Definition union {A : Type} (m1 m2 : t A) : t A := m1 ++ m2.

  (** [sum f m]: a soma de [f k v] sobre as entradas de [m] (é
      [Data.Map.foldrWithKey] com [+]; a soma não depende da ordem). Na lista,
      só a primeira ocorrência de cada chave conta, como em [get]. *)
  Definition sum {A : Type} (f : Z -> A -> Z) (m : t A) : Z :=
    fold_right (fun kv acc => (f (fst kv) (snd kv) + acc)%Z) 0%Z
      (mapi_aux (fun _ v => Some v) [] m).

  Lemma get_mapi_aux : forall A (f : Z -> A -> option A) m seen k,
    get (mapi_aux f seen m) k =
    if existsb (Z.eqb k) seen then None
    else match get m k with Some v => f k v | None => None end.
  Proof.
    intros A f m. induction m as [|[k' v] m IH]; intros seen k; simpl.
    - now destruct (existsb (Z.eqb k) seen).
    - destruct (existsb (Z.eqb k') seen) eqn:Es.
      + rewrite IH. destruct (Z.eqb_spec k k') as [->|Hne]; [now rewrite Es|reflexivity].
      + destruct (f k' v) eqn:Ef; simpl; rewrite ?IH; simpl;
          destruct (Z.eqb_spec k k') as [->|Hne]; rewrite ?Es, ?Ef; auto;
          rewrite (proj2 (Z.eqb_neq k k') Hne); simpl; reflexivity.
  Qed.

  Lemma get_mapi : forall A (f : Z -> A -> option A) m k,
    get (mapi f m) k = match get m k with Some v => f k v | None => None end.
  Proof. intros. unfold mapi. now rewrite get_mapi_aux. Qed.

  Lemma get_union : forall A (m1 m2 : t A) k,
    get (union m1 m2) k = match get m1 k with Some v => Some v | None => get m2 k end.
  Proof.
    intros A m1 m2 k. unfold union. induction m1 as [|[k' v] m1 IH]; simpl; [reflexivity|].
    destruct (Z.eqb k k'); auto.
  Qed.
End ZMap.

Module SMap.
  Definition t (A : Type) : Type := list (string * A).

  Definition empty {A : Type} : t A := [].

  Fixpoint get {A : Type} (m : t A) (k : string) : option A :=
    match m with
    | [] => None
    | (k', v) :: m' => if String.eqb k k' then Some v else get m' k
    end.

  Definition set {A : Type} (m : t A) (k : string) (v : A) : t A := (k, v) :: m.

  (** [restrict m d] mantém as chaves de [m] que estão no domínio de [d]
      (é [Data.Map.intersection]). Dá a semântica de S-Bloco, [ρ'|dom(ρ)]. *)
  Definition restrict {A B : Type} (m : t A) (d : t B) : t A :=
    filter (fun kv => match get d (fst kv) with Some _ => true | None => false end) m.

  Lemma get_empty : forall A k, get (@empty A) k = None.
  Proof. reflexivity. Qed.

  Lemma get_set_eq : forall A (m : t A) k v, get (set m k v) k = Some v.
  Proof. intros. simpl. now rewrite String.eqb_refl. Qed.

  Lemma get_set_neq : forall A (m : t A) k k' v,
    k' <> k -> get (set m k v) k' = get m k'.
  Proof.
    intros. simpl. destruct (String.eqb_spec k' k); [contradiction | reflexivity].
  Qed.

  Lemma get_set : forall A (m : t A) k k' v,
    get (set m k v) k' = if String.eqb k' k then Some v else get m k'.
  Proof. reflexivity. Qed.

  Lemma get_restrict : forall A B (m : t A) (d : t B) k,
    get (restrict m d) k = match get d k with Some _ => get m k | None => None end.
  Proof.
    intros A B m d k. unfold restrict.
    induction m as [|[k' v] m IH]; simpl.
    - now destruct (get d k).
    - destruct (String.eqb_spec k k') as [<-|Hne].
      + destruct (get d k) eqn:E; simpl; [now rewrite String.eqb_refl|].
        exact IH.
      + destruct (get d k') eqn:E'; simpl.
        * destruct (String.eqb_spec k k'); [contradiction|]. exact IH.
        * exact IH.
  Qed.
End SMap.
