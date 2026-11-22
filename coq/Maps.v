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
