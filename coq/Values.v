(** * Values — tipos bem formados, valores, aritmética e dados de revert

    Seções "Valores" e "Aritmética" da especificação, restritas ao M1.
    Substitui o [Hello.v] da F0. *)

From Stdlib Require Import ZArith String List Bool Lia.
From SolPbt Require Import Syntax.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Tipos *)

Definition valid_width (n : Z) : bool :=
  (8 <=? n) && (n <=? 256) && (n mod 8 =? 0).

Definition is_value_type (t : ty) : bool :=
  match t with
  | TBool | TUint _ | TAddress => true
  | TMapping _ _ => false
  end.

(** Tipos bem formados: larguras válidas e chaves de mapeamento de tipo valor. *)
Fixpoint wf_ty (t : ty) : bool :=
  match t with
  | TBool | TAddress => true
  | TUint n => valid_width n
  | TMapping k v => is_value_type k && wf_ty k && wf_ty v
  end.

Definition wf_vty (t : ty) : bool := is_value_type t && wf_ty t.

Fixpoint ty_eqb (t1 t2 : ty) : bool :=
  match t1, t2 with
  | TBool, TBool | TAddress, TAddress => true
  | TUint n1, TUint n2 => Z.eqb n1 n2
  | TMapping k1 v1, TMapping k2 v2 => ty_eqb k1 k2 && ty_eqb v1 v2
  | _, _ => false
  end.

Lemma ty_eqb_spec : forall t1 t2, reflect (t1 = t2) (ty_eqb t1 t2).
Proof.
  induction t1; destruct t2; simpl; try (constructor; congruence).
  - destruct (Z.eqb_spec n n0); constructor; congruence.
  - destruct (IHt1_1 t2_1), (IHt1_2 t2_2); simpl; constructor; congruence.
Qed.

Lemma ty_eqb_refl : forall t, ty_eqb t t = true.
Proof. intro t. destruct (ty_eqb_spec t t); congruence. Qed.

(** ** Faixas dos tipos valor *)

Definition addr_bits : Z := 160.

Definition fits_uint (n z : Z) : bool := (0 <=? z) && (z <? 2 ^ n).

(** [v] é um valor do tipo valor [t] (o caso de ponteiros está em [State.v]). *)
Definition vtype_ok (t : ty) (v : value) : bool :=
  match t, v with
  | TBool, VBool _ => true
  | TUint n, VInt z => fits_uint n z
  | TAddress, VInt z => fits_uint addr_bits z
  | _, _ => false
  end.

Definition zero_value (t : ty) : value :=
  match t with
  | TBool => VBool false
  | _ => VInt 0
  end.

(** ** Dados de revert e resultados *)

(** $\varepsilon ::= \varnothing \mid \mathsf{Error}(\beta) \mid \mathsf{Panic}(n)$;
    [Custom] fica para depois do M1. *)
Inductive revdata : Type :=
| RNone
| RError (msg : string)
| RPanic (code : Z).

Definition panic_assert : Z := 1.      (** 0x01 *)
Definition panic_overflow : Z := 17.   (** 0x11 *)
Definition panic_div : Z := 18.        (** 0x12 *)

(** Resultado de uma avaliação que pode reverter. *)
Inductive xres (A : Type) : Type :=
| XOk (a : A)
| XRev (e : revdata).
Arguments XOk {A} a.
Arguments XRev {A} e.

Definition msg_data (m : rmsg) : revdata :=
  match m with
  | MNone => RNone
  | MStr s => RError s
  end.

(** ** Aritmética (tabela da seção "Aritmética")

    [ajusta_m(τ, z)]: [z] se cabe; senão [Panic(0x11)] em [Chk] e [z mod 2^N]
    em [Wrap]. No M1 só há inteiros sem sinal. *)

Definition wrap_uint (n z : Z) : Z := z mod 2 ^ n.

Definition adjust (m : mode) (n z : Z) : xres value :=
  if fits_uint n z then XOk (VInt z)
  else match m with
       | Chk => XRev (RPanic panic_overflow)
       | Wrap => XOk (VInt (wrap_uint n z))
       end.

(** [None] modela uma configuração presa (operandos que a tipagem exclui). *)
Definition eval_binop (op : binop) (t : ty) (m : mode) (v1 v2 : value)
    : option (xres value) :=
  match op, t, v1, v2 with
  | BAdd, TUint n, VInt z1, VInt z2 => Some (adjust m n (z1 + z2))
  | BSub, TUint n, VInt z1, VInt z2 => Some (adjust m n (z1 - z2))
  | BMul, TUint n, VInt z1, VInt z2 => Some (adjust m n (z1 * z2))
  | BDiv, TUint n, VInt z1, VInt z2 =>
      Some (if z2 =? 0 then XRev (RPanic panic_div) else adjust m n (Z.quot z1 z2))
  | BMod, TUint n, VInt z1, VInt z2 =>
      Some (if z2 =? 0 then XRev (RPanic panic_div) else XOk (VInt (Z.rem z1 z2)))
  | BEq, _, VBool b1, VBool b2 => Some (XOk (VBool (Bool.eqb b1 b2)))
  | BNe, _, VBool b1, VBool b2 => Some (XOk (VBool (negb (Bool.eqb b1 b2))))
  | BEq, _, VInt z1, VInt z2 => Some (XOk (VBool (z1 =? z2)))
  | BNe, _, VInt z1, VInt z2 => Some (XOk (VBool (negb (z1 =? z2))))
  | BLt, _, VInt z1, VInt z2 => Some (XOk (VBool (z1 <? z2)))
  | BLe, _, VInt z1, VInt z2 => Some (XOk (VBool (z1 <=? z2)))
  | BGt, _, VInt z1, VInt z2 => Some (XOk (VBool (z2 <? z1)))
  | BGe, _, VInt z1, VInt z2 => Some (XOk (VBool (z2 <=? z1)))
  | _, _, _, _ => None
  end.

Definition eval_unop (op : unop) (v : value) : option value :=
  match op, v with
  | UNot, VBool b => Some (VBool (negb b))
  | _, _ => None
  end.

(** Codificação de chaves de mapeamento como inteiros. A codificação é
    injetiva para cada tipo de chave, e cada mapeamento tem um único tipo. *)
Definition key_of (v : value) : option Z :=
  match v with
  | VBool b => Some (if b then 1 else 0)
  | VInt z => Some z
  | VPtr _ _ => None
  end.

(** ** Lemas *)

Lemma fits_uint_spec : forall n z, fits_uint n z = true <-> 0 <= z < 2 ^ n.
Proof.
  intros. unfold fits_uint. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. tauto.
Qed.

Lemma valid_width_pos : forall n, valid_width n = true -> 0 < n.
Proof.
  intros n H. unfold valid_width in H.
  apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H _].
  apply Z.leb_le in H. lia.
Qed.

Lemma wrap_uint_fits : forall n z, 0 <= n -> fits_uint n (wrap_uint n z) = true.
Proof.
  intros n z Hn. apply fits_uint_spec. unfold wrap_uint.
  apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
Qed.

(** O resultado de [adjust] é sempre um [uintN] válido ou um revert. *)
Lemma adjust_ok : forall m n z v,
  0 <= n -> adjust m n z = XOk v -> vtype_ok (TUint n) v = true.
Proof.
  intros m n z v Hn H. unfold adjust in H.
  destruct (fits_uint n z) eqn:F.
  - injection H as <-. exact F.
  - destruct m; [discriminate|]. injection H as <-. simpl. now apply wrap_uint_fits.
Qed.

(** Aritmética checked nunca dá wrap (teorema desejável, seção 3 do PLANO):
    em [Chk], um resultado normal é o valor matemático exato e cabe no tipo. *)
Theorem checked_no_wrap : forall n z v,
  adjust Chk n z = XOk v -> v = VInt z /\ 0 <= z < 2 ^ n.
Proof.
  intros n z v H. unfold adjust in H.
  destruct (fits_uint n z) eqn:F; [|discriminate].
  injection H as <-. split; [reflexivity|]. now apply fits_uint_spec.
Qed.

Lemma vtype_ok_value_type : forall t v, vtype_ok t v = true -> is_value_type t = true.
Proof. intros [] [] H; simpl in *; congruence. Qed.

Lemma zero_value_ok : forall t, wf_vty t = true -> vtype_ok t (zero_value t) = true.
Proof.
  intros t H. destruct t; simpl in *; try discriminate; try reflexivity.
  apply fits_uint_spec. apply andb_true_iff in H as [_ H].
  apply valid_width_pos in H. split; [lia|]. apply Z.pow_pos_nonneg; lia.
Qed.

Lemma key_of_value_type : forall t v,
  vtype_ok t v = true -> exists k, key_of v = Some k.
Proof. intros [] [] H; simpl in *; try discriminate; eauto. Qed.
