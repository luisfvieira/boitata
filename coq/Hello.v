(** * Hello — "hello world" da Fase 0

    Aritmética mínima de [uint256], só para validar a cadeia
    Rocq -> extração -> Haskell -> CI. Será substituído por [Values.v] na F3. *)

From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.

Definition uint256_modulus : Z := 2 ^ 256.
Definition uint256_max : Z := uint256_modulus - 1.

Definition in_uint256 (x : Z) : bool := (0 <=? x) && (x <=? uint256_max).

(** Soma checked (padrão no Solidity 0.8): [None] modela o revert por overflow. *)
Definition checked_add (a b : Z) : option Z :=
  if in_uint256 (a + b) then Some (a + b) else None.

(** Soma dentro de [unchecked { ... }]: módulo 2^256. *)
Definition unchecked_add (a b : Z) : Z := (a + b) mod uint256_modulus.

Lemma in_uint256_spec : forall x, in_uint256 x = true <-> 0 <= x <= uint256_max.
Proof.
  intro x. unfold in_uint256.
  rewrite Bool.andb_true_iff, !Z.leb_le. reflexivity.
Qed.

Theorem checked_add_in_range : forall a b r,
  checked_add a b = Some r -> 0 <= r <= uint256_max.
Proof.
  intros a b r H. unfold checked_add in H.
  destruct (in_uint256 (a + b)) eqn:E; [|discriminate].
  injection H as <-. apply in_uint256_spec. exact E.
Qed.

(** A soma checked nunca dá wrap: quando sucede, o resultado é a soma exata. *)
Theorem checked_add_no_wrap : forall a b r,
  checked_add a b = Some r -> r = a + b.
Proof.
  intros a b r H. unfold checked_add in H.
  destruct (in_uint256 (a + b)); [|discriminate].
  injection H as <-. reflexivity.
Qed.

Theorem unchecked_add_in_range : forall a b, 0 <= unchecked_add a b <= uint256_max.
Proof.
  intros a b. unfold unchecked_add, uint256_max.
  assert (Hpos : 0 < uint256_modulus).
  { unfold uint256_modulus. apply Z.pow_pos_nonneg; lia. }
  pose proof (Z.mod_pos_bound (a + b) uint256_modulus Hpos) as Hb.
  set (m := (a + b) mod uint256_modulus) in *.
  lia.
Qed.
