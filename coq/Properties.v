(** * Properties — T5: atomicidade do revert

    Uma transação revertida (ou inválida) deixa o estado global intacto. No M1
    a transação é a única fronteira de atomicidade (não há chamadas externas);
    o enunciado vale para a semântica relacional e, por T1, para o
    interpretador extraído, que é o que o motor PBT executa. *)

From Stdlib Require Import ZArith String List.
From SolPbt Require Import Maps Syntax Values State Semantics Interp Soundness.

Theorem tx_revert_atomic : forall P sg t e sg',
  exec_tx P sg t (TxReverted e) sg' -> sg' = sg.
Proof. intros * H. inversion H; reflexivity. Qed.

Theorem tx_invalid_unchanged : forall P sg t sg',
  exec_tx P sg t TxInvalid sg' -> sg' = sg.
Proof. intros * H. inversion H; reflexivity. Qed.

(** A mesma garantia para o interpretador. *)
Theorem interp_tx_revert_atomic : forall fuel P sg t e sg',
  interp_tx fuel P sg t = Ok (TxReverted e, sg') -> sg' = sg.
Proof. intros * H. apply interp_tx_sound in H. eapply tx_revert_atomic; eauto. Qed.

Theorem interp_tx_invalid_unchanged : forall fuel P sg t sg',
  interp_tx fuel P sg t = Ok (TxInvalid, sg') -> sg' = sg.
Proof. intros * H. apply interp_tx_sound in H. eapply tx_invalid_unchanged; eauto. Qed.
