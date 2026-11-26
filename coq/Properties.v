(** * Properties — T5: atomicidade do revert

    Uma transação revertida (ou inválida) deixa o estado global intacto; o
    enunciado vale para a semântica relacional e, por T1, para o
    interpretador extraído, que é o que o motor PBT executa. Com as chamadas
    externas (ADR 0018), a chamada de mensagem também é uma fronteira de
    atomicidade: uma falha do chamado devolve o estado e o log anteriores a
    ela, inclusive a transferência de valor e os eventos
    [Calls: test_eventsRolledBack]. *)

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

(** A chamada de mensagem: uma falha não altera o estado nem o log. *)
Theorem msg_revert_atomic : forall P m st lg e st' lg',
  msg_call P m st lg (XRev e) st' lg' -> st' = st /\ lg' = lg.
Proof. intros * H. inversion H; auto. Qed.

Theorem interp_msg_revert_atomic : forall P fuel m st lg e st' lg',
  msg_c P fuel m st lg = Ok (XRev e, st', lg') -> st' = st /\ lg' = lg.
Proof. intros * H. apply msg_c_sound in H. eapply msg_revert_atomic; eauto. Qed.
