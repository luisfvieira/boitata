(** * Soundness — T1: correção do interpretador

    Se o interpretador termina com [Ok r], a semântica relacional deriva [r]:
    [interp fuel cfg = Ok r -> cfg ⇓ r], para expressões, lugares, listas,
    chamadas internas, comandos, sequências e transações. *)

From Stdlib Require Import ZArith String List Bool.
From SolPbt Require Import Maps Syntax Values State Semantics Interp.
Import ListNotations.

#[local] Hint Constructors eval_expr eval_place eval_list call_fun exec_stmt exec_stmts
  exec_inits exec_ctor exec_tx : sem.
#[local] Hint Extern 1 (_ <> _) => discriminate : sem.
#[local] Hint Resolve loop_exit_none : sem.

(** Desmonta os [match] de uma hipótese [interp ... = Ok _] até a folha. *)
Ltac crush H :=
  repeat (simpl in H;
    match type of H with
    | context [match negb ?x with _ => _ end] => destruct x eqn:?; try discriminate H
    | context [match ?x with _ => _ end] =>
        tryif is_var x then (destruct x; try discriminate H)
        else (destruct x eqn:?; try discriminate H)
    end).

Ltac use_ihs IHe IHp IHl IHc IHs IHss :=
  repeat match goal with
  | H : eval_e _ _ _ _ _ = Ok _ |- _ => apply IHe in H
  | H : eval_p _ _ _ _ _ = Ok _ |- _ => apply IHp in H
  | H : eval_l _ _ _ _ _ = Ok _ |- _ => apply IHl in H
  | H : call _ _ _ _ _ = Ok _ |- _ => apply IHc in H
  | H : exec_s _ _ _ _ _ _ = Ok _ |- _ => apply IHs in H
  | H : exec_ss _ _ _ _ _ _ = Ok _ |- _ => apply IHss in H
  | H : loop_exit _ = None |- _ => apply loop_exit_none in H
  end.

Lemma interp_sound_all : forall fuel,
  (forall F rho sg e r sg',
      eval_e fuel F rho sg e = Ok (r, sg') -> eval_expr F rho sg e r sg') /\
  (forall F rho sg e r sg',
      eval_p fuel F rho sg e = Ok (r, sg') -> eval_place F rho sg e r sg') /\
  (forall F rho sg es r sg',
      eval_l fuel F rho sg es = Ok (r, sg') -> eval_list F rho sg es r sg') /\
  (forall F sg f vs r sg',
      call fuel F sg f vs = Ok (r, sg') -> call_fun F sg f vs r sg') /\
  (forall F ys rho sg s o rho' sg',
      exec_s fuel F ys rho sg s = Ok (o, rho', sg') -> exec_stmt F ys rho sg s o rho' sg') /\
  (forall F ys rho sg ss o rho' sg',
      exec_ss fuel F ys rho sg ss = Ok (o, rho', sg') -> exec_stmts F ys rho sg ss o rho' sg').
Proof.
  induction fuel as [|n IH]; [repeat split; intros; discriminate|].
  destruct IH as (IHe & IHp & IHl & IHc & IHs & IHss).
  repeat split; intros.
  - destruct e; crush H; inversion H; subst; use_ihs IHe IHp IHl IHc IHs IHss;
      eauto with sem.
  - destruct e; crush H; inversion H; subst; use_ihs IHe IHp IHl IHc IHs IHss;
      eauto with sem.
  - destruct es; crush H; inversion H; subst; use_ihs IHe IHp IHl IHc IHs IHss;
      eauto with sem.
  - crush H; inversion H; subst; use_ihs IHe IHp IHl IHc IHs IHss; eauto with sem.
  - destruct s; try destruct init; crush H; inversion H; subst;
      use_ihs IHe IHp IHl IHc IHs IHss; eauto with sem.
  - destruct ss; crush H; inversion H; subst; use_ihs IHe IHp IHl IHc IHs IHss;
      eauto with sem.
Qed.

Theorem eval_e_sound : forall fuel F rho sg e r sg',
  eval_e fuel F rho sg e = Ok (r, sg') -> eval_expr F rho sg e r sg'.
Proof. intro fuel. apply (interp_sound_all fuel). Qed.

Theorem call_sound : forall fuel F sg f vs r sg',
  call fuel F sg f vs = Ok (r, sg') -> call_fun F sg f vs r sg'.
Proof. intro fuel. apply (interp_sound_all fuel). Qed.

Theorem exec_s_sound : forall fuel F ys rho sg s o rho' sg',
  exec_s fuel F ys rho sg s = Ok (o, rho', sg') -> exec_stmt F ys rho sg s o rho' sg'.
Proof. intro fuel. apply (interp_sound_all fuel). Qed.

Lemma exec_inits_sound : forall fuel F vds sg r sg',
  exec_inits_i fuel F sg vds = Ok (r, sg') -> exec_inits F sg vds r sg'.
Proof.
  induction vds as [|vd vds IH]; intros sg r sg' H; simpl in H.
  - inversion H; subst. constructor.
  - destruct (vd_init vd) eqn:Hi.
    + crush H.
      * eapply I_Init; eauto using eval_e_sound.
      * inversion H; subst. eapply I_InitRev; eauto using eval_e_sound.
    + eapply I_Skip; eauto.
Qed.

Lemma exec_ctor_sound : forall fuel F sg oc vs r sg',
  exec_ctor_i fuel F sg oc vs = Ok (r, sg') -> exec_ctor F sg oc vs r sg'.
Proof.
  intros fuel F sg oc vs r sg' H. destruct oc as [cd|]; crush H; inversion H; subst;
    try apply exec_s_sound in Heqr0; eauto with sem.
Qed.

(** T1 para transações. *)
Theorem interp_tx_sound : forall fuel P sg t res sg',
  interp_tx fuel P sg t = Ok (res, sg') -> exec_tx P sg t res sg'.
Proof.
  intros fuel P sg t res sg' H. destruct t; unfold interp_tx in H; crush H;
    inversion H; subst;
    repeat match goal with
    | H : call _ _ _ _ _ = Ok _ |- _ => apply call_sound in H
    | H : exec_inits_i _ _ _ _ = Ok _ |- _ => apply exec_inits_sound in H
    | H : exec_ctor_i _ _ _ _ _ = Ok _ |- _ => apply exec_ctor_sound in H
    | u : unit |- _ => destruct u
    end; eauto with sem.
Qed.
