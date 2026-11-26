(** * Soundness — T1: correção do interpretador

    Se o interpretador termina com [Ok r], a semântica relacional deriva [r]:
    [interp fuel cfg = Ok r -> cfg ⇓ r], para expressões, lugares, listas,
    chamadas internas, comandos, sequências e transações. *)

From Stdlib Require Import ZArith String List Bool.
From SolPbt Require Import Maps Syntax Values State Semantics Interp.
Import ListNotations.

#[local] Hint Constructors eval_expr eval_place eval_list call_fun exec_stmt exec_stmts
  ext_call msg_call exec_inits exec_ctor exec_tx : sem.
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

Ltac use_ihs IHe IHp IHl IHc IHs IHss IHx IHm :=
  repeat match goal with
  | H : eval_e _ _ _ _ _ _ = Ok _ |- _ => apply IHe in H
  | H : eval_p _ _ _ _ _ _ = Ok _ |- _ => apply IHp in H
  | H : eval_l _ _ _ _ _ _ = Ok _ |- _ => apply IHl in H
  | H : call _ _ _ _ _ _ = Ok _ |- _ => apply IHc in H
  | H : exec_s _ _ _ _ _ _ _ = Ok _ |- _ => apply IHs in H
  | H : exec_ss _ _ _ _ _ _ _ = Ok _ |- _ => apply IHss in H
  | H : ext_c _ _ _ _ _ _ _ _ _ _ _ _ = Ok _ |- _ => apply IHx in H
  | H : msg_c _ _ _ _ _ = Ok _ |- _ => apply IHm in H
  | H : loop_exit _ = None |- _ => apply loop_exit_none in H
  end.

Lemma interp_sound_all : forall fuel,
  (forall P F rho sg e r sg',
      eval_e P fuel F rho sg e = Ok (r, sg') -> eval_expr P F rho sg e r sg') /\
  (forall P F rho sg e r sg',
      eval_p P fuel F rho sg e = Ok (r, sg') -> eval_place P F rho sg e r sg') /\
  (forall P F rho sg es r sg',
      eval_l P fuel F rho sg es = Ok (r, sg') -> eval_list P F rho sg es r sg') /\
  (forall P F sg f vs r sg',
      call P fuel F sg f vs = Ok (r, sg') -> call_fun P F sg f vs r sg') /\
  (forall P F ys rho sg s o rho' sg',
      exec_s P fuel F ys rho sg s = Ok (o, rho', sg') -> exec_stmt P F ys rho sg s o rho' sg') /\
  (forall P F ys rho sg ss o rho' sg',
      exec_ss P fuel F ys rho sg ss = Ok (o, rho', sg') -> exec_stmts P F ys rho sg ss o rho' sg') /\
  (forall P F rho sg e0 f ps rs m ev args r sg',
      ext_c P fuel F rho sg e0 f ps rs m ev args = Ok (r, sg') ->
      ext_call P F rho sg e0 f ps rs m ev args r sg') /\
  (forall P m st lg r st' lg',
      msg_c P fuel m st lg = Ok (r, st', lg') -> msg_call P m st lg r st' lg').
Proof.
  induction fuel as [|n IH]; [repeat split; intros; discriminate|].
  destruct IH as (IHe & IHp & IHl & IHc & IHs & IHss & IHx & IHm).
  repeat split; intros.
  - destruct e; crush H; inversion H; subst; use_ihs IHe IHp IHl IHc IHs IHss IHx IHm;
      eauto with sem.
  - destruct e; crush H; inversion H; subst; use_ihs IHe IHp IHl IHc IHs IHss IHx IHm;
      eauto with sem.
  - destruct es; crush H; inversion H; subst; use_ihs IHe IHp IHl IHc IHs IHss IHx IHm;
      eauto with sem.
  - crush H; inversion H; subst; use_ihs IHe IHp IHl IHc IHs IHss IHx IHm; eauto with sem.
  - destruct s; try destruct init; crush H; inversion H; subst;
      use_ihs IHe IHp IHl IHc IHs IHss IHx IHm; eauto with sem.
  - destruct ss; crush H; inversion H; subst; use_ihs IHe IHp IHl IHc IHs IHss IHx IHm;
      eauto with sem.
  - crush H; inversion H; subst; use_ihs IHe IHp IHl IHc IHs IHss IHx IHm; eauto with sem.
  - crush H; inversion H; subst; use_ihs IHe IHp IHl IHc IHs IHss IHx IHm; eauto with sem.
Qed.

Theorem eval_e_sound : forall P fuel F rho sg e r sg',
  eval_e P fuel F rho sg e = Ok (r, sg') -> eval_expr P F rho sg e r sg'.
Proof. intros P fuel. apply (interp_sound_all fuel). Qed.

Theorem call_sound : forall P fuel F sg f vs r sg',
  call P fuel F sg f vs = Ok (r, sg') -> call_fun P F sg f vs r sg'.
Proof. intros P fuel. apply (interp_sound_all fuel). Qed.

Theorem exec_s_sound : forall P fuel F ys rho sg s o rho' sg',
  exec_s P fuel F ys rho sg s = Ok (o, rho', sg') -> exec_stmt P F ys rho sg s o rho' sg'.
Proof. intros P fuel. apply (interp_sound_all fuel). Qed.

Theorem msg_c_sound : forall P fuel m st lg r st' lg',
  msg_c P fuel m st lg = Ok (r, st', lg') -> msg_call P m st lg r st' lg'.
Proof. intros P fuel. apply (interp_sound_all fuel). Qed.

Lemma exec_inits_sound : forall P fuel F vds sg r sg',
  exec_inits_i P fuel F sg vds = Ok (r, sg') -> exec_inits P F sg vds r sg'.
Proof.
  intros P fuel F.
  induction vds as [|vd vds IH]; intros sg r sg' H; simpl in H.
  - inversion H; subst. constructor.
  - destruct (vd_init vd) eqn:Hi.
    + crush H.
      * eapply I_Init; eauto using eval_e_sound.
      * inversion H; subst. eapply I_InitRev; eauto using eval_e_sound.
    + eapply I_Skip; eauto.
Qed.

Lemma exec_ctor_sound : forall P fuel F sg oc vs r sg',
  exec_ctor_i P fuel F sg oc vs = Ok (r, sg') -> exec_ctor P F sg oc vs r sg'.
Proof.
  intros P fuel F sg oc vs r sg' H. destruct oc as [cd|]; crush H; inversion H; subst;
    try apply exec_s_sound in Heqr0; eauto with sem.
Qed.

(** T1 para transações. *)
Theorem interp_tx_sound : forall fuel P sg t res sg',
  interp_tx fuel P sg t = Ok (res, sg') -> exec_tx P sg t res sg'.
Proof.
  intros fuel P sg t res sg' H. destruct t; unfold interp_tx in H; crush H;
    inversion H; subst;
    repeat match goal with
    | H : call _ _ _ _ _ _ = Ok _ |- _ => apply call_sound in H
    | H : msg_c _ _ _ _ _ = Ok _ |- _ => apply msg_c_sound in H
    | H : exec_inits_i _ _ _ _ _ = Ok _ |- _ => apply exec_inits_sound in H
    | H : exec_ctor_i _ _ _ _ _ _ = Ok _ |- _ => apply exec_ctor_sound in H
    | u : unit |- _ => destruct u
    end; eauto with sem.
Qed.
