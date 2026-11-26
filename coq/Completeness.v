(** * Completeness — completude do interpretador e determinismo (T2)

    Completude (teorema desejável da seção 3 do PLANO): toda derivação da
    semântica relacional é calculada pelo interpretador com fuel suficiente.
    O enunciado é mais forte que [exists fuel, interp fuel cfg = Ok r]: o
    resultado vale para *todo* fuel a partir de um certo [n]. Isso dispensa um
    lema separado de monotonicidade do fuel.

    Como o interpretador é uma função, o determinismo da semântica relacional
    (T2) sai como corolário: duas derivações a partir da mesma configuração
    são calculadas pelo interpretador com o mesmo fuel. *)

From Stdlib Require Import ZArith String List Bool Lia.
From SolPbt Require Import Maps Syntax Values State Semantics Interp.
Import ListNotations.

Combined Scheme sem_mutind from eval_expr_mut, eval_place_mut, eval_list_mut,
  call_fun_mut, exec_stmt_mut, exec_stmts_mut, ext_call_mut, msg_call_mut.

Definition eventually {A : Type} (f : nat -> result A) (a : A) : Prop :=
  exists n, forall m, n <= m -> f m = Ok a.

Lemma afford_ge : forall k c, (Z.to_nat c <= k)%nat -> afford k c = true.
Proof. intros. unfold afford. apply Z.leb_le. lia. Qed.

Lemma dfits_nat : forall ds k, (Z.to_nat (dsizes ds) <= k)%nat -> dfits ds (Z.of_nat k) = true.
Proof. intros. apply dfits_ge. pose proof (dsizes_nonneg ds). lia. Qed.

(** O fuel extra que uma alocação ou cópia cobra ([afford]). *)
Ltac extra_fuel :=
  match goal with
  | |- eventually (fun m => interp_tx m _ _ (TxCall _ _ _ ?args _ _)) (TxSuccess ?ds _, _) =>
      constr:((Z.to_nat (dsizes args) + Z.to_nat (dsizes ds))%nat)
  | |- eventually (fun m => interp_tx m _ _ (TxCall _ _ _ ?args _ _)) _ =>
      constr:(Z.to_nat (dsizes args))
  | |- eventually (fun m => interp_tx m _ _ (TxDeploy _ _ _ ?args _ _)) _ =>
      constr:(Z.to_nat (dsizes args))
  | H : read_storage _ _ _ _ = Some ?sv
    |- eventually (fun m => eval_e _ m _ _ _ (EToMem ?t _)) _ =>
      constr:(Z.to_nat (sv_cost t sv))
  | H : alloc_ok ?k = true |- eventually (fun m => eval_e _ m _ _ _ (ENew ?t _)) _ =>
      constr:(Z.to_nat (new_cost t k))
  | |- eventually (fun m => exec_s _ m _ _ _ _ (SDecl ?t _ None)) _ =>
      constr:(Z.to_nat (local_cost t))
  | H : find_fun _ ?f = Some ?fd |- eventually (fun m => call _ m _ _ ?f _) _ =>
      constr:(Z.to_nat (rets_cost (fd_rets fd)))
  | H : eval_place _ _ ?rho _ _ (XOk ?l) ?sg1
    |- eventually (fun m => exec_s _ m _ _ ?rho _ (SDelete _)) _ =>
      constr:(Z.to_nat (delete_cost rho sg1 l))
  | H : eval_list _ _ _ _ _ (XOk ?vs) ?sg1, H2 : find_event _ _ = Some ?ed
    |- eventually (fun m => exec_s _ m _ _ _ _ (SEmit _ _)) _ =>
      constr:(Z.to_nat (dsizes (prof_args (ms_heap sg1) (map fst (ev_params ed)) vs)))
  | H : eval_list _ _ _ _ _ (XOk ?vs) ?sg1, H2 : find_error _ _ = Some ?ed
    |- eventually (fun m => exec_s _ m _ _ _ _ (SRevertErr _ _)) _ =>
      constr:(Z.to_nat (dsizes (prof_args (ms_heap sg1) (er_params ed) vs)))
  | H : eval_list _ _ _ _ _ (XOk ?vs) ?sg1, H2 : find_error _ _ = Some ?ed
    |- eventually (fun m => exec_s _ m _ _ _ _ (SRequireErr _ _ _)) _ =>
      constr:(Z.to_nat (dsizes (prof_args (ms_heap sg1) (er_params ed) vs)))
  | H : eval_list _ _ _ _ _ (XOk (_ :: _ :: ?vs)) ?sg1, H2 : trad_l _ _ _ = Some ?ds'
    |- eventually (fun m => ext_c _ m _ _ _ _ _ ?ps _ _ _ _) _ =>
      constr:((Z.to_nat (dsizes (prof_args (ms_heap sg1) ps vs)) + Z.to_nat (dsizes ds'))%nat)
  | H : eval_list _ _ _ _ _ (XOk (_ :: _ :: ?vs)) ?sg1
    |- eventually (fun m => ext_c _ m _ _ _ _ _ ?ps _ _ _ _) _ =>
      constr:(Z.to_nat (dsizes (prof_args (ms_heap sg1) ps vs)))
  | H : trad_l _ _ _ = Some ?ds
    |- eventually (fun m => msg_c _ m _ _ _) (XOk (_, ?ds'), _, _) =>
      constr:((Z.to_nat (dsizes ds) + Z.to_nat (dsizes ds'))%nat)
  | H : trad_l _ _ _ = Some ?ds |- eventually (fun m => msg_c _ m _ _ _) _ =>
      constr:(Z.to_nat (dsizes ds))
  | _ => constr:(0%nat)
  end.

(** Escolhe como fuel [S] da soma dos fuels das hipóteses de indução e do
    custo de uma alocação. *)
Ltac sum_fuels :=
  let rec go acc :=
    lazymatch goal with
    | H : eventually _ _ |- _ =>
        let n := fresh "n" in let Hn := fresh "Hn" in
        destruct H as [n Hn]; go (n + acc)%nat
    | _ => exists (S acc)
    end in
  let x := extra_fuel in
  go x.

Ltac comp_tac :=
  intros;
  repeat match goal with
         | H : _ \/ _ |- _ => destruct H as [H|H]; subst
         end;
  sum_fuels;
  let k := fresh "k" in let Hk := fresh "Hk" in
  intros k Hk; destruct k as [|k]; [lia|];
  try match goal with H : is_place ?e = true |- _ => destruct e; try discriminate H end;
  simpl;
  repeat (match goal with
          | H : forall k, _ <= k -> _ = Ok _ |- _ => rewrite H by lia
          | H : ?x = Some _ |- context [?x] => rewrite H
          | H : ?x = None |- context [?x] => rewrite H
          | H : ?x = true |- context [?x] => rewrite H
          | H : ?x = false |- context [?x] => rewrite H
          | H : ?x = (_, _) |- context [?x] => rewrite H
          | H : ZMap.get ?st ?a = Some ?acc, H2 : acc_code ?acc = Some _
            |- context [has_code ?st ?a] => rewrite (has_code_true _ _ _ _ H H2)
          | |- context [afford ?k ?c] => rewrite (afford_ge k c) by lia
          | |- context [dfits ?ds (Z.of_nat ?k)] => rewrite (dfits_nat ds k) by lia
          end; simpl);
  try match goal with H : ?o <> ONorm |- _ => destruct o; try contradiction end;
  try reflexivity.

Lemma complete_all : forall P,
  (forall F rho sg e r sg', eval_expr P F rho sg e r sg' ->
     eventually (fun m => eval_e P m F rho sg e) (r, sg')) /\
  (forall F rho sg e r sg', eval_place P F rho sg e r sg' ->
     eventually (fun m => eval_p P m F rho sg e) (r, sg')) /\
  (forall F rho sg es r sg', eval_list P F rho sg es r sg' ->
     eventually (fun m => eval_l P m F rho sg es) (r, sg')) /\
  (forall F sg f vs r sg', call_fun P F sg f vs r sg' ->
     eventually (fun m => call P m F sg f vs) (r, sg')) /\
  (forall F ys rho sg s o rho' sg', exec_stmt P F ys rho sg s o rho' sg' ->
     eventually (fun m => exec_s P m F ys rho sg s) (o, rho', sg')) /\
  (forall F ys rho sg ss o rho' sg', exec_stmts P F ys rho sg ss o rho' sg' ->
     eventually (fun m => exec_ss P m F ys rho sg ss) (o, rho', sg')) /\
  (forall F rho sg e0 f ps rs mu ev args r sg', ext_call P F rho sg e0 f ps rs mu ev args r sg' ->
     eventually (fun m => ext_c P m F rho sg e0 f ps rs mu ev args) (r, sg')) /\
  (forall ms st lg r st' lg', msg_call P ms st lg r st' lg' ->
     eventually (fun m => msg_c P m ms st lg) (r, st', lg')).
Proof.
  intro P. apply sem_mutind; comp_tac.
  (* S_WhileT: o ∈ {norm, cont} *)
  all: try (destruct o; simpl in *; try discriminate; rewrite Hn by lia; reflexivity).
  (* E_ExtRev, S_ExtRev: o revert vem de [CRev] ou de [CFail]. *)
  all: try (match goal with H : cres_err ?r = Some _ |- _ =>
              destruct r; simpl in H; inversion H; subst; reflexivity end).
  (* E_Struct: [simpl] expande [h_alloc] no interpretador. *)
  all: match goal with H : h_alloc _ _ = (_, _) |- _ =>
         unfold h_alloc in H; injection H as <- <-; reflexivity end.
Qed.

Section Corollaries.
  Variable P : program.

  Theorem eval_e_complete : forall F rho sg e r sg',
    eval_expr P F rho sg e r sg' -> eventually (fun m => eval_e P m F rho sg e) (r, sg').
  Proof. apply (complete_all P). Qed.

  Theorem eval_p_complete : forall F rho sg e r sg',
    eval_place P F rho sg e r sg' -> eventually (fun m => eval_p P m F rho sg e) (r, sg').
  Proof. apply (complete_all P). Qed.

  Theorem eval_l_complete : forall F rho sg es r sg',
    eval_list P F rho sg es r sg' -> eventually (fun m => eval_l P m F rho sg es) (r, sg').
  Proof. apply (complete_all P). Qed.

  Theorem call_complete : forall F sg f vs r sg',
    call_fun P F sg f vs r sg' -> eventually (fun m => call P m F sg f vs) (r, sg').
  Proof. apply (complete_all P). Qed.

  Theorem exec_s_complete : forall F ys rho sg s o rho' sg',
    exec_stmt P F ys rho sg s o rho' sg' ->
    eventually (fun m => exec_s P m F ys rho sg s) (o, rho', sg').
  Proof. apply (complete_all P). Qed.

  Theorem exec_ss_complete : forall F ys rho sg ss o rho' sg',
    exec_stmts P F ys rho sg ss o rho' sg' ->
    eventually (fun m => exec_ss P m F ys rho sg ss) (o, rho', sg').
  Proof. apply (complete_all P). Qed.

  Theorem msg_c_complete : forall ms st lg r st' lg',
    msg_call P ms st lg r st' lg' -> eventually (fun m => msg_c P m ms st lg) (r, st', lg').
  Proof. apply (complete_all P). Qed.

  Lemma exec_inits_complete : forall F sg vds r sg',
    exec_inits P F sg vds r sg' -> eventually (fun m => exec_inits_i P m F sg vds) (r, sg').
  Proof.
    intro F.
    induction 1 as [sg|sg vd vds r sg' Hi Hrest IH
                   |sg vd vds e v sg1 sg2 r sg' Hi He Hw Hrest IH
                   |sg vd vds e err sg1 Hi He].
    - exists 0%nat. reflexivity.
    - destruct IH as [n Hn]. exists n. intros m Hm. simpl. rewrite Hi. auto.
    - apply eval_e_complete in He as [n1 Hf1]. destruct IH as [n2 Hf2].
      exists (n1 + n2)%nat. intros m Hm. simpl. rewrite Hi, Hf1 by lia. simpl.
      rewrite Hw. apply Hf2. lia.
    - apply eval_e_complete in He as [n1 Hf1].
      exists n1. intros m Hm. simpl. rewrite Hi, Hf1 by lia. reflexivity.
  Qed.

  Lemma exec_ctor_complete : forall F sg oc vs r sg',
    exec_ctor P F sg oc vs r sg' -> eventually (fun m => exec_ctor_i P m F sg oc vs) (r, sg').
  Proof.
    intro F.
    destruct 1 as [sg|sg cd vs rho0 o rho' sg' Hb Hs Ho|sg cd vs rho0 err rho' sg' Hb Hs].
    - exists 0%nat. reflexivity.
    - apply exec_s_complete in Hs as [n Hn]. exists n. intros m Hm. simpl.
      rewrite Hb, Hn by lia. destruct Ho; subst; reflexivity.
    - apply exec_s_complete in Hs as [n Hn]. exists n. intros m Hm. simpl.
      rewrite Hb, Hn by lia. reflexivity.
  Qed.
End Corollaries.

(** Completude para transações. *)
Theorem interp_tx_complete : forall P sg t res sg',
  exec_tx P sg t res sg' -> eventually (fun m => interp_tx m P sg t) (res, sg').
Proof.
  destruct 1;
    repeat match goal with
    | H : call_fun _ _ _ _ _ _ _ |- _ => apply call_complete in H
    | H : msg_call _ _ _ _ _ _ _ |- _ => apply msg_c_complete in H
    | H : exec_inits _ _ _ _ _ _ |- _ => apply exec_inits_complete in H
    | H : exec_ctor _ _ _ _ _ _ _ |- _ => apply exec_ctor_complete in H
    end;
    sum_fuels; let k := fresh "k" in let Hk := fresh "Hk" in intros k Hk; unfold interp_tx;
    do 2 (repeat match goal with
    | H : ?x = true |- context [?x] => rewrite H
    | H : ?x = false |- context [?x] => rewrite H
    | H : ?x = Some _ |- context [?x] => rewrite H
    | H : ?x = None |- context [?x] => rewrite H
    | H : ?x = (_, _) |- context [?x] => rewrite H
    | H : forall k, _ <= k -> _ = Ok _ |- _ => rewrite H by lia
    | |- context [afford ?k ?c] => rewrite (afford_ge k c) by lia
    | |- context [dfits ?ds (Z.of_nat ?k)] => rewrite (dfits_nat ds k) by lia
    end; simpl); try reflexivity.
  (* Tx_NoCode: o destino não tem código *)
  all: try (match goal with H : has_code _ _ = false |- _ => rewrite H end; reflexivity).
  all: erewrite has_code_true by eauto; reflexivity.
Qed.

(** ** T2: determinismo *)

Ltac det_tac H1 H2 :=
  destruct H1 as [n1 H1]; destruct H2 as [n2 H2];
  specialize (H1 (n1 + n2)%nat ltac:(lia)); specialize (H2 (n1 + n2)%nat ltac:(lia));
  rewrite H1 in H2; injection H2 as; subst; auto.

Theorem eval_expr_det : forall P F rho sg e r1 sg1 r2 sg2,
  eval_expr P F rho sg e r1 sg1 -> eval_expr P F rho sg e r2 sg2 -> r1 = r2 /\ sg1 = sg2.
Proof.
  intros * H1 H2. apply eval_e_complete in H1. apply eval_e_complete in H2. det_tac H1 H2.
Qed.

Theorem eval_place_det : forall P F rho sg e r1 sg1 r2 sg2,
  eval_place P F rho sg e r1 sg1 -> eval_place P F rho sg e r2 sg2 -> r1 = r2 /\ sg1 = sg2.
Proof.
  intros * H1 H2. apply eval_p_complete in H1. apply eval_p_complete in H2. det_tac H1 H2.
Qed.

Theorem eval_list_det : forall P F rho sg es r1 sg1 r2 sg2,
  eval_list P F rho sg es r1 sg1 -> eval_list P F rho sg es r2 sg2 -> r1 = r2 /\ sg1 = sg2.
Proof.
  intros * H1 H2. apply eval_l_complete in H1. apply eval_l_complete in H2. det_tac H1 H2.
Qed.

Theorem call_fun_det : forall P F sg f vs r1 sg1 r2 sg2,
  call_fun P F sg f vs r1 sg1 -> call_fun P F sg f vs r2 sg2 -> r1 = r2 /\ sg1 = sg2.
Proof.
  intros * H1 H2. apply call_complete in H1. apply call_complete in H2. det_tac H1 H2.
Qed.

Theorem exec_stmt_det : forall P F ys rho sg s o1 rho1 sg1 o2 rho2 sg2,
  exec_stmt P F ys rho sg s o1 rho1 sg1 -> exec_stmt P F ys rho sg s o2 rho2 sg2 ->
  o1 = o2 /\ rho1 = rho2 /\ sg1 = sg2.
Proof.
  intros * H1 H2. apply exec_s_complete in H1. apply exec_s_complete in H2. det_tac H1 H2.
Qed.

Theorem exec_stmts_det : forall P F ys rho sg ss o1 rho1 sg1 o2 rho2 sg2,
  exec_stmts P F ys rho sg ss o1 rho1 sg1 -> exec_stmts P F ys rho sg ss o2 rho2 sg2 ->
  o1 = o2 /\ rho1 = rho2 /\ sg1 = sg2.
Proof.
  intros * H1 H2. apply exec_ss_complete in H1. apply exec_ss_complete in H2. det_tac H1 H2.
Qed.

(** T2 para transações: o resultado e o estado final são únicos. *)
Theorem exec_tx_det : forall P sg t res1 sg1 res2 sg2,
  exec_tx P sg t res1 sg1 -> exec_tx P sg t res2 sg2 -> res1 = res2 /\ sg1 = sg2.
Proof.
  intros * H1 H2. apply interp_tx_complete in H1. apply interp_tx_complete in H2.
  det_tac H1 H2.
Qed.
