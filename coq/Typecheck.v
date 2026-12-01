(** * Typecheck — type checker executável e T4

    [typecheck P = true <-> wt_program P]: o checker extraído aceita
    exatamente os programas bem tipados pelas regras de [Typing.v], com as
    restrições R-EFFECTS, R-SIMPLE-TARGET e R-SHADOW. Para expressões e
    comandos, as funções calculam o tipo, o contexto resultante e a
    mutabilidade, e os lemas mostram que o cálculo coincide com a relação. *)

From Stdlib Require Import ZArith String List Bool.
From SolPbt Require Import Maps Syntax Values State Typing.
Import ListNotations.

Definition mode_eqb (m1 m2 : mode) : bool :=
  match m1, m2 with Chk, Chk | Wrap, Wrap => true | _, _ => false end.

Lemma mode_eqb_spec : forall m1 m2, mode_eqb m1 m2 = true <-> m1 = m2.
Proof. intros [] []; simpl; split; congruence. Qed.

Lemma mode_eqb_refl : forall m, mode_eqb m m = true.
Proof. intros []; reflexivity. Qed.

(** ** Expressões *)

Fixpoint check_args (tf : expr -> option (ty * mut)) (es : list expr) (ts : list ty)
    : option mut :=
  match es, ts with
  | [], [] => Some MPure
  | e :: es', t :: ts' =>
      match tf e, check_args tf es' ts' with
      | Some (t', mu1), Some mu2 => if ty_eqb t' t then Some (mut_join mu1 mu2) else None
      | _, _ => None
      end
  | _, _ => None
  end.

(** A opção de valor exige uma função [payable] (T-Ext). *)
Definition ev_ok (ev : option expr) (m : mutability) : bool :=
  match ev with None => true | Some _ => is_payable m end.

Lemma ev_ok_spec : forall ev m, ev_ok ev m = true <-> (ev = None \/ m = Payable).
Proof.
  intros [e|] m; simpl; split; auto; [|intros [H|H]; [discriminate|subst; reflexivity]].
  destruct m; try discriminate; auto.
Qed.

Fixpoint type_of (C : contract) (u : bool) (G : tenv) (e : expr) : option (ty * mut) :=
  match e with
  | ELit t v => if wf_vty t && vtype_ok t v then Some (t, MPure) else None
  | EVar x =>
      match SMap.get G x with Some t => Some (t, MPure) | None => None end
  | EState s =>
      match find_var (c_vars C) s with Some vd => Some (vd_type vd, MView) | None => None end
  | EEnv a => Some (env_ty a, MView)
  | EUn op t m e1 =>
      match type_of C u G e1, unop_ty op t with
      | Some (t1, mu), Some tr =>
          if ty_eqb t1 t && mode_eqb m (mode_of u) && wf_vty t then Some (tr, mu) else None
      | _, _ => None
      end
  | EBin op t m e1 e2 =>
      match type_of C u G e1, type_of C u G e2 with
      | Some (t1, mu1), Some (t2, mu2) =>
          if ty_eqb t1 t && mode_eqb m (mode_of u) && wf_vty t && wf_vty t2 then
            match binop_ty op t t2 with
            | Some tr => Some (tr, mut_join mu1 mu2)
            | None => None
            end
          else None
      | _, _ => None
      end
  | EConv t1 t2 e1 =>
      match type_of C u G e1 with
      | Some (t', mu) =>
          if ty_eqb t' t1 && conv_ok t1 t2 && wf_vty t1 && wf_vty t2 then Some (t2, mu)
          else None
      | None => None
      end
  | EByteAt m e1 e2 =>
      match type_of C u G e1, type_of C u G e2 with
      | Some (t1, mu1), Some (t2, mu2) =>
          if ty_eqb t1 (TBytes m) && ty_eqb t2 (TUint 256) && wf_vty (TBytes m)
             && lit_index_ok m e2
          then Some (TBytes 1, mut_join mu1 mu2) else None
      | _, _ => None
      end
  | ECond e0 e1 e2 =>
      match type_of C u G e0, type_of C u G e1, type_of C u G e2 with
      | Some (TBool, mu0), Some (t1, mu1), Some (t2, mu2) =>
          if ty_eqb t1 t2 && wf_wty t1 then Some (t1, mut_join (mut_join mu0 mu1) mu2)
          else None
      | _, _, _ => None
      end
  | EAnd e1 e2 | EOr e1 e2 =>
      match type_of C u G e1, type_of C u G e2 with
      | Some (TBool, mu1), Some (TBool, mu2) => Some (TBool, mut_join mu1 mu2)
      | _, _ => None
      end
  | EIndex e1 e2 =>
      match type_of C u G e1, type_of C u G e2 with
      | Some (TMapping kt vt, mu1), Some (t2, mu2) =>
          if ty_eqb t2 kt then Some (vt, mut_join (mut_join mu1 mu2) MView) else None
      | _, _ => None
      end
  | EArrIdx e1 e2 =>
      match type_of C u G e1, type_of C u G e2 with
      | Some (t1, mu1), Some (t2, mu2) =>
          match elem_ty t1 with
          | Some et =>
              if ty_eqb t2 (TUint 256) then Some (et, mut_join (mut_join mu1 mu2) (loc_mut t1))
              else None
          | None => None
          end
      | _, _ => None
      end
  | EField e1 i =>
      match type_of C u G e1 with
      | Some (t1, mu) =>
          match field_ty t1 i with
          | Some ft => Some (ft, mut_join mu (loc_mut t1))
          | None => None
          end
      | None => None
      end
  | ELength e1 =>
      match type_of C u G e1 with
      | Some (t1, mu) =>
          match elem_ty t1 with
          | Some _ => Some (TUint 256, mut_join mu (loc_mut t1))
          | None => None
          end
      | None => None
      end
  | ECall f args =>
      match find_fun (c_funs C) f with
      | Some fd =>
          if ext_only (fd_vis fd) then None
          else
            match fd_rets fd with
            | [(_, t)] =>
                match check_args (type_of C u G) args (map snd (fd_params fd)) with
                | Some mu => Some (t, mut_join mu (mut_of (fd_mut fd)))
                | None => None
                end
            | _ => None
            end
      | None => None
      end
  | EToMem t e1 =>
      match type_of C u G e1 with
      | Some (t1, mu) =>
          if ty_eqb t1 t && mem_ok t then Some (TMem t, mu) else None
      | None => None
      end
  | EStruct t args =>
      match t with
      | TStruct _ fs =>
          if mem_ok t then
            match check_args (type_of C u G) args (map mem_of fs) with
            | Some mu => Some (TMem t, mu)
            | None => None
            end
          else None
      | _ => None
      end
  | ENew et e1 =>
      match type_of C u G e1 with
      | Some (t1, mu) =>
          if ty_eqb t1 (TUint 256) && mem_ok (TDArray et) then Some (TMem (TDArray et), mu)
          else None
      | None => None
      end
  | EBalance e1 =>
      match type_of C u G e1 with
      | Some (t1, mu) => if ty_eqb t1 TAddress then Some (TUint 256, mut_join mu MView) else None
      | None => None
      end
  | EExt e0 _ ps rs m ev args =>
      match type_of C u G e0,
            match ev with Some e1 => type_of C u G e1 | None => Some (TUint 256, MPure) end,
            check_args (type_of C u G) args ps, rs with
      | Some (TContract _, mu0), Some (tv, muv), Some mua, [t] =>
          if ty_eqb tv (TUint 256) && forallb decl0_ok ps && forallb decl0_ok rs && ev_ok ev m
          then Some (t, mut_join (mut_join mu0 (mut_join muv mua)) (mut_of m))
          else None
      | _, _, _, _ => None
      end
  | EKeccak _ ts args =>
      if forallb wf_wty ts then
        match check_args (type_of C u G) args ts with
        | Some mu => Some (TBytes 32, mu)
        | None => None
        end
      else None
  end.

Ltac bool_hyps :=
  repeat match goal with
  | H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?]
  | H : ty_eqb _ _ = true |- _ => apply (reflect_iff _ _ (ty_eqb_spec _ _)) in H; subst
  | H : mode_eqb _ _ = true |- _ => apply mode_eqb_spec in H; subst
  end.

Lemma check_args_sound : forall C u G es ts mu,
  Forall (fun e => forall t mu, type_of C u G e = Some (t, mu) -> has_type C u G e t mu) es ->
  check_args (type_of C u G) es ts = Some mu -> args_typed C u G es ts mu.
Proof.
  intros C u G es. induction es as [|e es IH]; intros ts mu HF H; destruct ts; simpl in H;
    try discriminate.
  - injection H as <-. constructor.
  - inversion HF; subst.
    destruct (type_of C u G e) as [[t' mu1]|] eqn:E1; [|discriminate].
    destruct (check_args (type_of C u G) es ts) as [mu2|] eqn:E2; [|discriminate].
    destruct (ty_eqb_spec t' t); [|discriminate]. subst. injection H as <-.
    constructor; auto.
Qed.

Theorem type_of_sound : forall C u G e t mu,
  type_of C u G e = Some (t, mu) -> has_type C u G e t mu.
Proof.
  intros C u G e. induction e using expr_ind'; intros t' mu' Hty; simpl in Hty.
  - destruct (wf_vty t && vtype_ok t v) eqn:E; [|discriminate].
    injection Hty as <- <-. bool_hyps. now constructor.
  - destruct (SMap.get G x) eqn:E; [|discriminate]. injection Hty as <- <-. now constructor.
  - destruct (find_var (c_vars C) s) eqn:E; [|discriminate].
    injection Hty as <- <-. now constructor.
  - injection Hty as <- <-. constructor.
  - destruct (type_of C u G e) as [[t1 mu]|] eqn:E1; [|discriminate].
    destruct (unop_ty op t) as [tr|] eqn:Eu; [|discriminate].
    destruct (ty_eqb t1 t && mode_eqb m (mode_of u) && wf_vty t) eqn:Ec; [|discriminate].
    bool_hyps. injection Hty as <- <-. constructor; auto.
  - destruct (type_of C u G e1) as [[t1 mu1]|] eqn:E1; [|discriminate].
    destruct (type_of C u G e2) as [[t2 mu2]|] eqn:E2; [|discriminate].
    destruct (ty_eqb t1 t && mode_eqb m (mode_of u) && wf_vty t && wf_vty t2) eqn:Ec;
      [|discriminate].
    destruct (binop_ty op t t2) as [tr|] eqn:Eb; [|discriminate].
    bool_hyps. injection Hty as <- <-. econstructor; eauto.
  - destruct (type_of C u G e) as [[t3 mu]|] eqn:E1; [|discriminate].
    destruct (ty_eqb t3 t1 && conv_ok t1 t2 && wf_vty t1 && wf_vty t2) eqn:Ec;
      [|discriminate].
    bool_hyps. injection Hty as <- <-. constructor; auto.
  - destruct (type_of C u G e1) as [[t1 mu1]|] eqn:E1; [|discriminate].
    destruct (type_of C u G e2) as [[t2 mu2]|] eqn:E2; [|discriminate].
    destruct (ty_eqb t1 (TBytes m) && ty_eqb t2 (TUint 256) && wf_vty (TBytes m)
              && lit_index_ok m e2) eqn:Ec; [|discriminate].
    bool_hyps. injection Hty as <- <-. constructor; auto.
  - destruct (type_of C u G e1) as [[[] mu0]|] eqn:E0; try discriminate.
    destruct (type_of C u G e2) as [[t1 mu1]|] eqn:E1; [|discriminate].
    destruct (type_of C u G e3) as [[t2 mu2]|] eqn:E2; [|discriminate].
    destruct (ty_eqb t1 t2 && wf_wty t1) eqn:Ec; [|discriminate].
    bool_hyps. injection Hty as <- <-. constructor; auto.
  - destruct (type_of C u G e1) as [[[] mu1]|]; try discriminate.
    destruct (type_of C u G e2) as [[[] mu2]|]; try discriminate.
    injection Hty as <- <-. constructor; auto.
  - destruct (type_of C u G e1) as [[[] mu1]|]; try discriminate.
    destruct (type_of C u G e2) as [[[] mu2]|]; try discriminate.
    injection Hty as <- <-. constructor; auto.
  - destruct (type_of C u G e1) as [[[|n|n|n| | | | |kt vt| | | | |] mu1]|] eqn:E1; try discriminate.
    destruct (type_of C u G e2) as [[t2 mu2]|] eqn:E2; try discriminate.
    destruct (ty_eqb_spec t2 kt); [|discriminate]. subst.
    injection Hty as <- <-. econstructor; eauto.
  - destruct (type_of C u G e1) as [[t1 mu1]|] eqn:E1; [|discriminate].
    destruct (type_of C u G e2) as [[t2 mu2]|] eqn:E2; [|discriminate].
    destruct (elem_ty t1) as [et|] eqn:Ee; [|discriminate].
    destruct (ty_eqb_spec t2 (TUint 256)); [|discriminate]. subst.
    injection Hty as <- <-. econstructor; eauto.
  - destruct (type_of C u G e) as [[t1 mu]|] eqn:E1; [|discriminate].
    destruct (field_ty t1 i) as [ft|] eqn:En; [|discriminate].
    injection Hty as <- <-. econstructor; eauto.
  - destruct (type_of C u G e) as [[t1 mu]|] eqn:E1; [|discriminate].
    destruct (elem_ty t1) as [et|] eqn:Ee; [|discriminate].
    injection Hty as <- <-. econstructor; eauto.
  - destruct (find_fun (c_funs C) f) as [fd|] eqn:Ef; [|discriminate].
    destruct (ext_only (fd_vis fd)) eqn:Ex; [discriminate|].
    destruct (fd_rets fd) as [|[y t] [|]] eqn:Er; try discriminate.
    destruct (check_args (type_of C u G) args (map snd (fd_params fd))) as [mu|] eqn:Ec;
      [|discriminate].
    injection Hty as <- <-. econstructor; eauto using check_args_sound.
  - destruct (type_of C u G e) as [[t1 mu]|] eqn:E1; [|discriminate].
    destruct (ty_eqb t1 t && mem_ok t) eqn:Ec; [|discriminate].
    bool_hyps. injection Hty as <- <-. constructor; auto.
  - destruct t as [| | | | | | | | | |s fs| | |]; try discriminate.
    destruct (mem_ok (TStruct s fs)) eqn:Hm; [|discriminate].
    destruct (check_args (type_of C u G) args (map mem_of fs)) as [mu|] eqn:Ec;
      [|discriminate].
    injection Hty as <- <-. constructor; eauto using check_args_sound.
  - destruct (type_of C u G e) as [[t1 mu]|] eqn:E1; [|discriminate].
    destruct (ty_eqb t1 (TUint 256) && mem_ok (TDArray t)) eqn:Ec; [|discriminate].
    bool_hyps. injection Hty as <- <-. constructor; auto.
  - destruct (type_of C u G e) as [[t1 mu]|] eqn:E1; [|discriminate].
    destruct (ty_eqb_spec t1 TAddress); [|discriminate]. subst.
    injection Hty as <- <-. constructor; auto.
  - destruct (type_of C u G e) as [[t0 mu0]|] eqn:E0; [|discriminate].
    destruct t0; try discriminate.
    destruct (match ev with Some e1 => type_of C u G e1 | None => Some (TUint 256, MPure) end)
      as [[tv muv]|] eqn:Ev; [|discriminate].
    destruct (check_args (type_of C u G) args ps) as [mua|] eqn:Ea; [|discriminate].
    destruct rs as [|t [|]]; try discriminate.
    destruct (ty_eqb tv (TUint 256) && forallb decl0_ok ps && forallb decl0_ok [t] && ev_ok ev m)
      eqn:Ec; [|discriminate].
    bool_hyps. apply ev_ok_spec in H2. injection Hty as <- <-.
    eapply T_Ext; eauto. constructor; [now apply IHe|]. constructor.
    + destruct ev as [e1|]; simpl.
      * apply (H e1 eq_refl). exact Ev.
      * injection Ev as <-. now constructor.
    + now apply check_args_sound.
  - destruct (forallb wf_wty ts) eqn:Hw; [|discriminate].
    destruct (check_args (type_of C u G) args ts) as [mu|] eqn:Ec; [|discriminate].
    injection Hty as <- <-. constructor; eauto using check_args_sound.
Qed.

Lemma ext_args_inv : forall C u G e0 ev args d ps mu,
  check_args (type_of C u G) (e0 :: value_expr ev :: args) (TContract d :: TUint 256 :: ps)
    = Some mu ->
  exists mu0 muv mua, type_of C u G e0 = Some (TContract d, mu0) /\
    (match ev with Some e1 => type_of C u G e1 | None => Some (TUint 256, MPure) end)
      = Some (TUint 256, muv) /\
    check_args (type_of C u G) args ps = Some mua /\ mu = mut_join mu0 (mut_join muv mua).
Proof.
  intros C u G e0 ev args d ps mu H. simpl in H.
  destruct (type_of C u G e0) as [[t0 mu0]|] eqn:E0; [|discriminate].
  assert (Hv : forall t1 mu1, type_of C u G (value_expr ev) = Some (t1, mu1) ->
             (match ev with Some e1 => type_of C u G e1 | None => Some (TUint 256, MPure) end)
               = Some (t1, mu1)).
  { destruct ev as [e1|]; simpl; auto. }
  destruct (type_of C u G (value_expr ev)) as [[tv muv]|] eqn:Ev; [|discriminate].
  destruct (check_args (type_of C u G) args ps) as [mua|] eqn:Ea; [|discriminate].
  destruct (ty_eqb_spec tv (TUint 256)); [|discriminate]. subst tv.
  destruct (ty_eqb_spec t0 (TContract d)); [|discriminate]. subst t0.
  injection H as <-. exists mu0, muv, mua. repeat split; auto.
Qed.

(** Reescreve as hipóteses de tipagem e de checagem na meta. *)
Ltac tc_rw :=
  repeat (match goal with
          | H : type_of _ _ _ _ = Some _ |- _ => rewrite H
          | H : unop_ty _ _ = Some _ |- _ => rewrite H
          | H : binop_ty _ _ _ = Some _ |- _ => rewrite H
          | H : elem_ty _ = Some _ |- _ => rewrite H
          | H : field_ty _ _ = Some _ |- _ => rewrite H
          | H : nth_error _ _ = Some _ |- _ => rewrite H
          | H : _ = true |- _ => rewrite H
          | |- context [ty_eqb ?t ?t] => rewrite ty_eqb_refl
          | |- context [mode_eqb ?m ?m] => rewrite mode_eqb_refl
          | |- context [Z.eqb ?z ?z] => rewrite Z.eqb_refl
          end; simpl);
  reflexivity.

Theorem type_of_complete : forall C u G,
  (forall e t mu, has_type C u G e t mu -> type_of C u G e = Some (t, mu)) /\
  (forall es ts mu, args_typed C u G es ts mu ->
     check_args (type_of C u G) es ts = Some mu).
Proof.
  intros C u G. apply typing_mutind; intros; simpl.
  - now rewrite e, e0.
  - now rewrite e.
  - now rewrite e.
  - reflexivity.
  - tc_rw.
  - tc_rw.
  - tc_rw.
  - tc_rw.
  - tc_rw.
  - now rewrite H, H0.
  - now rewrite H, H0.
  - now rewrite H, H0, ty_eqb_refl.
  - repeat match goal with H : _ = Some _ |- _ => rewrite H; clear H end.
    now rewrite ty_eqb_refl.
  - repeat match goal with H : _ = Some _ |- _ => rewrite H; clear H end. reflexivity.
  - repeat match goal with H : _ = Some _ |- _ => rewrite H; clear H end. reflexivity.
  - rewrite e, e0, e1, H. reflexivity.
  - rewrite H, ty_eqb_refl, e0. reflexivity.
  - rewrite e, H. reflexivity.
  - rewrite H, ty_eqb_refl, e0. reflexivity.
  - rewrite H. reflexivity.
  - destruct (ext_args_inv _ _ _ _ _ _ _ _ _ H) as (mu0 & muv & mua & E0 & Ev & Ea & ->).
    rewrite E0, Ev, Ea. subst rs. rewrite ty_eqb_refl, e. simpl in e1 |- *. rewrite e1.
    apply ev_ok_spec in o. rewrite o. reflexivity.
  - rewrite e, H. reflexivity.
  - reflexivity.
  - now rewrite H, H0, ty_eqb_refl.
Qed.

Corollary type_of_correct : forall C u G e t mu,
  type_of C u G e = Some (t, mu) <-> has_type C u G e t mu.
Proof.
  split; [apply type_of_sound|]. intro H. now apply (type_of_complete C u G).
Qed.

Corollary check_args_correct : forall C u G es ts mu,
  check_args (type_of C u G) es ts = Some mu <-> args_typed C u G es ts mu.
Proof.
  split.
  - apply check_args_sound. clear. induction es; constructor; auto.
    intros. now apply type_of_sound.
  - intro H. now apply (type_of_complete C u G).
Qed.

(** ** Alvos *)

Fixpoint lv_type_of (C : contract) (u : bool) (G : tenv) (lv : expr)
    : option (ty * lkind * mut) :=
  match lv with
  | EVar x => match SMap.get G x with Some t => Some (t, KLocal, MPure) | None => None end
  | EState s =>
      match find_var (c_vars C) s with
      | Some vd => Some (vd_type vd, KStore, MPure)
      | None => None
      end
  | EIndex lv' e =>
      match lv_type_of C u G lv', type_of C u G e with
      | Some (TMapping kt vt, _, mu1), Some (t2, mu2) =>
          if ty_eqb t2 kt && negb (eff C e)
          then Some (vt, KStore, mut_join (mut_join mu1 mu2) MView)
          else None
      | _, _ => None
      end
  | EArrIdx lv' e =>
      match lv_type_of C u G lv', type_of C u G e with
      | Some (t1, _, mu1), Some (t2, mu2) =>
          match elem_ty t1 with
          | Some et =>
              if ty_eqb t2 (TUint 256) && negb (eff C e)
              then Some (et, kind_of t1, mut_join (mut_join mu1 mu2) (loc_mut t1))
              else None
          | None => None
          end
      | _, _ => None
      end
  | EField lv' i =>
      match lv_type_of C u G lv' with
      | Some (t1, _, mu) =>
          match field_ty t1 i with
          | Some ft => Some (ft, kind_of t1, mut_join mu (loc_mut t1))
          | None => None
          end
      | None => None
      end
  | _ => None
  end.

Lemma lv_type_of_correct : forall C u G lv t k mu,
  lv_type_of C u G lv = Some (t, k, mu) <-> lv_type C u G lv t k mu.
Proof.
  intros C u G lv. induction lv; intros t' k' mu'; simpl; split; intro H;
    try discriminate; try (inversion H; fail).
  - destruct (SMap.get G x) eqn:E; [|discriminate]. injection H as <- <- <-.
    now constructor.
  - inversion H; subst. now rewrite H1.
  - destruct (find_var (c_vars C) s) eqn:E; [|discriminate]. injection H as <- <- <-.
    now constructor.
  - inversion H; subst. now rewrite H1.
  - destruct (lv_type_of C u G lv1) as [[[[|n|n|n| | | | |kt vt| | | | |] k0] mu1]|] eqn:E1;
      try discriminate.
    destruct (type_of C u G lv2) as [[t2 mu2]|] eqn:E2; try discriminate.
    destruct (ty_eqb t2 kt && negb (eff C lv2)) eqn:Ec; [|discriminate].
    bool_hyps. apply negb_true_iff in H1. injection H as <- <- <-.
    eapply LT_Index; [apply IHlv1; reflexivity | now apply type_of_sound | exact H1].
  - inversion H as [| |lv0 e0 kt vt k0 mu1 mu2 Hlv He Heff| |]; subst.
    apply IHlv1 in Hlv. rewrite Hlv.
    apply (type_of_complete C u G) in He. rewrite He, ty_eqb_refl, Heff. reflexivity.
  - destruct (lv_type_of C u G lv1) as [[[t1 k0] mu1]|] eqn:E1; try discriminate.
    destruct (type_of C u G lv2) as [[t2 mu2]|] eqn:E2; try discriminate.
    destruct (elem_ty t1) as [et|] eqn:Ee; [|discriminate].
    destruct (ty_eqb t2 (TUint 256) && negb (eff C lv2)) eqn:Ec; [|discriminate].
    bool_hyps. apply negb_true_iff in H1. injection H as <- <- <-.
    eapply LT_ArrIdx; [exact Ee | apply IHlv1; reflexivity | now apply type_of_sound
                      | exact H1].
  - inversion H as [| | |lv0 e0 t0 et k0 mu1 mu2 Hel Hlv He Heff|]; subst.
    apply IHlv1 in Hlv. rewrite Hlv, Hel.
    apply (type_of_complete C u G) in He. rewrite He, ty_eqb_refl, Heff. reflexivity.
  - destruct (lv_type_of C u G lv) as [[[t1 k0] mu1]|] eqn:E1; [|discriminate].
    destruct (field_ty t1 i) as [ft|] eqn:En; [|discriminate]. injection H as <- <- <-.
    eapply LT_Field; [exact En | apply IHlv; reflexivity].
  - inversion H as [| | | |lv0 i0 t0 ft k0 mu0 Hn Hlv]; subst.
    apply IHlv in Hlv. rewrite Hlv, Hn. reflexivity.
Qed.

(** ** Comandos *)

Definition fresh_b (P : program) (C : contract) (G : tenv) (x : ident) : bool :=
  match SMap.get G x with None => name_free P C x | Some _ => false end.

Lemma fresh_b_spec : forall P C G x, fresh_b P C G x = true <-> fresh P C G x.
Proof.
  intros. unfold fresh_b, fresh. destruct (SMap.get G x); split; intuition congruence.
Qed.

(** S-Del: não apaga ponteiros de storage nem mapeamentos. *)
Definition deletable (kd : lkind) (t : ty) : bool :=
  delete_ok kd t && match t with TMapping _ _ => false | _ => true end.

Lemma deletable_spec : forall kd t, deletable kd t = true <->
  delete_ok kd t = true /\ (forall kt vt, t <> TMapping kt vt).
Proof.
  intros kd t. unfold deletable. rewrite andb_true_iff. split.
  - intros [H1 H2]. split; [exact H1|]. intros kt vt ->. discriminate.
  - intros [H1 H2]. split; [exact H1|].
    destruct t; auto. exfalso. eapply H2; reflexivity.
Qed.

Fixpoint nodupb (l : list string) : bool :=
  match l with
  | [] => true
  | x :: l' => negb (existsb (String.eqb x) l') && nodupb l'
  end.

Lemma nodupb_spec : forall l, nodupb l = true <-> NoDup l.
Proof.
  induction l as [|x l IH]; simpl.
  - split; constructor.
  - rewrite andb_true_iff, negb_true_iff, IH. split.
    + intros [Hx Hl]. constructor; auto. intro Hin.
      assert (existsb (String.eqb x) l = true) by
        (apply existsb_exists; exists x; split; auto; apply String.eqb_refl).
      congruence.
    + intro H. inversion H; subst. split; auto.
      destruct (existsb (String.eqb x) l) eqn:E; auto.
      apply existsb_exists in E as [y [Hy Heq]]. apply String.eqb_eq in Heq. subst. contradiction.
Qed.

Lemma forallb_Forall : forall {A} (f : A -> bool) l,
  forallb f l = true <-> Forall (fun x => f x = true) l.
Proof. intros. rewrite forallb_forall, Forall_forall. tauto. Qed.

(** Parâmetros de uma instância de modificador. *)
Definition mod_params_b (P : program) (C : contract) (G : tenv) (ps : list (ident * ty)) : bool :=
  nodupb (map fst ps) && forallb (fun p => fresh_b P C G (fst p)) ps
  && forallb (fun p => wf_lty (snd p)) ps.

Lemma mod_params_b_spec : forall P C G ps,
  mod_params_b P C G ps = true <->
  NoDup (map fst ps) /\ Forall (fun p => fresh P C G (fst p)) ps /\
  Forall (fun p => wf_lty (snd p) = true) ps.
Proof.
  intros. unfold mod_params_b. rewrite !andb_true_iff, nodupb_spec, !forallb_Forall.
  split; [intros [[H1 H2] H3] | intros [H1 [H2 H3]]].
  - refine (conj H1 (conj _ H3)). eapply Forall_impl; [|exact H2].
    intros a Ha. now apply fresh_b_spec.
  - refine (conj (conj H1 _) H3). eapply Forall_impl; [|exact H2].
    intros a Ha. now apply fresh_b_spec.
Qed.

Fixpoint check_seq (cs : kctx -> tenv -> stmt -> option (tenv * mut)) (k : kctx)
    (G : tenv) (ss : list stmt) : option (tenv * mut) :=
  match ss with
  | [] => Some (G, MPure)
  | s :: ss' =>
      match cs k G s with
      | Some (G1, mu1) =>
          match check_seq cs k G1 ss' with
          | Some (G2, mu2) => Some (G2, mut_join mu1 mu2)
          | None => None
          end
      | None => None
      end
  end.

(** W-Low e W-Try (ADR 0019). *)
Definition lt_check (P : program) (C : contract) (G : tenv) (k : ltarget) : option tenv :=
  match k with
  | LtNone => Some G
  | LtDecl x => if fresh_b P C G x then Some (SMap.set G x TBool) else None
  | LtSet x => match SMap.get G x with Some TBool => Some G | _ => None end
  end.

Lemma lt_check_spec : forall P C G k G', lt_check P C G k = Some G' <-> lt_ok P C G k G'.
Proof.
  intros P C G [|x|x] G'; simpl.
  - split; [intro H; injection H as <-; reflexivity | intros ->; reflexivity].
  - destruct (fresh_b P C G x) eqn:E.
    + apply fresh_b_spec in E. split; [intro H; injection H as <-; auto | intros [_ ->]; reflexivity].
    + split; [discriminate|]. intros [Hf _]. apply fresh_b_spec in Hf. congruence.
  - destruct (SMap.get G x) as [[| | | | | | | | | | | | |]|]; split; try discriminate;
      try (intros [H _]; discriminate H); try (intros [H _]; discriminate).
    + intro H; injection H as <-; auto.
    + intros [_ ->]; reflexivity.
Qed.

Definition pfresh_b (P : program) (C : contract) (G : tenv) (o : option (option ident * list stmt))
    : bool :=
  match o with Some (Some x, _) => fresh_b P C G x | _ => true end.

Lemma pfresh_b_spec : forall P C G o, pfresh_b P C G o = true <-> pfresh P C G o.
Proof. intros P C G [[[x|] b]|]; simpl; try tauto. apply fresh_b_spec. Qed.

(** As locais novas de [SCall] e [SExt] (F13b, ADR 0032). *)
Definition binds_b (P : program) (C : contract) (G : tenv) (xs : list (option ident)) (n : nat)
    : bool :=
  (Nat.eqb (List.length xs) 0 || Nat.eqb (List.length xs) n)
  && nodupb (somes xs) && forallb (fresh_b P C G) (somes xs).

Lemma binds_b_spec : forall P C G xs n,
  binds_b P C G xs n = true <->
  ((xs = [] \/ List.length xs = n) /\ NoDup (somes xs) /\ Forall (fresh P C G) (somes xs)).
Proof.
  intros. unfold binds_b. rewrite !andb_true_iff, orb_true_iff, nodupb_spec, !Nat.eqb_eq,
    forallb_forall, Forall_forall.
  split.
  - intros [[[H|H] Hn] Hf]; (split; [| split; [exact Hn | intros x Hx; apply fresh_b_spec; auto]]).
    + left. destruct xs; [reflexivity | discriminate].
    + right. exact H.
  - intros [Hl [Hn Hf]]. split; [split; [| exact Hn] | intros x Hx; apply fresh_b_spec; auto].
    destruct Hl as [H|H]; [left; subst; reflexivity | right; exact H].
Qed.

Definition clauses_b (cerr : option (option ident * list stmt)) (cpanic : option (option ident * list stmt))
    (call : option (list stmt)) : bool :=
  match cerr, cpanic, call with None, None, None => false | _, _, _ => true end.

Lemma clauses_b_spec : forall cerr cpanic call,
  clauses_b cerr cpanic call = true <-> (cerr <> None \/ cpanic <> None \/ call <> None).
Proof.
  intros [a|] [b|] [c|]; simpl; split; intros; try discriminate; try reflexivity;
    try (left; discriminate); try (right; left; discriminate); try (right; right; discriminate).
  intuition congruence.
Qed.

(** W-Low: o destino e o valor, e a disciplina de efeitos do grupo. *)
Definition low_check (C : contract) (u : bool) (G : tenv) (ea ev : expr) : option mut :=
  check_args (type_of C u G) [ea; ev] [TAddress; TUint 256].

Definition low_eff (C : contract) (ea ev : expr) : bool :=
  group_ok C [ea; ev] && forallb (effects_ok C) [ea; ev].

Arguments low_check : simpl never.
Arguments low_eff : simpl never.

(** A lista de uma chamada externa: alvo, valor e argumentos (W-Ext). *)
Definition ext_check (C : contract) (u : bool) (G : tenv) (e0 : expr) (ev : option expr)
    (args : list expr) (d : ident) (ps : list ty) : option mut :=
  check_args (type_of C u G) (e0 :: value_expr ev :: args) (TContract d :: TUint 256 :: ps).

Arguments ext_check : simpl never.

(** [lv = e], e [lv op= e] como [lv = lv op e] (ADR 0027). *)
Definition check_assign (C : contract) (k : kctx) (G : tenv) (lv e : expr) : option (tenv * mut) :=
  let u := k_unck k in
  match lv_type_of C u G lv, type_of C u G e with
  | Some (t, kd, mu1), Some (t2, mu2) =>
      if assign_ok kd t t2 && effects_ok C e
         && (negb (eff C e) || is_simple lv)
         && implb (imm_target C lv) (k_ctor k)
      then Some (G, mut_join (mut_join mu1 mu2) (wr kd))
      else None
  | _, _ => None
  end.

Arguments check_assign : simpl never.

Fixpoint check_stmt (P : program) (C : contract) (k : kctx) (G : tenv) (s : stmt)
    : option (tenv * mut) :=
  let u := k_unck k in
  match s with
  | SDecl t x None =>
      if fresh_b P C G x && decl0_ok t then Some (SMap.set G x t, MPure) else None
  | SDecl t x (Some e) =>
      if fresh_b P C G x && wf_lty t && effects_ok C e then
        match type_of C u G e with
        | Some (t', mu) => if ty_eqb t' t then Some (SMap.set G x t, mu) else None
        | None => None
        end
      else None
  | SAssign lv e => check_assign C k G lv e
  | SOpAssign op t m lv e => check_assign C k G lv (EBin op t m lv e)
  | SCall f args xs =>
      match find_fun (c_funs C) f with
      | Some fd =>
          if negb (ext_only (fd_vis fd)) && group_ok C args && forallb (effects_ok C) args
             && binds_b P C G xs (List.length (fd_rets fd))
          then
            match check_args (type_of C u G) args (map snd (fd_params fd)) with
            | Some mu => Some (tenv_opt G xs (map snd (fd_rets fd)), mut_join mu (mut_of (fd_mut fd)))
            | None => None
            end
          else None
      | None => None
      end
  | SBlock ss =>
      match check_seq (check_stmt P C) k G ss with
      | Some (_, mu) => Some (G, mu)
      | None => None
      end
  | SUnchecked ss =>
      if u then None
      else
        match check_seq (check_stmt P C) (set_unck k) G ss with
        | Some (_, mu) => Some (G, mu)
        | None => None
        end
  | SIf e s1 s2 =>
      if effects_ok C e && not_decl s1 && not_decl s2 then
        match type_of C u G e, check_stmt P C k G s1, check_stmt P C k G s2 with
        | Some (TBool, mu0), Some (_, mu1), Some (_, mu2) =>
            Some (G, mut_join mu0 (mut_join mu1 mu2))
        | _, _, _ => None
        end
      else None
  | SWhile e s1 =>
      if effects_ok C e && not_decl s1 then
        match type_of C u G e, check_stmt P C (set_loop k) G s1 with
        | Some (TBool, mu0), Some (_, mu1) => Some (G, mut_join mu0 mu1)
        | _, _ => None
        end
      else None
  | SBreak | SContinue => if k_loop k then Some (G, MPure) else None
  | SReturn None => Some (G, MPure)
  | SReturn (Some e) =>
      match k_rets k with
      | [(_, t)] =>
          if effects_ok C e then
            match type_of C u G e with
            | Some (t', mu) => if ty_eqb t' t then Some (G, mu) else None
            | None => None
            end
          else None
      | _ => None
      end
  | SRequire e m =>
      if group_ok C (e :: msg_args m) && forallb (effects_ok C) (e :: msg_args m) then
        match type_of C u G e, check_args (type_of C u G) (msg_args m) (msg_tys m) with
        | Some (TBool, mu1), Some mu2 => Some (G, mut_join mu1 mu2)
        | _, _ => None
        end
      else None
  | SAssert e =>
      if effects_ok C e then
        match type_of C u G e with
        | Some (TBool, mu) => Some (G, mu)
        | _ => None
        end
      else None
  | SRevert m =>
      if forallb (effects_ok C) (msg_args m) then
        match check_args (type_of C u G) (msg_args m) (msg_tys m) with
        | Some mu => Some (G, mu)
        | None => None
        end
      else None
  | SDelete lv =>
      match lv_type_of C u G lv with
      | Some (t, kd, mu) =>
          if deletable kd t && implb (imm_target C lv) (k_ctor k)
          then Some (G, mut_join mu (wr kd)) else None
      | None => None
      end
  | SPush lv None =>
      match lv_type_of C u G lv with
      | Some (TDArray _, _, mu) => Some (G, mut_join mu MMut)
      | _ => None
      end
  | SPush lv (Some e) =>
      match lv_type_of C u G lv, type_of C u G e with
      | Some (TDArray et, _, mu), Some (t2, mu') =>
          if assign_ok KStore et t2 && effects_ok C e
             && (negb (eff C e) || is_simple lv)
          then Some (G, mut_join (mut_join mu mu') MMut)
          else None
      | _, _ => None
      end
  | SPop lv =>
      match lv_type_of C u G lv with
      | Some (TDArray _, _, mu) => Some (G, mut_join mu MMut)
      | _ => None
      end
  | SEmit ev args =>
      match find_event (c_events C) ev with
      | Some ed =>
          if group_ok C args && forallb (effects_ok C) args && indexed_ok C (ev_params ed) args
          then
            match check_args (type_of C u G) args (map fst (ev_params ed)) with
            | Some mu => Some (G, mut_join mu MMut)
            | None => None
            end
          else None
      | None => None
      end
  | SRevertErr er args =>
      match find_error (c_errors C) er with
      | Some ed =>
          if group_ok C args && forallb (effects_ok C) args then
            match check_args (type_of C u G) args (er_params ed) with
            | Some mu => Some (G, mu)
            | None => None
            end
          else None
      | None => None
      end
  | SRequireErr e er args =>
      match find_error (c_errors C) er with
      | Some ed =>
          if group_ok C (e :: args) && forallb (effects_ok C) (e :: args) then
            match type_of C u G e, check_args (type_of C u G) args (er_params ed) with
            | Some (TBool, mu1), Some mu2 => Some (G, mut_join mu1 mu2)
            | _, _ => None
            end
          else None
      | None => None
      end
  | SMod ps args body =>
      if mod_params_b P C G ps && group_ok C args && forallb (effects_ok C) args then
        match check_args (type_of C u G) args (map snd ps),
              check_seq (check_stmt P C) (kmod k) (tenv_of G ps) body with
        | Some mu1, Some (_, mu2) => Some (G, mut_join mu1 mu2)
        | _, _ => None
        end
      else None
  | SPlace ss =>
      match k_mod k with
      | Some (rs, c) =>
          if negb (k_loop k) && negb (k_unck k) then
            match check_seq (check_stmt P C) (kplace rs c) G ss with
            | Some (_, mu) => Some (G, mu)
            | None => None
            end
          else None
      | None => None
      end
  | SExt e0 f ps rs m ev args xs =>
      match type_of C u G e0 with
      | Some (TContract d, _) =>
          if forallb decl0_ok ps && forallb decl0_ok rs && ev_ok ev m
             && binds_b P C G xs (List.length rs) && effects_ok C (EExt e0 f ps rs m ev args) then
            match ext_check C u G e0 ev args d ps with
            | Some mu => Some (tenv_opt G xs rs, mut_join mu (mut_of m))
            | None => None
            end
          else None
      | _ => None
      end
  | SLow kt ea ev =>
      if low_eff C ea ev then
        match low_check C u G ea ev, lt_check P C G kt with
        | Some mu, Some G' => Some (G', mut_join mu MMut)
        | _, _ => None
        end
      else None
  | STry e0 f ps rs m ev args rets body cerr cpanic call =>
      match type_of C u G e0 with
      | Some (TContract d, _) =>
          if forallb decl0_ok ps && forallb decl0_ok rs && ev_ok ev m
             && effects_ok C (EExt e0 f ps rs m ev args)
             && (Nat.eqb (List.length rets) 0 || Nat.eqb (List.length rets) (List.length rs))
             && nodupb (somes rets) && forallb (fresh_b P C G) (somes rets)
             && pfresh_b P C G cerr && pfresh_b P C G cpanic && clauses_b cerr cpanic call then
            match ext_check C u G e0 ev args d ps,
                  check_seq (check_stmt P C) k (tenv_opt G rets rs) body,
                  match cerr with
                  | Some (_, b) => check_seq (check_stmt P C) k (ebind G cerr) b
                  | None => Some (G, MPure)
                  end,
                  match cpanic with
                  | Some (_, b) => check_seq (check_stmt P C) k (pbind G cpanic) b
                  | None => Some (G, MPure)
                  end,
                  match call with
                  | Some b => check_seq (check_stmt P C) k G b
                  | None => Some (G, MPure)
                  end with
            | Some mu0, Some (_, mu1), Some (_, mue), Some (_, mup), Some (_, mua) =>
                Some (G, mut_join (mut_join mu0 (mut_of m))
                                  (mut_join mu1 (mut_join mue (mut_join mup mua))))
            | _, _, _, _, _ => None
            end
          else None
      | _ => None
      end
  end.

Definition check_stmts (P : program) (C : contract) : kctx -> tenv -> list stmt
    -> option (tenv * mut) :=
  check_seq (check_stmt P C).

Lemma check_seq_sound : forall P C ss k G G' mu,
  Forall (fun s => forall k G G' mu, check_stmt P C k G s = Some (G', mu) ->
                                     wt_stmt P C k G s G' mu) ss ->
  check_seq (check_stmt P C) k G ss = Some (G', mu) -> wt_stmts P C k G ss G' mu.
Proof.
  induction ss as [|s ss IH]; intros k G G' mu HF H; simpl in H.
  - injection H as <- <-. constructor.
  - inversion HF; subst.
    destruct (check_stmt P C k G s) as [[G1 mu1]|] eqn:E1; [|discriminate].
    destruct (check_seq (check_stmt P C) k G1 ss) as [[G2 mu2]|] eqn:E2; [|discriminate].
    injection H as <- <-. econstructor; eauto.
Qed.

Ltac some_eq :=
  match goal with H : Some _ = Some _ |- _ => injection H as; subst end.

Theorem check_stmt_sound : forall P C s k G G' mu,
  check_stmt P C k G s = Some (G', mu) -> wt_stmt P C k G s G' mu.
Proof.
  intros P C s. induction s using stmt_ind'; intros k G G' mu Hc; simpl in Hc.
  - destruct init as [e|].
    + destruct (fresh_b P C G x) eqn:Hf; [|discriminate].
      destruct (wf_lty t) eqn:Hw; [|discriminate].
      destruct (effects_ok C e) eqn:He; [|discriminate]. simpl in Hc.
      apply fresh_b_spec in Hf.
      destruct (type_of C (k_unck k) G e) as [[t' mu1]|] eqn:Et; [|discriminate].
      destruct (ty_eqb_spec t' t); [|discriminate]. subst. some_eq.
      constructor; auto. now apply type_of_sound.
    + destruct (fresh_b P C G x) eqn:Hf; [|discriminate].
      destruct (decl0_ok t) eqn:Hw; [|discriminate]. simpl in Hc.
      apply fresh_b_spec in Hf. some_eq. now constructor.
  - unfold check_assign in Hc.
    destruct (lv_type_of C (k_unck k) G lv) as [[[t kd] mu1]|] eqn:El; [|discriminate].
    destruct (type_of C (k_unck k) G e) as [[t2 mu2]|] eqn:Et; [|discriminate].
    destruct (assign_ok kd t t2) eqn:Hv; [|discriminate].
    destruct (effects_ok C e) eqn:He; [|discriminate].
    destruct (negb (eff C e) || is_simple lv) eqn:Hs; [|discriminate].
    destruct (implb (imm_target C lv) (k_ctor k)) eqn:Hm; [|discriminate].
    simpl in Hc. some_eq.
    eapply W_Assign; [apply lv_type_of_correct; exact El | exact Hv
                     | now apply type_of_sound | exact He
                     | intro Hef; rewrite Hef in Hs; exact Hs
                     | intro Hi; rewrite Hi in Hm; exact Hm].
  - destruct (find_fun (c_funs C) f) as [fd|] eqn:Ef; [|discriminate].
    destruct (ext_only (fd_vis fd)) eqn:Hx; [discriminate|].
    destruct (group_ok C args) eqn:Hg; [|discriminate].
    destruct (forallb (effects_ok C) args) eqn:He; [|discriminate].
    destruct (binds_b P C G xs (List.length (fd_rets fd))) eqn:Hb; [|discriminate]. simpl in Hc.
    apply binds_b_spec in Hb as [Hl [Hn Hf]].
    destruct (check_args (type_of C (k_unck k) G) args (map snd (fd_params fd)))
      as [mu1|] eqn:Ea; [|discriminate].
    some_eq. econstructor; eauto. now apply check_args_correct.
  - destruct (check_seq (check_stmt P C) k G ss) as [[G1 mu1]|] eqn:E; [|discriminate].
    some_eq. econstructor. eapply check_seq_sound; eauto.
  - destruct (k_unck k) eqn:Eu; [discriminate|].
    destruct (check_seq (check_stmt P C) (set_unck k) G ss) as [[G1 mu1]|] eqn:E;
      [|discriminate].
    some_eq. econstructor; eauto. eapply check_seq_sound; eauto.
  - destruct (effects_ok C e) eqn:He; [|discriminate].
    destruct (not_decl s1) eqn:Hd1; [|discriminate].
    destruct (not_decl s2) eqn:Hd2; [|discriminate]. simpl in Hc.
    destruct (type_of C (k_unck k) G e) as [[[] mu0]|] eqn:Et; try discriminate.
    destruct (check_stmt P C k G s1) as [[G1 mu1]|] eqn:E1; [|discriminate].
    destruct (check_stmt P C k G s2) as [[G2 mu2]|] eqn:E2; [|discriminate].
    some_eq. econstructor; eauto. now apply type_of_sound.
  - destruct (effects_ok C e) eqn:He; [|discriminate].
    destruct (not_decl s) eqn:Hd; [|discriminate]. simpl in Hc.
    destruct (type_of C (k_unck k) G e) as [[[] mu0]|] eqn:Et; try discriminate.
    destruct (check_stmt P C (set_loop k) G s) as [[G1 mu1]|] eqn:E1; [|discriminate].
    some_eq. econstructor; eauto. now apply type_of_sound.
  - destruct (k_loop k) eqn:E; [|discriminate]. some_eq. now constructor.
  - destruct (k_loop k) eqn:E; [|discriminate]. some_eq. now constructor.
  - destruct e as [e|].
    + destruct (k_rets k) as [|[y t] [|]] eqn:Er; try discriminate.
      destruct (effects_ok C e) eqn:Ee; [|discriminate].
      destruct (type_of C (k_unck k) G e) as [[t' mu1]|] eqn:Et; [|discriminate].
      destruct (ty_eqb_spec t' t); [|discriminate]. subst. some_eq.
      econstructor; eauto. now apply type_of_sound.
    + some_eq. now constructor.
  - match type of Hc with context [if ?c then _ else _] => destruct c eqn:Hg; [|discriminate] end.
    apply andb_true_iff in Hg as [Hg He].
    destruct (type_of C (k_unck k) G e) as [[[] mu1]|] eqn:Et; try discriminate.
    destruct (check_args (type_of C (k_unck k) G) (msg_args m) (msg_tys m))
      as [mu2|] eqn:Ea; [|discriminate].
    some_eq. eapply W_Require; [now apply type_of_sound | now apply check_args_correct
                               | exact Hg | exact He].
  - destruct (forallb (effects_ok C) (msg_args m)) eqn:He; [|discriminate].
    destruct (check_args (type_of C (k_unck k) G) (msg_args m) (msg_tys m))
      as [mu1|] eqn:Ea; [|discriminate].
    some_eq. eapply W_Revert; [now apply check_args_correct | exact He].
  - destruct (effects_ok C e) eqn:Ee; [|discriminate].
    destruct (type_of C (k_unck k) G e) as [[[] mu1]|] eqn:Et; try discriminate.
    some_eq. constructor; auto. now apply type_of_sound.
  - destruct (lv_type_of C (k_unck k) G lv) as [[[t kd] mu1]|] eqn:El; [|discriminate].
    destruct (deletable kd t) eqn:Hd; [|discriminate].
    destruct (implb (imm_target C lv) (k_ctor k)) eqn:Hm; [|discriminate]. simpl in Hc. some_eq.
    apply deletable_spec in Hd as [Hd1 Hd2].
    eapply W_Delete; [apply lv_type_of_correct; exact El | exact Hd1 | exact Hd2
                     | intro Hi; rewrite Hi in Hm; exact Hm].
  - destruct e as [e|].
    + destruct (lv_type_of C (k_unck k) G lv) as [[[[| | | | | | | | | | | |et|] kd] mu1]|] eqn:El;
        try discriminate.
      destruct (type_of C (k_unck k) G e) as [[t2 mu2]|] eqn:Et; [|discriminate].
      destruct (assign_ok KStore et t2) eqn:Hc1; [|discriminate].
      destruct (effects_ok C e) eqn:He; [|discriminate].
      destruct (negb (eff C e) || is_simple lv) eqn:Hs; [|discriminate].
      simpl in Hc. some_eq.
      eapply W_Push; [apply lv_type_of_correct; exact El | exact Hc1
                     | apply type_of_sound; exact Et | exact He
                     | intro Hef; rewrite Hef in Hs; exact Hs].
    + destruct (lv_type_of C (k_unck k) G lv) as [[[[| | | | | | | | | | | |et|] kd] mu1]|] eqn:El;
        try discriminate.
      some_eq. eapply W_Push0. apply lv_type_of_correct; exact El.
  - destruct (lv_type_of C (k_unck k) G lv) as [[[[| | | | | | | | | | | |et|] kd] mu1]|] eqn:El;
      try discriminate.
    some_eq. eapply W_Pop. apply lv_type_of_correct; exact El.
  - destruct (find_event (c_events C) ev) as [ed|] eqn:Ef; [|discriminate].
    destruct (group_ok C args) eqn:Hg; [|discriminate].
    destruct (forallb (effects_ok C) args) eqn:He; [|discriminate].
    destruct (indexed_ok C (ev_params ed) args) eqn:Hi; [|discriminate]. simpl in Hc.
    destruct (check_args (type_of C (k_unck k) G) args (map fst (ev_params ed)))
      as [mu1|] eqn:Ea; [|discriminate].
    some_eq. econstructor; eauto. now apply check_args_correct.
  - destruct (find_error (c_errors C) er) as [ed|] eqn:Ef; [|discriminate].
    destruct (group_ok C args) eqn:Hg; [|discriminate].
    destruct (forallb (effects_ok C) args) eqn:He; [|discriminate]. simpl in Hc.
    destruct (check_args (type_of C (k_unck k) G) args (er_params ed))
      as [mu1|] eqn:Ea; [|discriminate].
    some_eq. econstructor; eauto. now apply check_args_correct.
  - destruct (find_error (c_errors C) er) as [ed|] eqn:Ef; [|discriminate].
    match type of Hc with context [if ?c then _ else _] => destruct c eqn:Hg; [|discriminate] end.
    apply andb_true_iff in Hg as [Hg He].
    destruct (type_of C (k_unck k) G e) as [[[] mu1]|] eqn:Et; try discriminate.
    destruct (check_args (type_of C (k_unck k) G) args (er_params ed))
      as [mu2|] eqn:Ea; [|discriminate].
    some_eq. eapply W_RequireErr; [now apply type_of_sound | exact Ef
                                  | now apply check_args_correct | exact Hg | exact He].
  - match type of Hc with context [if ?c then _ else _] => destruct c eqn:Hb; [|discriminate] end.
    apply andb_true_iff in Hb as [Hb He]. apply andb_true_iff in Hb as [Hp Hg].
    apply mod_params_b_spec in Hp as [Hn [Hf Hw]].
    destruct (check_args (type_of C (k_unck k) G) args (map snd ps)) as [mu1|] eqn:Ea;
      [|discriminate].
    destruct (check_seq (check_stmt P C) (kmod k) (tenv_of G ps) body) as [[G1 mu2]|] eqn:Eb;
      [|discriminate].
    some_eq. eapply W_Mod; eauto. now apply check_args_correct. eapply check_seq_sound; eauto.
  - destruct (k_mod k) as [[rs c]|] eqn:Em; [|discriminate].
    destruct (k_loop k) eqn:El; [discriminate|]. destruct (k_unck k) eqn:Eu; [discriminate|].
    simpl in Hc.
    destruct (check_seq (check_stmt P C) (kplace rs c) G ss) as [[G1 mu1]|] eqn:E; [|discriminate].
    some_eq. eapply W_Place; eauto. eapply check_seq_sound; eauto.
  - destruct (type_of C (k_unck k) G e0) as [[t0 mu0]|] eqn:E0; [|discriminate].
    destruct t0; try discriminate.
    match type of Hc with context [if ?c then _ else _] => destruct c eqn:Hb; [|discriminate] end.
    apply andb_true_iff in Hb as [Hb He]. apply andb_true_iff in Hb as [Hb Hl].
    apply andb_true_iff in Hb as [Hb Hev]. apply andb_true_iff in Hb as [Hp Hr].
    apply ev_ok_spec in Hev. apply binds_b_spec in Hl as [Hl [Hn Hf]].
    destruct (ext_check C (k_unck k) G e0 ev args d ps) as [mu1|] eqn:Ea; [|discriminate].
    unfold ext_check in Ea.
    injection Hc as <- <-. eapply W_Ext; [apply check_args_correct; exact Ea | exact Hp | exact Hr | exact Hev
                           | exact He | exact Hl | exact Hn | exact Hf].
  - destruct (low_eff C ea ev) eqn:Hb; [|discriminate].
    unfold low_eff in Hb. apply andb_true_iff in Hb as [Hg He].
    destruct (low_check C (k_unck k) G ea ev) as [mu1|] eqn:Ea; [|discriminate].
    destruct (lt_check P C G kt) as [G1|] eqn:El; [|discriminate].
    injection Hc as <- <-. unfold low_check in Ea.
    eapply W_Low; [apply check_args_correct; exact Ea | exact Hg | exact He
                  | apply lt_check_spec; exact El].
  - destruct (type_of C (k_unck k) G e0) as [[t0 mu0']|] eqn:E0; [|discriminate].
    destruct t0 as [| | | | | | |d| | | | | |]; try discriminate.
    match type of Hc with context [if ?c then _ else _] => destruct c eqn:Hb; [|discriminate] end.
    apply andb_true_iff in Hb as [Hb Hcl]. apply andb_true_iff in Hb as [Hb Hpf].
    apply andb_true_iff in Hb as [Hb Hef].
    apply andb_true_iff in Hb as [Hb Hfr]. apply andb_true_iff in Hb as [Hb Hnd].
    apply andb_true_iff in Hb as [Hb Hl]. apply andb_true_iff in Hb as [Hb He].
    apply andb_true_iff in Hb as [Hb Hev]. apply andb_true_iff in Hb as [Hp Hr].
    destruct (ext_check C (k_unck k) G e0 ev args d ps) as [mu0|] eqn:Ea; [|discriminate].
    destruct (check_seq (check_stmt P C) k (tenv_opt G rets rs) body) as [[G1 mu1]|] eqn:Eb;
      [|discriminate].
    destruct (match cerr with Some (_, b) => check_seq (check_stmt P C) k (ebind G cerr) b
              | None => Some (G, MPure) end) as [[Ge mue]|] eqn:Ee; [|discriminate].
    destruct (match cpanic with Some (_, b) => check_seq (check_stmt P C) k (pbind G cpanic) b
              | None => Some (G, MPure) end) as [[Gp mup]|] eqn:Ep; [|discriminate].
    destruct (match call with Some b => check_seq (check_stmt P C) k G b | None => Some (G, MPure) end)
      as [[Ga mua]|] eqn:Ec; [|discriminate].
    injection Hc as <- <-. unfold ext_check in Ea.
    eapply W_Try.
    + apply check_args_correct; exact Ea.
    + exact Hp.
    + exact Hr.
    + apply ev_ok_spec; exact Hev.
    + exact He.
    + apply orb_true_iff in Hl as [Hl|Hl]; [left; destruct rets; [reflexivity | discriminate]
                                          | right; apply Nat.eqb_eq; exact Hl].
    + apply nodupb_spec; exact Hnd.
    + apply Forall_forall. intros x Hin. rewrite forallb_forall in Hfr.
      apply fresh_b_spec. auto.
    + eapply check_seq_sound; eauto.
    + apply pfresh_b_spec; exact Hef.
    + destruct cerr as [[x b]|]; simpl in Ee |- *.
      * eapply check_seq_sound; [apply (H0 x b); reflexivity | exact Ee].
      * injection Ee as <- <-. constructor.
    + apply pfresh_b_spec; exact Hpf.
    + destruct cpanic as [[x b]|]; simpl in Ep |- *.
      * eapply check_seq_sound; [apply (H1 x b); reflexivity | exact Ep].
      * injection Ep as <- <-. constructor.
    + destruct call as [b|]; simpl in Ec |- *.
      * eapply check_seq_sound; [apply H2; reflexivity | exact Ec].
      * injection Ec as <- <-. constructor.
    + apply clauses_b_spec; exact Hcl.
  - unfold check_assign in Hc.
    destruct (lv_type_of C (k_unck k) G lv) as [[[tl kd] mu1]|] eqn:El; [|discriminate].
    destruct (type_of C (k_unck k) G (EBin op t m lv e)) as [[t2 mu2]|] eqn:Et; [|discriminate].
    destruct (assign_ok kd tl t2) eqn:Hv; [|discriminate].
    destruct (effects_ok C (EBin op t m lv e)) eqn:He; [|discriminate].
    destruct (negb (eff C (EBin op t m lv e)) || is_simple lv) eqn:Hs; [|discriminate].
    destruct (implb (imm_target C lv) (k_ctor k)) eqn:Hm; [|discriminate].
    simpl in Hc. some_eq.
    eapply W_OpAssign; [apply lv_type_of_correct; exact El | exact Hv
                       | now apply type_of_sound | exact He
                       | intro Hef; rewrite Hef in Hs; exact Hs
                       | intro Hi; rewrite Hi in Hm; exact Hm].
Qed.

Lemma check_try_complete : forall P C k G e0 d f ps rs m ev args rets body cerr cpanic call
    mu0 G1 mu1 Ge mue Gp mup Ga mua,
  args_typed C (k_unck k) G (e0 :: value_expr ev :: args) (TContract d :: TUint 256 :: ps) mu0 ->
  forallb decl0_ok ps = true -> forallb decl0_ok rs = true -> (ev = None \/ m = Payable) ->
  effects_ok C (EExt e0 f ps rs m ev args) = true ->
  (rets = [] \/ List.length rets = List.length rs) ->
  NoDup (somes rets) -> Forall (fresh P C G) (somes rets) ->
  check_seq (check_stmt P C) k (tenv_opt G rets rs) body = Some (G1, mu1) ->
  pfresh P C G cerr ->
  check_seq (check_stmt P C) k (ebind G cerr) (pbody cerr) = Some (Ge, mue) ->
  pfresh P C G cpanic ->
  check_seq (check_stmt P C) k (pbind G cpanic) (pbody cpanic) = Some (Gp, mup) ->
  check_seq (check_stmt P C) k G (opt_body call) = Some (Ga, mua) ->
  (cerr <> None \/ cpanic <> None \/ call <> None) ->
  check_stmt P C k G (STry e0 f ps rs m ev args rets body cerr cpanic call) =
    Some (G, mut_join (mut_join mu0 (mut_of m)) (mut_join mu1 (mut_join mue (mut_join mup mua)))).
Proof.
  intros P C k G e0 d f ps rs m ev args rets body cerr cpanic call mu0 G1 mu1 Ge mue Gp mup Ga mua
    Ha Hps Hrs Ho He Hr Hn Hf Hb Hpe He0 Hp Hp0 Hc0 Hc.
  apply check_args_correct in Ha.
  destruct (ext_args_inv _ _ _ _ _ _ _ _ _ Ha) as (mu' & muv & mua' & HE0 & _ & _ & _).
  assert (E1 : ev_ok ev m = true) by (apply ev_ok_spec; exact Ho).
  assert (E3 : (Nat.eqb (List.length rets) 0 || Nat.eqb (List.length rets) (List.length rs)) = true).
  { destruct Hr as [-> | Hr]; [reflexivity | rewrite Hr, Nat.eqb_refl; apply orb_true_r]. }
  assert (E4 : nodupb (somes rets) = true) by (apply nodupb_spec; exact Hn).
  assert (E5 : forallb (fresh_b P C G) (somes rets) = true).
  { apply forallb_forall. intros y Hin. apply fresh_b_spec. rewrite Forall_forall in Hf. auto. }
  assert (E6 : pfresh_b P C G cpanic = true) by (apply pfresh_b_spec; exact Hp).
  assert (E6' : pfresh_b P C G cerr = true) by (apply pfresh_b_spec; exact Hpe).
  assert (E7 : clauses_b cerr cpanic call = true) by (apply clauses_b_spec; exact Hc).
  simpl. simpl in He. rewrite HE0, Hps, Hrs, E1, He, E3, E4, E5, E6', E6, E7. simpl.
  unfold ext_check. rewrite Ha, Hb.
  destruct cerr as [[oe be]|]; simpl in He0 |- *; [rewrite He0 | injection He0 as <- <-].
  all: destruct cpanic as [[o b]|]; simpl in Hp0 |- *; [rewrite Hp0 | injection Hp0 as <- <-].
  all: destruct call; simpl in Hc0 |- *; [rewrite Hc0 | injection Hc0 as <- <-].
  all: reflexivity.
Qed.

Ltac rw_all :=
  repeat (first [ rewrite ty_eqb_refl
                | match goal with
                  | H : ?x = _ |- context [?x] =>
                      tryif is_var x then fail else rewrite H
                  end ]; simpl).

Lemma check_assign_complete : forall C k G lv e t te kd mu1 mu2,
  lv_type C (k_unck k) G lv t kd mu1 ->
  assign_ok kd t te = true ->
  has_type C (k_unck k) G e te mu2 ->
  effects_ok C e = true ->
  (eff C e = true -> is_simple lv = true) ->
  (imm_target C lv = true -> k_ctor k = true) ->
  check_assign C k G lv e = Some (G, mut_join (mut_join mu1 mu2) (wr kd)).
Proof.
  intros C k G lv e t te kd mu1 mu2 Hl Ha Ht He Hs Hi. unfold check_assign.
  apply lv_type_of_correct in Hl. apply type_of_correct in Ht.
  rewrite Hl, Ht, Ha, He. simpl.
  destruct (eff C e) eqn:Ee; [rewrite (Hs eq_refl)|]; simpl;
  destruct (imm_target C lv) eqn:Ei; [rewrite (Hi eq_refl)| |rewrite (Hi eq_refl)|]; reflexivity.
Qed.

Theorem check_stmt_complete : forall P C,
  (forall k G s G' mu, wt_stmt P C k G s G' mu -> check_stmt P C k G s = Some (G', mu)) /\
  (forall k G ss G' mu, wt_stmts P C k G ss G' mu ->
     check_seq (check_stmt P C) k G ss = Some (G', mu)).
Proof.
  intros P C. apply wt_mutind; intros;
    (* W_Try *)
    first [eapply check_try_complete; eassumption | idtac]; simpl;
    (* W_Assign e W_OpAssign *)
    first [eapply check_assign_complete; eassumption | idtac];
    repeat match goal with
    | H : fresh _ _ _ _ |- _ => apply fresh_b_spec in H
    | H : has_type _ _ _ _ _ _ |- _ => apply type_of_correct in H
    | H : lv_type _ _ _ _ _ _ _ |- _ => apply lv_type_of_correct in H
    | H : args_typed _ _ _ _ _ _ |- _ => apply check_args_correct in H
    | H1 : delete_ok ?kd ?t = true, H2 : forall kt vt, ?t <> TMapping kt vt
      |- _ => pose proof (proj2 (deletable_spec kd t) (conj H1 H2)); clear H1 H2
    | H1 : _ \/ List.length ?xs = ?n, H2 : NoDup (somes ?xs), H3 : Forall (fresh ?P ?C ?G) (somes ?xs)
      |- _ => pose proof (proj2 (binds_b_spec P C G xs n) (conj H1 (conj H2 H3))); clear H1 H2 H3
    | H1 : NoDup (map fst ?ps), H2 : Forall (fun p => fresh _ _ _ _) ?ps,
      H3 : Forall (fun p => wf_lty _ = true) ?ps |- _ =>
        pose proof (proj2 (mod_params_b_spec _ _ _ ps) (conj H1 (conj H2 H3))); clear H1 H2 H3
    end;
    rw_all;
    try match goal with
        | H : eff ?C ?e = true -> _ |- _ =>
            destruct (eff C e) eqn:?; [rewrite (H eq_refl)|]; simpl
        end;
    try match goal with
        | H : imm_target ?C ?lv = true -> _ |- _ =>
            destruct (imm_target C lv) eqn:?; [rewrite (H eq_refl)|]; simpl
        end;
    try reflexivity.
  (* W_Ext: o tipo do alvo sai da checagem da lista. *)
  all: try match goal with
         H : check_args _ (?e0 :: value_expr ?ev :: _) (TContract _ :: _) = Some _,
         He : effects_ok _ (EExt _ _ _ ?rs ?m _ _) = true,
         Ho : _ \/ _, Hl : binds_b _ _ _ _ _ = true |- _ =>
         destruct (ext_args_inv _ _ _ _ _ _ _ _ _ H) as (? & ? & ? & HE0 & _ & _ & _);
         rewrite HE0;
         assert (E1 : ev_ok ev m = true) by (apply ev_ok_spec; exact Ho);
         simpl in He; rewrite E1; try rewrite Hl; rewrite He; simpl; unfold ext_check; rewrite H;
         reflexivity
       end.
  (* W_Low. *)
  all: try match goal with
         Ha : check_args _ [?ea; ?ev] [TAddress; TUint 256] = Some _,
         Hg : group_ok _ [_; _] = true, He : forallb _ [_; _] = true,
         Hl : lt_ok _ _ _ _ _ |- _ =>
         unfold low_eff, low_check; rewrite Hg, He, Ha; simpl;
         apply lt_check_spec in Hl; rewrite Hl; reflexivity
       end.
  (* W_RequireErr: [forallb] sobre [e :: args] já aparece simplificado. *)
  all: match goal with H : forallb _ (_ :: _) = true |- _ =>
         simpl in H; apply andb_true_iff in H as [? ?] end; rw_all; reflexivity.
Qed.

Corollary check_stmts_correct : forall P C k G ss G' mu,
  check_stmts P C k G ss = Some (G', mu) <-> wt_stmts P C k G ss G' mu.
Proof.
  split.
  - apply check_seq_sound. clear. induction ss; constructor; auto.
    intros. now apply check_stmt_sound.
  - intro H. now apply (check_stmt_complete P C).
Qed.

(** ** Declarações e programa *)

Definition names_ok_b (P : program) (C : contract) (ps : list (ident * ty)) : bool :=
  nodupb (map fst ps) && forallb (fun p => name_free P C (fst p)) ps.

Lemma names_ok_b_spec : forall P C ps, names_ok_b P C ps = true <-> names_ok P C ps.
Proof.
  intros. unfold names_ok_b, names_ok. rewrite andb_true_iff, nodupb_spec, forallb_forall,
    Forall_forall. tauto.
Qed.

Definition params_ok_b (P : program) (C : contract) (ps : list (ident * ty)) : bool :=
  names_ok_b P C ps && forallb (fun p => decl0_ok (snd p)) ps.

Lemma params_ok_b_spec : forall P C ps, params_ok_b P C ps = true <-> params_ok P C ps.
Proof.
  intros. unfold params_ok_b, params_ok. rewrite andb_true_iff, names_ok_b_spec,
    forallb_Forall. tauto.
Qed.

Definition check_fun (P : program) (C : contract) (fd : fun_decl) : bool :=
  names_ok_b P C (fd_params fd ++ fd_rets fd)
  && forallb (fun p => param_ty_ok (fd_vis fd) (snd p)) (fd_params fd)
  && forallb (fun p => ret_ty_ok (fd_vis fd) (snd p)) (fd_rets fd)
  && fun_value_ok fd
  && match check_stmts P C (mkK (fd_rets fd) false false false None)
             (tenv_of SMap.empty (fd_params fd ++ fd_rets fd)) (fd_body fd) with
     | Some (_, mu) => mut_le mu (mut_of (fd_mut fd))
     | None => false
     end.

Definition check_ctor (P : program) (C : contract) (cd : ctor_decl) : bool :=
  params_ok_b P C (cd_params cd)
  && (cd_payable cd || negb (existsb s_uses_value (cd_body cd)))
  && match check_stmts P C (mkK [] false false true None) (tenv_of SMap.empty (cd_params cd))
             (cd_body cd) with
     | Some _ => true
     | None => false
     end.

Definition check_var (C : contract) (vd : var_decl) : bool :=
  wf_ty (vd_type vd) && negb (ext_only (vd_vis vd)) && getter_ok vd
  && implb (vd_immut vd) (is_word (vd_type vd))
  && match vd_init vd with
     | None => true
     | Some e =>
         is_value_type (vd_type vd) && effects_ok C e
         && match type_of C false SMap.empty e with
            | Some (t, _) => ty_eqb t (vd_type vd)
            | None => false
            end
     end.

Definition check_event (ed : event_decl) : bool :=
  forallb (fun p => decl0_ok (fst p)) (ev_params ed)
  && Nat.leb (List.length (filter snd (ev_params ed))) 3.

Definition check_error (ed : error_decl) : bool :=
  forallb decl0_ok (er_params ed).

Lemma check_event_spec : forall ed, check_event ed = true <-> wt_event ed.
Proof.
  intros. unfold check_event, wt_event. rewrite andb_true_iff, forallb_Forall, Nat.leb_le.
  tauto.
Qed.

Lemma check_error_spec : forall ed, check_error ed = true <-> wt_error ed.
Proof. intros. unfold check_error, wt_error. apply forallb_Forall. Qed.

Definition check_alt (P : program) (C : contract) (o : option fun_decl) (recv : bool) : bool :=
  match o with
  | None => true
  | Some fd =>
      check_fun P C fd
      && match fd_params fd with [] => true | _ => false end
      && match fd_rets fd with [] => true | _ => false end
      && match fd_vis fd with External => true | _ => false end
      && match fd_mut fd with Payable => true | Nonpayable => negb recv | _ => false end
  end.

Definition check_contract (P : program) (C : contract) : bool :=
  nodupb (member_names C)
  && forallb (fun x => match find_contract P x with None => true | Some _ => false end)
       (member_names C)
  && forallb (check_var C) (c_vars C)
  && forallb (check_fun P C) (c_funs C)
  && forallb check_event (c_events C)
  && forallb check_error (c_errors C)
  && match c_ctor C with None => true | Some cd => check_ctor P C cd end
  && check_alt P C (c_receive C) true
  && check_alt P C (c_fallback C) false.

Definition typecheck (P : program) : bool :=
  nodupb (map c_name P) && forallb (check_contract P) P.

Lemma check_fun_spec : forall P C fd, check_fun P C fd = true <-> wt_fun P C fd.
Proof.
  intros. unfold check_fun, wt_fun. rewrite !andb_true_iff, names_ok_b_spec, !forallb_Forall.
  split.
  - intros [[[[Hn Hp] Hr] Hv] Hb]. do 4 (split; auto).
    destruct (check_stmts _ _ _ _ _) as [[G' mu]|] eqn:E; [|discriminate].
    exists G', mu. split; auto. now apply check_stmts_correct.
  - intros [Hn [Hp [Hr [Hv [G' [mu [Hb Hm]]]]]]].
    refine (conj (conj (conj (conj Hn Hp) Hr) Hv) _).
    apply check_stmts_correct in Hb. now rewrite Hb.
Qed.

Lemma check_ctor_spec : forall P C cd, check_ctor P C cd = true <-> wt_ctor P C cd.
Proof.
  intros. unfold check_ctor, wt_ctor. rewrite !andb_true_iff, params_ok_b_spec. split.
  - intros [[Hp Hv] Hb]. split; [exact Hp|]. split; [exact Hv|].
    destruct (check_stmts _ _ _ _ _) as [[G' mu]|] eqn:E; [|discriminate].
    exists G', mu. now apply check_stmts_correct.
  - intros [Hp [Hv [G' [mu Hb]]]]. split; [split; assumption|].
    apply check_stmts_correct in Hb. now rewrite Hb.
Qed.

Lemma check_var_spec : forall C vd, check_var C vd = true <-> wt_var C vd.
Proof.
  intros. unfold check_var, wt_var. rewrite !andb_true_iff, negb_true_iff.
  assert (Hi : implb (vd_immut vd) (is_word (vd_type vd)) = true
               <-> (vd_immut vd = true -> is_word (vd_type vd) = true)).
  { destruct (vd_immut vd), (is_word (vd_type vd)); simpl; intuition. }
  rewrite Hi. clear Hi.
  destruct (vd_init vd) as [e|].
  - rewrite !andb_true_iff. split.
    + intros [[[[Hw Hv] Hg] Hi] [[Ht He] Hc]]. repeat split; auto.
      destruct (type_of C false SMap.empty e) as [[t mu]|] eqn:E; [|discriminate].
      destruct (ty_eqb_spec t (vd_type vd)); [|discriminate]. subst.
      exists mu. now apply type_of_sound.
    + intros [Hw [Hv [Hg [Hi [Ht [[mu Hty] He]]]]]]. repeat split; auto.
      apply type_of_correct in Hty. now rewrite Hty, ty_eqb_refl.
  - split; intros; intuition.
Qed.

Lemma check_alt_spec : forall P C o r, check_alt P C o r = true <-> alt_ok P C o r.
Proof.
  intros P C [fd|] r; simpl; [|tauto]. rewrite !andb_true_iff, check_fun_spec.
  destruct (fd_params fd), (fd_rets fd), (fd_vis fd), (fd_mut fd), r; simpl;
    intuition (try discriminate; try congruence).
Qed.

Lemma check_contract_spec : forall P C, check_contract P C = true <-> wt_contract P C.
Proof.
  intros. unfold check_contract, wt_contract. rewrite !andb_true_iff, nodupb_spec.
  rewrite !forallb_forall, !Forall_forall, !check_alt_spec.
  assert (Hc : match c_ctor C with None => true | Some cd => check_ctor P C cd end = true
               <-> match c_ctor C with None => True | Some cd => wt_ctor P C cd end).
  { destruct (c_ctor C); [apply check_ctor_spec | tauto]. }
  rewrite Hc. split.
  - intros [[[[[[[[Hn Hx] Hv] Hf] He] Hr] Hk] Ha] Hb].
    split; [exact Hn|]. split; [|split; [|split; [|split; [|split]]]].
    + intros x Hin. specialize (Hx x Hin). now destruct (find_contract P x).
    + intros vd Hin. now apply check_var_spec, Hv.
    + intros fd Hin. now apply check_fun_spec, Hf.
    + intros ed Hin. now apply check_event_spec, He.
    + intros ed Hin. now apply check_error_spec, Hr.
    + auto.
  - intros [Hn [Hx [Hv [Hf [He [Hr [Hk [Ha Hb]]]]]]]].
    split; [|exact Hb]. split; [|exact Ha]. split; [|exact Hk].
    split; [|intros ed Hin; now apply check_error_spec, Hr].
    split; [|intros ed Hin; now apply check_event_spec, He].
    split; [|intros fd Hin; now apply check_fun_spec, Hf].
    split; [|intros vd Hin; now apply check_var_spec, Hv].
    split; [exact Hn|]. intros x Hin. now rewrite (Hx x Hin).
Qed.

(** T4: o type checker coincide com a relação de tipagem. *)
Theorem typecheck_correct : forall P, typecheck P = true <-> wt_program P.
Proof.
  intros. unfold typecheck, wt_program. rewrite andb_true_iff, nodupb_spec, forallb_forall,
    Forall_forall. split; intros [Hn Hc]; split; auto; intros C Hin;
    now apply check_contract_spec, Hc.
Qed.
