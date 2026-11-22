(** * TypeSafety — T3: segurança de tipos

    Para um programa bem tipado e uma configuração bem formada (valores
    compatíveis com os tipos de Γ, storage compatível com as declarações), o
    interpretador produz um resultado normal, um revert ou [OutOfFuel], nunca
    [Stuck]. Os resultados preservam a boa formação. O teorema final,
    [interp_tx_safe], vale para transações a partir de qualquer estado bem
    formado; os lemas intermediários valem para expressões, lugares, listas,
    chamadas internas e comandos. *)

From Stdlib Require Import ZArith String List Bool Lia.
From SolPbt Require Import Maps Syntax Values State Interp Typing.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Tipagem do storage *)

Inductive sval_ok : sval -> ty -> Prop :=
| SV_Val : forall v t,
    wf_vty t = true ->
    vtype_ok t v = true ->
    sval_ok (SVal v) t
| SV_Map : forall kt vt m,
    wf_ty (TMapping kt vt) = true ->
    (forall z sv, ZMap.get m z = Some sv -> sval_ok sv vt) ->
    sval_ok (SMap vt m) (TMapping kt vt).

Fixpoint path_ty_from (t : ty) (ks : list selector) {struct ks} : option ty :=
  match ks with
  | [] => Some t
  | SelKey _ :: ks' =>
      match t with
      | TMapping _ vt => path_ty_from vt ks'
      | _ => None
      end
  end.

Definition path_ty (C : contract) (s : ident) (ks : list selector) : option ty :=
  match find_var (c_vars C) s with
  | Some vd => path_ty_from (vd_type vd) ks
  | None => None
  end.

Definition store_ok (C : contract) (st : storage) : Prop :=
  forall s vd, find_var (c_vars C) s = Some vd ->
  exists sv, SMap.get st s = Some sv /\ sval_ok sv (vd_type vd).

(** Valores de expressões: tipos valor, ou caminhos de storage bem tipados
    para mapeamentos. *)
Definition val_ok (C : contract) (v : value) (t : ty) : Prop :=
  match t with
  | TMapping _ _ => exists s ks, v = VPtr s ks /\ path_ty C s ks = Some t
  | _ => vtype_ok t v = true
  end.

Definition env_ok (G : tenv) (rho : locals) : Prop :=
  forall x t, SMap.get G x = Some t -> exists v, SMap.get rho x = Some v /\ vtype_ok t v = true.

Definition place_ok (C : contract) (G : tenv) (l : place) (t : ty) : Prop :=
  match l with
  | PVar x => SMap.get G x = Some t
  | PSt s ks => path_ty C s ks = Some t
  end.

(** ** Busca de declarações *)

Lemma find_var_in : forall vs s vd, find_var vs s = Some vd -> In vd vs /\ vd_name vd = s.
Proof.
  induction vs as [|vd' vs IH]; intros s vd H; simpl in H; [discriminate|].
  destruct (String.eqb_spec (vd_name vd') s).
  - injection H as <-. simpl. auto.
  - apply IH in H as [? ?]. simpl. auto.
Qed.

Lemma find_fun_in : forall fs f fd, find_fun fs f = Some fd -> In fd fs /\ fd_name fd = f.
Proof.
  induction fs as [|fd' fs IH]; intros f fd H; simpl in H; [discriminate|].
  destruct (String.eqb_spec (fd_name fd') f).
  - injection H as <-. simpl. auto.
  - apply IH in H as [? ?]. simpl. auto.
Qed.

Lemma find_contract_in : forall P c C, find_contract P c = Some C -> In C P /\ c_name C = c.
Proof.
  induction P as [|C' P IH]; intros c C H; simpl in H; [discriminate|].
  destruct (String.eqb_spec (c_name C') c).
  - injection H as <-. simpl. auto.
  - apply IH in H as [? ?]. simpl. auto.
Qed.

(** Com nomes distintos, a busca encontra cada declaração pelo seu nome. *)
Lemma find_var_nodup : forall vs vd, NoDup (map vd_name vs) -> In vd vs ->
  find_var vs (vd_name vd) = Some vd.
Proof.
  induction vs as [|vd' vs IH]; intros vd Hn Hin; [destruct Hin|]. simpl.
  inversion Hn; subst. destruct Hin as [<-|Hin].
  - now rewrite String.eqb_refl.
  - destruct (String.eqb_spec (vd_name vd') (vd_name vd)); auto.
    exfalso. apply H1. rewrite e. now apply in_map.
Qed.

(** ** Lemas sobre tipos e valores *)

Lemma wf_vty_wf : forall t, wf_vty t = true -> wf_ty t = true.
Proof. intros t H. unfold wf_vty in H. now apply andb_true_iff in H. Qed.

Lemma wf_vty_value : forall t, wf_vty t = true -> is_value_type t = true.
Proof. intros t H. unfold wf_vty in H. now apply andb_true_iff in H. Qed.

Lemma wf_map_inv : forall kt vt, wf_ty (TMapping kt vt) = true ->
  is_value_type kt = true /\ wf_ty kt = true /\ wf_ty vt = true.
Proof. intros kt vt H. simpl in H. now repeat rewrite andb_true_iff in H. Qed.

Lemma val_ok_vtype : forall C t v, vtype_ok t v = true -> val_ok C v t.
Proof.
  intros C t v H. pose proof (vtype_ok_value_type t v H). destruct t; simpl in *; auto.
  discriminate.
Qed.

Lemma val_ok_value_type : forall C t v, is_value_type t = true ->
  val_ok C v t -> vtype_ok t v = true.
Proof. intros C t v Ht H. destruct t; simpl in *; auto; discriminate. Qed.

Lemma vtype_bool : forall v, vtype_ok TBool v = true -> exists b, v = VBool b.
Proof. intros v H. destruct v; simpl in H; try discriminate; eauto. Qed.

Lemma vtype_int : forall t v, vtype_ok t v = true -> t <> TBool -> exists z, v = VInt z.
Proof.
  intros t v H Hne. destruct t, v; simpl in H; try discriminate; eauto; congruence.
Qed.

Lemma zero_sv_ok : forall t, wf_ty t = true -> sval_ok (zero_sv t) t.
Proof.
  intros t H. destruct t as [|n| |kt vt].
  - apply SV_Val; [reflexivity | apply zero_value_ok; reflexivity].
  - assert (Hw : wf_vty (TUint n) = true) by (unfold wf_vty; simpl in *; exact H).
    apply SV_Val; [exact Hw | apply zero_value_ok; exact Hw].
  - apply SV_Val; [reflexivity | apply zero_value_ok; reflexivity].
  - apply SV_Map; [exact H|]. intros z sv Hg. rewrite ZMap.get_empty in Hg. discriminate.
Qed.

Lemma sval_ok_wf : forall sv t, sval_ok sv t -> wf_ty t = true.
Proof. intros sv t H. inversion H; subst; auto. now apply wf_vty_wf. Qed.

Lemma get_or_zero_ok : forall kt vt m z,
  sval_ok (SMap vt m) (TMapping kt vt) -> sval_ok (get_or_zero vt m z) vt.
Proof.
  intros kt vt m z H. inversion H; subst. unfold get_or_zero.
  destruct (ZMap.get m z) eqn:E; eauto.
  apply zero_sv_ok. now apply wf_map_inv in H3 as (_ & _ & ?).
Qed.

Lemma path_ty_from_wf : forall ks t t', wf_ty t = true ->
  path_ty_from t ks = Some t' -> wf_ty t' = true.
Proof.
  induction ks as [|[k] ks IH]; intros t t' Hw H; simpl in H.
  - injection H as <-. exact Hw.
  - destruct t; try discriminate. apply wf_map_inv in Hw as (_ & _ & Hv). eauto.
Qed.

Lemma path_ty_from_app : forall ks t k,
  path_ty_from t (ks ++ [SelKey k]) =
  match path_ty_from t ks with Some (TMapping _ vt) => Some vt | _ => None end.
Proof.
  induction ks as [|[k'] ks IH]; intros t k; simpl.
  - now destruct t.
  - destruct t; auto.
Qed.

Lemma read_sv_ok : forall ks sv t t',
  sval_ok sv t -> path_ty_from t ks = Some t' ->
  exists sv', read_sv sv ks = Some sv' /\ sval_ok sv' t'.
Proof.
  induction ks as [|[k] ks IH]; intros sv t t' Hs Hp; simpl in *.
  - injection Hp as <-. eauto.
  - destruct t; try discriminate. inversion Hs; subst; [discriminate|].
    eapply IH; [eapply get_or_zero_ok; eauto | exact Hp].
Qed.

Lemma write_sv_ok : forall ks sv t t' v,
  sval_ok sv t -> path_ty_from t ks = Some t' -> is_value_type t' = true ->
  vtype_ok t' v = true ->
  exists sv', write_sv sv ks v = Some sv' /\ sval_ok sv' t.
Proof.
  induction ks as [|[k] ks IH]; intros sv t t' v Hs Hp Hv Hok; simpl in *.
  - injection Hp as <-. inversion Hs; subst; [|discriminate].
    eexists. split; [reflexivity|]. now constructor.
  - destruct t; try discriminate. inversion Hs; subst; [discriminate|].
    destruct (IH (get_or_zero t2 m k) t2 t' v) as [sv' [Hw Hok']];
      eauto using get_or_zero_ok.
    rewrite Hw. eexists. split; [reflexivity|].
    constructor; auto. intros z sv0 Hg. rewrite ZMap.get_set in Hg.
    destruct (Z.eqb_spec z k); [injection Hg as <-; exact Hok' | eauto].
Qed.

(** ** Invariantes do estado *)

Section Invariants.
  Variable P : program.

  Definition state_ok (sg : state) : Prop :=
    forall a acc cn, ZMap.get sg a = Some acc -> acc_code acc = Some cn ->
    exists C, find_contract P cn = Some C /\ store_ok C (acc_store acc).

  (** A conta em execução existe, tem o storage do contrato do quadro e, se
      já tem código, é esse contrato. *)
  Definition frame_ok (F : frame) (sg : state) : Prop :=
    exists acc, ZMap.get sg (fr_this F) = Some acc /\
      store_ok (fr_contract F) (acc_store acc) /\
      (forall cn, acc_code acc = Some cn -> find_contract P cn = Some (fr_contract F)).

  Definition inv (F : frame) (sg : state) : Prop := frame_ok F sg /\ state_ok sg.

  (** O contrato do quadro é bem tipado e os valores do ambiente cabem nos
      seus tipos. *)
  Definition frame_wf (F : frame) : Prop :=
    wt_contract P (fr_contract F) /\
    forall a, vtype_ok (env_ty a) (env_value F a) = true.

  Lemma path_ty_wf : forall F s ks t,
    frame_wf F -> path_ty (fr_contract F) s ks = Some t -> wf_ty t = true.
  Proof.
    intros F s ks t [[_ [_ [Hv _]]] _] H. unfold path_ty in H.
    destruct (find_var (c_vars (fr_contract F)) s) as [vd|] eqn:E; [|discriminate].
    eapply path_ty_from_wf; [|exact H].
    apply find_var_in in E as [Hin _].
    rewrite Forall_forall in Hv. now destruct (Hv vd Hin).
  Qed.

  Lemma read_storage_ok : forall F sg s ks t,
    frame_ok F sg -> path_ty (fr_contract F) s ks = Some t ->
    exists sv, read_storage sg (fr_this F) s ks = Some sv /\ sval_ok sv t.
  Proof.
    intros F sg s ks t [acc [Ha [Hst _]]] Hp. unfold path_ty in Hp.
    destruct (find_var (c_vars (fr_contract F)) s) as [vd|] eqn:Ev; [|discriminate].
    destruct (Hst s vd Ev) as [sv [Hg Hs]].
    unfold read_storage. rewrite Ha, Hg. eapply read_sv_ok; eauto.
  Qed.

  Lemma write_storage_ok : forall F sg s ks t v,
    inv F sg -> path_ty (fr_contract F) s ks = Some t -> is_value_type t = true ->
    vtype_ok t v = true ->
    exists sg', write_storage sg (fr_this F) s ks v = Some sg' /\ inv F sg'.
  Proof.
    intros F sg s ks t v [[acc [Ha [Hst Hc]]] Hso] Hp Hv Hok. unfold path_ty in Hp.
    destruct (find_var (c_vars (fr_contract F)) s) as [vd|] eqn:Ev; [|discriminate].
    destruct (Hst s vd Ev) as [sv [Hg Hs]].
    destruct (write_sv_ok ks sv (vd_type vd) t v Hs Hp Hv Hok) as [sv' [Hw Hs']].
    unfold write_storage. rewrite Ha, Hg, Hw. eexists. split; [reflexivity|].
    assert (Hst' : store_ok (fr_contract F) (SMap.set (acc_store acc) s sv')).
    { intros s' vd' Ev'. rewrite SMap.get_set. destruct (String.eqb_spec s' s).
      - subst. rewrite Ev in Ev'. injection Ev' as <-. eauto.
      - eauto. }
    split.
    - exists (mkAccount (acc_code acc) (SMap.set (acc_store acc) s sv')).
      rewrite ZMap.get_set_eq. simpl. auto.
    - intros a acc' cn Ha' Hc'. rewrite ZMap.get_set in Ha'.
      destruct (Z.eqb_spec a (fr_this F)).
      + injection Ha' as <-. simpl in Hc'. exists (fr_contract F). auto.
      + eauto.
  Qed.

  Lemma load_ok : forall F rho sg G l t,
    frame_ok F sg -> env_ok G rho -> place_ok (fr_contract F) G l t ->
    exists v, load F rho sg l = Some v /\ val_ok (fr_contract F) v t.
  Proof.
    intros F rho sg G l t Hf He Hp. destruct l as [x|s ks]; simpl in *.
    - destruct (He x t Hp) as [v [Hg Hv]]. exists v. split; auto. now apply val_ok_vtype.
    - destruct (read_storage_ok F sg s ks t Hf Hp) as [sv [Hr Hs]]. rewrite Hr.
      inversion Hs; subst.
      + exists v. split; auto. now apply val_ok_vtype.
      + exists (VPtr s ks). split; auto. simpl. eauto.
  Qed.

  Lemma store_place_ok : forall F rho sg G l t v,
    inv F sg -> env_ok G rho -> place_ok (fr_contract F) G l t ->
    is_value_type t = true -> vtype_ok t v = true ->
    exists rho' sg', store F rho sg l v = Some (rho', sg') /\ env_ok G rho' /\ inv F sg'.
  Proof.
    intros F rho sg G l t v Hi He Hp Hv Hok. destruct l as [x|s ks]; simpl in *.
    - exists (SMap.set rho x v), sg. split; [reflexivity|]. split; auto.
      intros y ty Hy. rewrite SMap.get_set. destruct (String.eqb_spec y x).
      + subst. rewrite Hp in Hy. injection Hy as <-. eauto.
      + eauto.
    - destruct (write_storage_ok F sg s ks t v Hi Hp Hv Hok) as [sg' [Hw Hi']].
      rewrite Hw. eauto.
  Qed.
End Invariants.

(** ** Ambientes locais *)

Lemma env_ok_mono : forall G G' rho,
  (forall x t, SMap.get G x = Some t -> SMap.get G' x = Some t) ->
  env_ok G' rho -> env_ok G rho.
Proof. intros G G' rho Hext H x t Hx. eauto. Qed.

Lemma env_ok_set_fresh : forall G rho x t v,
  SMap.get G x = None -> vtype_ok t v = true -> env_ok G rho ->
  env_ok (SMap.set G x t) (SMap.set rho x v) /\ env_ok G (SMap.set rho x v).
Proof.
  intros G rho x t v Hx Hv He. split; intros y ty Hy.
  - rewrite SMap.get_set in Hy |- *. destruct (String.eqb_spec y x).
    + injection Hy as <-. eauto.
    + eauto.
  - rewrite SMap.get_set. destruct (String.eqb_spec y x).
    + subst. congruence.
    + eauto.
Qed.

Lemma env_ok_set_typed : forall G rho x t v,
  SMap.get G x = Some t -> vtype_ok t v = true -> env_ok G rho ->
  env_ok G (SMap.set rho x v).
Proof.
  intros G rho x t v Hx Hv He y ty Hy. rewrite SMap.get_set.
  destruct (String.eqb_spec y x).
  - subst. rewrite Hx in Hy. injection Hy as <-. eauto.
  - eauto.
Qed.

Lemma env_ok_restrict : forall G rho rho',
  env_ok G rho -> env_ok G rho' -> env_ok G (SMap.restrict rho' rho).
Proof.
  intros G rho rho' H H' x t Hx. rewrite SMap.get_restrict.
  destruct (H x t Hx) as [v [Hv _]]. rewrite Hv. eauto.
Qed.

Lemma NoDup_app_disj : forall (l1 l2 : list ident) x,
  NoDup (l1 ++ l2) -> In x l1 -> ~ In x l2.
Proof.
  induction l1 as [|y l1 IH]; intros l2 x Hn Hin; [destruct Hin|].
  simpl in Hn. inversion Hn; subst. destruct Hin as [<-|Hin].
  - intro H. apply H1. apply in_or_app. auto.
  - eauto.
Qed.

Lemma tenv_of_notin : forall ps G x,
  ~ In x (map fst ps) -> SMap.get (tenv_of G ps) x = SMap.get G x.
Proof.
  induction ps as [|[y t] ps IH]; intros G x Hx; simpl in *; auto.
  rewrite IH by tauto. apply SMap.get_set_neq. intro; subst; tauto.
Qed.

Lemma tenv_of_inv : forall ps G x t,
  SMap.get (tenv_of G ps) x = Some t -> In (x, t) ps \/ SMap.get G x = Some t.
Proof.
  induction ps as [|[y ty] ps IH]; intros G x t H; simpl in *; auto.
  apply IH in H as [H|H]; auto. rewrite SMap.get_set in H.
  destruct (String.eqb_spec x y); [injection H as <-; subst; auto | auto].
Qed.

Lemma tenv_of_in : forall ps G x t,
  NoDup (map fst ps) -> In (x, t) ps -> SMap.get (tenv_of G ps) x = Some t.
Proof.
  induction ps as [|[y ty] ps IH]; intros G x t Hn Hin; [destruct Hin|]. simpl in *.
  inversion Hn; subst. destruct Hin as [Heq|Hin].
  - injection Heq as <- <-. rewrite tenv_of_notin by auto. apply SMap.get_set_eq.
  - eauto.
Qed.

Lemma bind_params_spec : forall ps vs rho,
  Forall2 (fun v t => vtype_ok t v = true) vs (map snd ps) -> NoDup (map fst ps) ->
  exists rho', bind_params rho ps vs = Some rho' /\
    (forall x, ~ In x (map fst ps) -> SMap.get rho' x = SMap.get rho x) /\
    (forall x t, In (x, t) ps -> exists v, SMap.get rho' x = Some v /\ vtype_ok t v = true).
Proof.
  induction ps as [|[y ty] ps IH]; intros vs rho Hf Hn; simpl in *.
  - inversion Hf; subst. exists rho. repeat split; auto. intros x t [].
  - inversion Hf as [|v t' vs' l' Hv Hf']; subst. inversion Hn; subst.
    destruct (IH vs' (SMap.set rho y v) Hf' H2) as [rho' [Hb [Hout Hin]]].
    exists rho'. split; [exact Hb|]. split.
    + intros x Hx. rewrite Hout by tauto. apply SMap.get_set_neq. intro; subst; tauto.
    + intros x t [Heq|Hx].
      * injection Heq as <- <-. rewrite Hout by auto. rewrite SMap.get_set_eq. eauto.
      * eauto.
Qed.

Lemma bind_zero_spec : forall rs rho,
  NoDup (map fst rs) -> Forall (fun p => wf_vty (snd p) = true) rs ->
  (forall x, ~ In x (map fst rs) -> SMap.get (bind_zero rho rs) x = SMap.get rho x) /\
  (forall x t, In (x, t) rs ->
     exists v, SMap.get (bind_zero rho rs) x = Some v /\ vtype_ok t v = true).
Proof.
  induction rs as [|[y ty] rs IH]; intros rho Hn Hw; simpl in *.
  - split; auto. intros x t [].
  - inversion Hn; subst. inversion Hw; subst.
    destruct (IH (SMap.set rho y (zero_value ty)) H2 H4) as [Hout Hin]. split.
    + intros x Hx. rewrite Hout by tauto. apply SMap.get_set_neq. intro; subst; tauto.
    + intros x t [Heq|Hx].
      * injection Heq as <- <-. rewrite Hout by auto. rewrite SMap.get_set_eq.
        eexists; split; [reflexivity|]. now apply zero_value_ok.
      * eauto.
Qed.

Lemma init_locals_ok : forall P C ps rs vs,
  params_ok P C (ps ++ rs) -> Forall2 (fun v t => vtype_ok t v = true) vs (map snd ps) ->
  exists rho0, init_locals ps rs vs = Some rho0 /\
    env_ok (tenv_of SMap.empty (ps ++ rs)) rho0.
Proof.
  intros P C ps rs vs [Hn Hw] Hf. rewrite map_app in Hn.
  assert (Hnp : NoDup (map fst ps)) by (eapply NoDup_app_remove_r; eauto).
  assert (Hnr : NoDup (map fst rs)) by (eapply NoDup_app_remove_l; eauto).
  destruct (bind_params_spec ps vs SMap.empty Hf Hnp) as [rho1 [Hb [_ Hin1]]].
  assert (Hwr : Forall (fun p => wf_vty (snd p) = true) rs).
  { rewrite Forall_forall in Hw |- *. intros p Hp. apply Hw. apply in_or_app. auto. }
  destruct (bind_zero_spec rs rho1 Hnr Hwr) as [Hout Hin2].
  exists (bind_zero rho1 rs). unfold init_locals. rewrite Hb. split; [reflexivity|].
  intros x t Hx. apply tenv_of_inv in Hx as [Hx|Hx]; [|rewrite SMap.get_empty in Hx; discriminate].
  apply in_app_or in Hx as [Hx|Hx].
  - rewrite Hout.
    + eauto.
    + eapply NoDup_app_disj; eauto. change x with (fst (x, t)). now apply in_map.
  - eauto.
Qed.

Lemma get_rets_ok : forall rs G rho,
  env_ok G rho -> (forall y t, In (y, t) rs -> SMap.get G y = Some t) ->
  exists vals, get_rets rho rs = Some vals /\
    Forall2 (fun v t => vtype_ok t v = true) vals (map snd rs).
Proof.
  induction rs as [|[y t] rs IH]; intros G rho He Hr; simpl.
  - eauto.
  - destruct (He y t (Hr y t (or_introl eq_refl))) as [v [Hv Hok]]. rewrite Hv.
    assert (Hr' : forall y' t', In (y', t') rs -> SMap.get G y' = Some t')
      by (intros; apply Hr; simpl; auto).
    destruct (IH G rho He Hr') as [vals [Hg Hf]].
    rewrite Hg. eauto.
Qed.

(** Os comandos só estendem Γ. *)
Lemma wt_ext : forall P C,
  (forall k G s G' mu, wt_stmt P C k G s G' mu ->
     forall x t, SMap.get G x = Some t -> SMap.get G' x = Some t) /\
  (forall k G ss G' mu, wt_stmts P C k G ss G' mu ->
     forall x t, SMap.get G x = Some t -> SMap.get G' x = Some t).
Proof.
  intros P C. apply wt_mutind; intros; auto.
  - destruct f as [Hf _]. rewrite SMap.get_set_neq; auto. intro; subst; congruence.
  - destruct f as [Hf _]. rewrite SMap.get_set_neq; auto. intro; subst; congruence.
Qed.

Lemma lv_has_type : forall C u G lv t k mu,
  lv_type C u G lv t k mu -> is_place lv = true /\ exists mu', has_type C u G lv t mu'.
Proof.
  induction 1.
  - split; [reflexivity|]. eexists. now constructor.
  - split; [reflexivity|]. eexists. now constructor.
  - split; [reflexivity|]. destruct IHlv_type as [_ [mu' Ht]]. eexists. econstructor; eauto.
Qed.

(** ** Operadores *)

Lemma arith_safe : forall C op n m v1 v2,
  is_arith op = true -> wf_vty (TUint n) = true ->
  vtype_ok (TUint n) v1 = true -> vtype_ok (TUint n) v2 = true ->
  exists r, eval_binop op (TUint n) m v1 v2 = Some r /\
    match r with XOk v => val_ok C v (TUint n) | XRev _ => True end.
Proof.
  intros C op n m v1 v2 Ha Hw H1 H2.
  destruct v1 as [|z1|]; try discriminate. destruct v2 as [|z2|]; try discriminate.
  simpl in H1, H2. apply fits_uint_spec in H1, H2.
  assert (Hn : 0 <= n) by (apply andb_true_iff in Hw as [_ Hw]; apply valid_width_pos in Hw; lia).
  assert (Hadj : forall z, match adjust m n z with XOk v => val_ok C v (TUint n)
                                               | XRev _ => True end).
  { intro z. destruct (adjust m n z) eqn:E; auto. simpl. eapply adjust_ok; eauto. }
  destruct op; try discriminate; eexists; (split; [reflexivity|]).
  - apply Hadj.
  - apply Hadj.
  - apply Hadj.
  - destruct (z2 =? 0); [exact I | apply Hadj].
  - destruct (Z.eqb_spec z2 0); [exact I|]. simpl. apply fits_uint_spec.
    pose proof (Z.rem_bound_pos z1 z2 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma cmp_safe : forall C op t m v1 v2,
  cmp_ty op t = true -> vtype_ok t v1 = true -> vtype_ok t v2 = true ->
  exists r, eval_binop op t m v1 v2 = Some r /\
    match r with XOk v => val_ok C v TBool | XRev _ => True end.
Proof.
  intros C op t m v1 v2 Hc H1 H2.
  destruct t; destruct v1; try discriminate; destruct v2; try discriminate;
    destruct op; try discriminate; simpl; eexists; split; reflexivity.
Qed.

(** ** O lema principal *)

Section Safety.
  Variable P : program.

  Definition res_ok (C : contract) (r : xres value) (t : ty) : Prop :=
    match r with XOk v => val_ok C v t | XRev _ => True end.

  Definition out_ok (k : kctx) (o : outcome) : Prop :=
    k_loop k = false -> o <> OBrk /\ o <> OCont.

  Definition rets_ok (k : kctx) (ys : list ident) (G : tenv) : Prop :=
    ys = map fst (k_rets k) /\ forall y t, In (y, t) (k_rets k) -> SMap.get G y = Some t.

  Definition safe_e (n : nat) : Prop :=
    forall F rho sg u G e t mu,
    frame_wf P F -> has_type (fr_contract F) u G e t mu -> env_ok G rho -> inv P F sg ->
    match eval_e n F rho sg e with
    | Ok (r, sg') => res_ok (fr_contract F) r t /\ inv P F sg'
    | OutOfFuel => True
    | Stuck => False
    end.

  Definition safe_p (n : nat) : Prop :=
    forall F rho sg u G e t mu,
    frame_wf P F -> has_type (fr_contract F) u G e t mu -> is_place e = true ->
    env_ok G rho -> inv P F sg ->
    match eval_p n F rho sg e with
    | Ok (XOk l, sg') => place_ok (fr_contract F) G l t /\ inv P F sg'
    | Ok (XRev _, sg') => inv P F sg'
    | OutOfFuel => True
    | Stuck => False
    end.

  Definition safe_l (n : nat) : Prop :=
    forall F rho sg u G es ts mu,
    frame_wf P F -> args_typed (fr_contract F) u G es ts mu -> env_ok G rho -> inv P F sg ->
    match eval_l n F rho sg es with
    | Ok (XOk vs, sg') => Forall2 (fun v t => val_ok (fr_contract F) v t) vs ts /\ inv P F sg'
    | Ok (XRev _, sg') => inv P F sg'
    | OutOfFuel => True
    | Stuck => False
    end.

  Definition safe_c (n : nat) : Prop :=
    forall F sg f vs fd,
    frame_wf P F -> find_fun (c_funs (fr_contract F)) f = Some fd ->
    Forall2 (fun v t => vtype_ok t v = true) vs (map snd (fd_params fd)) -> inv P F sg ->
    match call n F sg f vs with
    | Ok (XOk rets, sg') =>
        Forall2 (fun v t => vtype_ok t v = true) rets (map snd (fd_rets fd)) /\ inv P F sg'
    | Ok (XRev _, sg') => inv P F sg'
    | OutOfFuel => True
    | Stuck => False
    end.

  Definition safe_s (n : nat) : Prop :=
    forall F ys rho sg k G s G' mu,
    frame_wf P F -> wt_stmt P (fr_contract F) k G s G' mu -> env_ok G rho ->
    rets_ok k ys G -> inv P F sg ->
    match exec_s n F ys rho sg s with
    | Ok (o, rho', sg') =>
        env_ok G rho' /\ (o = ONorm -> env_ok G' rho') /\ out_ok k o /\ inv P F sg'
    | OutOfFuel => True
    | Stuck => False
    end.

  Definition safe_ss (n : nat) : Prop :=
    forall F ys rho sg k G ss G' mu,
    frame_wf P F -> wt_stmts P (fr_contract F) k G ss G' mu -> env_ok G rho ->
    rets_ok k ys G -> inv P F sg ->
    match exec_ss n F ys rho sg ss with
    | Ok (o, rho', sg') =>
        env_ok G rho' /\ (o = ONorm -> env_ok G' rho') /\ out_ok k o /\ inv P F sg'
    | OutOfFuel => True
    | Stuck => False
    end.

  Lemma frame_fun_wt : forall F f fd,
    frame_wf P F -> find_fun (c_funs (fr_contract F)) f = Some fd ->
    wt_fun P (fr_contract F) fd.
  Proof.
    intros F f fd [[_ [_ [_ [Hf _]]]] _] H. apply find_fun_in in H as [Hin _].
    rewrite Forall_forall in Hf. auto.
  Qed.

  Lemma params_value_types : forall F f fd,
    frame_wf P F -> find_fun (c_funs (fr_contract F)) f = Some fd ->
    Forall (fun t => is_value_type t = true) (map snd (fd_params fd)).
  Proof.
    intros F f fd Hwf Hf. destruct (frame_fun_wt F f fd Hwf Hf) as [[_ Hp] _].
    rewrite Forall_forall in Hp |- *. intros t Ht. apply in_map_iff in Ht as [[x t'] [<- Hin]].
    apply wf_vty_value. apply (Hp (x, t')). apply in_or_app. auto.
  Qed.

  Lemma forall2_val_vtype : forall C vs ts,
    Forall (fun t => is_value_type t = true) ts ->
    Forall2 (fun v t => val_ok C v t) vs ts -> Forall2 (fun v t => vtype_ok t v = true) vs ts.
  Proof.
    intros C vs ts Hts H. induction H; constructor; inversion Hts; subst; auto.
    now apply val_ok_value_type with C.
  Qed.

  Lemma rets_ok_ext : forall k ys G G',
    (forall x t, SMap.get G x = Some t -> SMap.get G' x = Some t) ->
    rets_ok k ys G -> rets_ok k ys G'.
  Proof. intros k ys G G' Hext [Hys Hr]. split; auto. Qed.

  Ltac out_tac :=
    match goal with
    | H : forall o, o <> OBrk -> o <> OCont -> out_ok ?k o |- out_ok ?k _ =>
        apply H; discriminate
    end.

  Ltac fin :=
    refine (conj _ (conj _ (conj _ _)));
    [ first [ assumption | tauto | auto ]
    | first [ let H := fresh in intro H; discriminate H | intros _; first [assumption | auto] ]
    | first [ out_tac | intro; congruence ]
    | first [ assumption | tauto ] ].

  Lemma safety : forall n,
    safe_e n /\ safe_p n /\ safe_l n /\ safe_c n /\ safe_s n /\ safe_ss n.
  Proof.
    induction n as [|n IH].
    { unfold safe_e, safe_p, safe_l, safe_c, safe_s, safe_ss.
      repeat split; intros; simpl; exact I. }
    destruct IH as (IHe & IHp & IHl & IHc & IHs & IHss).
    (* Avaliação de uma expressão-lugar a partir de [eval_p]. *)
    assert (Hplace : forall F rho sg u G e t mu,
      frame_wf P F -> has_type (fr_contract F) u G e t mu -> is_place e = true ->
      env_ok G rho -> inv P F sg ->
      match (let! r := eval_p n F rho sg e in
             match r with
             | (XOk l, sg') => opt! v := load F rho sg' l in Ok (XOk v, sg')
             | (XRev err, sg') => Ok (XRev err, sg')
             end) with
      | Ok (r, sg') => res_ok (fr_contract F) r t /\ inv P F sg'
      | OutOfFuel => True
      | Stuck => False
      end).
    { intros F rho sg u G e t mu Hwf Ht Hp He Hi.
      specialize (IHp F rho sg u G e t mu Hwf Ht Hp He Hi).
      destruct (eval_p n F rho sg e) as [[[l|err] sg1]| |]; simpl in *; try tauto.
      destruct IHp as [Hpl Hi1]. destruct Hi1 as [Hf1 Hs1].
      destruct (load_ok P F rho sg1 G l t Hf1 He Hpl) as [v [Hl Hv]].
      rewrite Hl. simpl. split; auto. split; auto. }
    split; [|split; [|split; [|split; [|split]]]].
    (* expressões *)
    - intros F rho sg u G e t mu Hwf Ht He Hi.
      destruct Ht as [t0 v Hw Hv|x t0 Hx|s vd Hs|a|e1 mu1 H1
                     |op n0 e1 e2 mu1 mu2 Ha Hw H1 H2|op t0 e1 e2 mu1 mu2 Hc Hw H1 H2
                     |e1 e2 mu1 mu2 H1 H2|e1 e2 mu1 mu2 H1 H2|e1 e2 kt vt mu1 mu2 H1 H2
                     |f args fd y t0 mu0 Hf Hx Hr Ha]; simpl.
      + split; auto. now apply val_ok_vtype.
      + apply (Hplace F rho sg u G (EVar x) t0 MPure); auto. now constructor.
      + apply (Hplace F rho sg u G (EState s) (vd_type vd) MView); auto. now constructor.
      + split; auto. apply val_ok_vtype. apply Hwf.
      + specialize (IHe F rho sg u G e1 TBool mu1 Hwf H1 He Hi).
        destruct (eval_e n F rho sg e1) as [[[v|err] sg1]| |]; simpl in *; try tauto.
        destruct IHe as [Hv Hi1]. simpl in Hv. apply vtype_bool in Hv as [b ->]. simpl.
        split; auto.
      + specialize (IHe F rho sg u G e1 (TUint n0) mu1 Hwf H1 He Hi) as IH1.
        destruct (eval_e n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto.
        destruct IH1 as [Hv1 Hi1].
        specialize (IHe F rho sg1 u G e2 (TUint n0) mu2 Hwf H2 He Hi1) as IH2.
        destruct (eval_e n F rho sg1 e2) as [[[v2|err] sg2]| |]; simpl in *; try tauto.
        destruct IH2 as [Hv2 Hi2]. simpl in Hv1, Hv2.
        destruct (arith_safe (fr_contract F) op n0 (mode_of u) v1 v2 Ha Hw Hv1 Hv2)
          as [r [Hr Hrok]].
        rewrite Hr. simpl. auto.
      + specialize (IHe F rho sg u G e1 t0 mu1 Hwf H1 He Hi) as IH1.
        destruct (eval_e n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto.
        destruct IH1 as [Hv1 Hi1].
        specialize (IHe F rho sg1 u G e2 t0 mu2 Hwf H2 He Hi1) as IH2.
        destruct (eval_e n F rho sg1 e2) as [[[v2|err] sg2]| |]; simpl in *; try tauto.
        destruct IH2 as [Hv2 Hi2].
        assert (Hvt : is_value_type t0 = true) by now apply wf_vty_value.
        apply val_ok_value_type in Hv1, Hv2; auto.
        destruct (cmp_safe (fr_contract F) op t0 (mode_of u) v1 v2 Hc Hv1 Hv2)
          as [r [Hr Hrok]].
        rewrite Hr. simpl. auto.
      + specialize (IHe F rho sg u G e1 TBool mu1 Hwf H1 He Hi) as IH1.
        destruct (eval_e n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto.
        destruct IH1 as [Hv1 Hi1]. simpl in Hv1. apply vtype_bool in Hv1 as [[|] ->]; simpl.
        * specialize (IHe F rho sg1 u G e2 TBool mu2 Hwf H2 He Hi1) as IH2.
          destruct (eval_e n F rho sg1 e2) as [[[v2|err] sg2]| |]; simpl in *; try tauto.
          destruct IH2 as [Hv2 Hi2]. simpl in Hv2. apply vtype_bool in Hv2 as [b ->]. simpl. auto.
        * simpl. auto.
      + specialize (IHe F rho sg u G e1 TBool mu1 Hwf H1 He Hi) as IH1.
        destruct (eval_e n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto.
        destruct IH1 as [Hv1 Hi1]. simpl in Hv1. apply vtype_bool in Hv1 as [[|] ->]; simpl.
        * simpl. auto.
        * specialize (IHe F rho sg1 u G e2 TBool mu2 Hwf H2 He Hi1) as IH2.
          destruct (eval_e n F rho sg1 e2) as [[[v2|err] sg2]| |]; simpl in *; try tauto.
          destruct IH2 as [Hv2 Hi2]. simpl in Hv2. apply vtype_bool in Hv2 as [b ->]. simpl. auto.
      + apply (Hplace F rho sg u G (EIndex e1 e2) vt (mut_join (mut_join mu1 mu2) MView));
          auto. econstructor; eauto.
      + specialize (IHl F rho sg u G args _ mu0 Hwf Ha He Hi) as IHa.
        destruct (eval_l n F rho sg args) as [[[vs|err] sg1]| |]; simpl in *; try tauto.
        destruct IHa as [Hvs Hi1].
        pose proof (params_value_types F f fd Hwf Hf) as Hpv.
        apply forall2_val_vtype in Hvs; auto.
        specialize (IHc F sg1 f vs fd Hwf Hf Hvs Hi1) as IHf.
        destruct (call n F sg1 f vs) as [[[rets|err] sg2]| |]; simpl in *; try tauto.
        destruct IHf as [Hrets Hi2]. rewrite Hr in Hrets. simpl in Hrets.
        inversion Hrets as [|v t' vs' ts' Hv Hnil]; subst. inversion Hnil; subst. simpl.
        split; auto. now apply val_ok_vtype.
    (* lugares *)
    - intros F rho sg u G e t mu Hwf Ht Hp He Hi.
      destruct e; try discriminate; simpl.
      + inversion Ht; subst. split; auto.
      + inversion Ht; subst. split; auto. unfold place_ok, path_ty.
        match goal with H : find_var _ _ = Some _ |- _ => rewrite H end. reflexivity.
      + inversion Ht; subst.
        match goal with
        | H3 : has_type _ _ _ e1 (TMapping ?kt _) ?m1,
          H4 : has_type _ _ _ e2 ?kt ?m2 |- _ =>
            rename H3 into Hty1; rename H4 into Hty2; rename m1 into mu1; rename m2 into mu2
        end.
        specialize (IHe F rho sg u G e1 _ mu1 Hwf Hty1 He Hi) as IH1.
        destruct (eval_e n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto.
        destruct IH1 as [Hv1 Hi1]. simpl in Hv1. destruct Hv1 as [s [ks [-> Hpt]]].
        assert (Hwm : wf_ty (TMapping kt t) = true) by (eapply path_ty_wf; eauto).
        apply wf_map_inv in Hwm as (Hkv & _ & _).
        specialize (IHe F rho sg1 u G e2 kt mu2 Hwf Hty2 He Hi1) as IH2.
        destruct (eval_e n F rho sg1 e2) as [[[v2|err] sg2]| |]; simpl in *; try tauto.
        destruct IH2 as [Hv2 Hi2]. apply val_ok_value_type in Hv2; auto.
        destruct (key_of_value_type kt v2 Hv2) as [z Hz]. rewrite Hz. simpl.
        split; auto. unfold path_ty in Hpt |- *.
        destruct (find_var (c_vars (fr_contract F)) s); [|discriminate].
        rewrite path_ty_from_app, Hpt. reflexivity.
    (* listas *)
    - intros F rho sg u G es ts mu Hwf Ha He Hi.
      destruct Ha as [|e es t ts mu1 mu2 H1 H2]; simpl.
      + auto.
      + specialize (IHe F rho sg u G e t mu1 Hwf H1 He Hi) as IH1.
        destruct (eval_e n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto.
        destruct IH1 as [Hv Hi1].
        specialize (IHl F rho sg1 u G es ts mu2 Hwf H2 He Hi1) as IH2.
        destruct (eval_l n F rho sg1 es) as [[[vs|err] sg2]| |]; simpl in *; try tauto.
        destruct IH2 as [Hvs Hi2]. auto.
    (* chamadas internas *)
    - intros F sg f vs fd Hwf Hf Hvs Hi. simpl. rewrite Hf.
      destruct (frame_fun_wt F f fd Hwf Hf) as [Hpo [Hlen [G' [mu [Hb Hm]]]]].
      destruct (init_locals_ok P (fr_contract F) (fd_params fd) (fd_rets fd) vs Hpo Hvs)
        as [rho0 [Hinit He0]].
      rewrite Hinit.
      assert (Hrets : rets_ok (mkK (fd_rets fd) false false) (map fst (fd_rets fd))
                        (tenv_of SMap.empty (fd_params fd ++ fd_rets fd))).
      { split; [reflexivity|]. intros y t Hin. simpl in Hin. apply tenv_of_in.
        - apply Hpo.
        - apply in_or_app. auto. }
      specialize (IHs F (map fst (fd_rets fd)) rho0 sg (mkK (fd_rets fd) false false) _
                    (SBlock (fd_body fd)) _ mu Hwf (W_Block _ _ _ _ _ _ _ Hb) He0 Hrets Hi)
        as IHb.
      destruct (exec_s n F (map fst (fd_rets fd)) rho0 sg (SBlock (fd_body fd)))
        as [[[o rhof] sg']| |]; auto.
      destruct IHb as [Hef [_ [Hout Hi']]].
      destruct o; simpl; auto.
      + destruct (get_rets_ok (fd_rets fd) _ rhof Hef (proj2 Hrets)) as [vals [Hg Hv]].
        rewrite Hg. simpl. auto.
      + destruct (Hout eq_refl); congruence.
      + destruct (Hout eq_refl); congruence.
      + destruct (get_rets_ok (fd_rets fd) _ rhof Hef (proj2 Hrets)) as [vals [Hg Hv]].
        rewrite Hg. simpl. auto.
    (* comandos *)
    - intros F ys rho sg k G s G' mu Hwf Hs He Hr Hi.
      assert (Hnb : forall o, o <> OBrk -> o <> OCont -> out_ok k o) by (intros; split; auto).
      destruct Hs as [k G t x Hfr Hw|k G t x e mu0 Hfr Hw Ht Heff
                     |k G lv e t kd mu1 mu2 Hlv Hvt Ht Heff Hsim
                     |k G f args fd mu0 Hf Hx Ha Hg Heff
                     |k G ss G1 mu0 Hss|k G ss G1 mu0 Hu Hss
                     |k G e s1 s2 mu0 G1 mu1 G2 mu2 Ht Heff Hd1 Hd2 H1 H2
                     |k G e s1 mu0 G1 mu1 Ht Heff Hd H1
                     |k G Hl|k G Hl|k G Hk|k G y t e mu0 Hk Ht Heff
                     |k G e m mu0 Ht Heff|k G m|k G e mu0 Ht Heff]; simpl.
      + destruct Hfr as [Hx _].
        destruct (env_ok_set_fresh G rho x t (zero_value t) Hx (zero_value_ok t Hw) He)
          as [He1 He2].
        fin.
      + destruct Hfr as [Hx _].
        specialize (IHe F rho sg _ G e t mu0 Hwf Ht He Hi) as IH1.
        destruct (eval_e n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto.
        * destruct IH1 as [Hv Hi1]. apply val_ok_value_type in Hv; [|now apply wf_vty_value].
          destruct (env_ok_set_fresh G rho x t v Hx Hv He) as [He1 He2].
          fin.
        * fin.
      + specialize (IHe F rho sg _ G e t mu2 Hwf Ht He Hi) as IH1.
        destruct (eval_e n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto.
        * destruct IH1 as [Hv Hi1]. apply val_ok_value_type in Hv; auto.
          destruct (lv_has_type _ _ _ _ _ _ _ Hlv) as [Hpl [mu' Hlt]].
          specialize (IHp F rho sg1 _ G lv t mu' Hwf Hlt Hpl He Hi1) as IH2.
          destruct (eval_p n F rho sg1 lv) as [[[l|err] sg2]| |]; simpl in *; try tauto.
          -- destruct IH2 as [Hpo Hi2].
             destruct (store_place_ok P F rho sg2 G l t v Hi2 He Hpo Hvt Hv)
               as [rho' [sg3 [Hst [He' Hi3]]]].
             rewrite Hst. fin.
          -- fin.
        * fin.
      + specialize (IHl F rho sg _ G args _ mu0 Hwf Ha He Hi) as IHa.
        destruct (eval_l n F rho sg args) as [[[vs|err] sg1]| |]; simpl in *; try tauto.
        * destruct IHa as [Hvs Hi1].
          apply forall2_val_vtype in Hvs; [|eapply params_value_types; eauto].
          specialize (IHc F sg1 f vs fd Hwf Hf Hvs Hi1) as IHf.
          destruct (call n F sg1 f vs) as [[[rets|err] sg2]| |]; simpl in *; try tauto.
          -- destruct IHf as [_ Hi2]. fin.
          -- fin.
        * fin.
      + specialize (IHss F ys rho sg k G ss G1 mu0 Hwf Hss He Hr Hi) as IHb.
        destruct (exec_ss n F ys rho sg ss) as [[[o rho'] sg']| |]; simpl in *; try tauto.
        destruct IHb as [He' [_ [Ho Hi']]].
        pose proof (env_ok_restrict G rho rho' He He').
        refine (conj _ (conj _ (conj Ho Hi'))); auto.
      + assert (Hr' : rets_ok (set_unck k) ys G) by exact Hr.
        specialize (IHss F ys rho sg (set_unck k) G ss G1 mu0 Hwf Hss He Hr' Hi) as IHb.
        destruct (exec_ss n F ys rho sg ss) as [[[o rho'] sg']| |]; simpl in *; try tauto.
        destruct IHb as [He' [_ [Ho Hi']]].
        pose proof (env_ok_restrict G rho rho' He He').
        refine (conj _ (conj _ (conj Ho Hi'))); auto.
      + specialize (IHe F rho sg _ G e TBool mu0 Hwf Ht He Hi) as IH1.
        destruct (eval_e n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto.
        * destruct IH1 as [Hv Hi1]. apply vtype_bool in Hv as [b ->]. simpl.
          destruct b.
          -- specialize (IHs F ys rho sg1 k G s1 G1 mu1 Hwf H1 He Hr Hi1) as IHb.
             destruct (exec_s n F ys rho sg1 s1) as [[[o rho'] sg']| |]; tauto.
          -- specialize (IHs F ys rho sg1 k G s2 G2 mu2 Hwf H2 He Hr Hi1) as IHb.
             destruct (exec_s n F ys rho sg1 s2) as [[[o rho'] sg']| |]; tauto.
        * fin.
      + specialize (IHe F rho sg _ G e TBool mu0 Hwf Ht He Hi) as IH1.
        destruct (eval_e n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto.
        * destruct IH1 as [Hv Hi1]. apply vtype_bool in Hv as [b ->]. simpl.
          destruct b.
          -- assert (Hr' : rets_ok (set_loop k) ys G) by exact Hr.
             specialize (IHs F ys rho sg1 (set_loop k) G s1 G1 mu1 Hwf H1 He Hr' Hi1) as IHb.
             destruct (exec_s n F ys rho sg1 s1) as [[[o rho1] sg2]| |]; try tauto.
             destruct IHb as [He1 [_ [_ Hi2]]].
             destruct (loop_exit o) as [o'|] eqn:Hlx.
             ++ refine (conj He1 (conj (fun _ => He1) (conj _ Hi2))).
                intros _. destruct o; simpl in Hlx; try discriminate;
                  injection Hlx as <-; split; discriminate.
             ++ assert (Hw : wt_stmt P (fr_contract F) k G (SWhile e s1) G (mut_join mu0 mu1))
                  by (econstructor; eauto).
                exact (IHs F ys rho1 sg2 k G (SWhile e s1) G _ Hwf Hw He1 Hr Hi2).
          -- fin.
        * fin.
      + fin.
      + fin.
      + fin.
      + specialize (IHe F rho sg _ G e t mu0 Hwf Ht He Hi) as IH1.
        destruct (eval_e n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto.
        * destruct IH1 as [Hv Hi1]. destruct Hr as [Hys Hrin].
          rewrite Hk in Hys. simpl in Hys. subst ys.
          assert (Hy : SMap.get G y = Some t) by (apply Hrin; rewrite Hk; simpl; auto).
          assert (Hvt : is_value_type t = true).
          { destruct t; simpl in Hv; auto. destruct Hv as [? [? [_ Hp]]].
            exfalso. clear -Hy He Hp. destruct (He y _ Hy) as [v' [_ Hv']].
            destruct v'; discriminate. }
          apply val_ok_value_type in Hv; auto.
          pose proof (env_ok_set_typed G rho y t v Hy Hv He).
          fin.
        * fin.
      + specialize (IHe F rho sg _ G e TBool mu0 Hwf Ht He Hi) as IH1.
        destruct (eval_e n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto.
        * destruct IH1 as [Hv Hi1]. apply vtype_bool in Hv as [[|] ->]; simpl;
            fin.
        * fin.
      + fin.
      + specialize (IHe F rho sg _ G e TBool mu0 Hwf Ht He Hi) as IH1.
        destruct (eval_e n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto.
        * destruct IH1 as [Hv Hi1]. apply vtype_bool in Hv as [[|] ->]; simpl;
            fin.
        * fin.
    (* sequências *)
    - intros F ys rho sg k G ss G' mu Hwf Hss He Hr Hi.
      assert (Hnb : forall o, o <> OBrk -> o <> OCont -> out_ok k o) by (intros; split; auto).
      destruct Hss as [k G|k G s ss G1 mu1 G2 mu2 H1 H2]; simpl.
      + fin.
      + specialize (IHs F ys rho sg k G s G1 mu1 Hwf H1 He Hr Hi) as IH1.
        destruct (exec_s n F ys rho sg s) as [[[o rho1] sg1]| |]; simpl in *; try tauto.
        destruct IH1 as [He1 [He1' [Ho Hi1]]].
        pose proof (proj1 (wt_ext P (fr_contract F)) _ _ _ _ _ H1) as Hext.
        destruct o.
        * specialize (He1' eq_refl).
          specialize (IHss F ys rho1 sg1 k G1 ss G2 mu2 Hwf H2 He1'
                        (rets_ok_ext k ys G G1 Hext Hr) Hi1) as IH2.
          destruct (exec_ss n F ys rho1 sg1 ss) as [[[o2 rho2] sg2]| |]; try tauto.
          destruct IH2 as [He2 [He2' [Ho2 Hi2]]].
          refine (conj _ (conj He2' (conj Ho2 Hi2))). eapply env_ok_mono; eauto.
        * refine (conj He1 (conj _ (conj Ho Hi1))). intro Heq. discriminate Heq.
        * refine (conj He1 (conj _ (conj Ho Hi1))). intro Heq. discriminate Heq.
        * refine (conj He1 (conj _ (conj Ho Hi1))). intro Heq. discriminate Heq.
        * refine (conj He1 (conj _ (conj Ho Hi1))). intro Heq. discriminate Heq.
  Qed.
End Safety.

(** ** Transações *)

Lemma args_ok_forall2 : forall ps vs,
  args_ok ps vs = true -> Forall2 (fun v t => vtype_ok t v = true) vs (map snd ps).
Proof.
  induction ps as [|[x t] ps IH]; intros vs H; destruct vs; simpl in H; try discriminate.
  - constructor.
  - apply andb_true_iff in H as [H1 H2]. constructor; auto.
Qed.

Lemma default_storage_get : forall vs s vd,
  find_var vs s = Some vd -> SMap.get (default_storage vs) s = Some (zero_sv (vd_type vd)).
Proof.
  induction vs as [|vd' vs IH]; intros s vd H; cbn [default_storage find_var] in *;
    [discriminate|].
  rewrite SMap.get_set. destruct (String.eqb_spec (vd_name vd') s) as [Heq|Hne].
  - rewrite Heq, String.eqb_refl. injection H as <-. reflexivity.
  - destruct (String.eqb_spec s (vd_name vd')); [subst; contradiction|]. auto.
Qed.

Lemma getter_path_ty : forall t args ks,
  getter_path t args = Some ks ->
  exists t', path_ty_from t ks = Some t' /\ is_value_type t' = true.
Proof.
  induction t as [| | |kt _ vt IH]; intros args ks H; destruct args as [|a args];
    simpl in H; try discriminate.
  - injection H as <-. eexists; split; reflexivity.
  - injection H as <-. eexists; split; reflexivity.
  - injection H as <-. eexists; split; reflexivity.
  - destruct (vtype_ok kt a); [|discriminate].
    destruct (key_of a) as [z|]; [|discriminate].
    destruct (getter_path vt args) as [ks'|] eqn:E; [|discriminate].
    injection H as <-. simpl. eauto.
Qed.

Section TxSafety.
  Variable P : program.
  Hypothesis HP : wt_program P.

  Lemma contract_wt : forall c C, find_contract P c = Some C -> wt_contract P C.
  Proof.
    intros c C H. apply find_contract_in in H as [Hin _].
    destruct HP as [_ HF]. rewrite Forall_forall in HF. auto.
  Qed.

  Lemma vars_nodup : forall C, wt_contract P C -> NoDup (map vd_name (c_vars C)).
  Proof.
    intros C [Hn _]. unfold member_names in Hn. eapply NoDup_app_remove_r; eauto.
  Qed.

  Lemma default_storage_ok : forall C,
    wt_contract P C -> store_ok C (default_storage (c_vars C)).
  Proof.
    intros C [_ [_ [Hv _]]] s vd Hf. rewrite (default_storage_get _ _ _ Hf).
    eexists. split; [reflexivity|]. apply zero_sv_ok.
    apply find_var_in in Hf as [Hin _]. rewrite Forall_forall in Hv.
    now destruct (Hv vd Hin).
  Qed.

  Lemma frame_wf_tx : forall a C from b,
    wt_contract P C -> valid_addr from = true -> valid_block b = true ->
    frame_wf P (mkFrame a C from b).
  Proof.
    intros a C from b HC Hf Hb. split; [exact HC|].
    unfold valid_block in Hb. repeat rewrite andb_true_iff in Hb.
    destruct Hb as [[Ht Hn] Hr]. intros []; simpl; auto.
  Qed.

  Lemma inits_safe : forall fuel F vds sg,
    frame_wf P F -> (forall vd, In vd vds -> In vd (c_vars (fr_contract F))) ->
    inv P F sg ->
    match exec_inits_i fuel F sg vds with
    | Ok (XOk _, sg') => inv P F sg'
    | Ok (XRev _, _) | OutOfFuel => True
    | Stuck => False
    end.
  Proof.
    intros fuel F vds. induction vds as [|vd vds IH]; intros sg Hwf Hin Hi; simpl; auto.
    assert (Hin' : forall vd', In vd' vds -> In vd' (c_vars (fr_contract F)))
      by (intros; apply Hin; simpl; auto).
    destruct (vd_init vd) as [e|] eqn:Hinit; [|apply IH; auto].
    assert (Hvd : wt_var (fr_contract F) vd).
    { destruct Hwf as [[_ [_ [Hv _]]] _]. rewrite Forall_forall in Hv. apply Hv, Hin.
      simpl. auto. }
    destruct Hvd as [Hw [_ Hie]]. rewrite Hinit in Hie.
    destruct Hie as [Hvt [[mu Hty] _]].
    assert (He0 : env_ok SMap.empty SMap.empty)
      by (intros x t Hx; rewrite SMap.get_empty in Hx; discriminate).
    pose proof (proj1 (safety P fuel) F SMap.empty sg false SMap.empty e (vd_type vd) mu
                  Hwf Hty He0 Hi) as Hs.
    destruct (eval_e fuel F SMap.empty sg e) as [[[v|err] sg1]| |]; auto.
    destruct Hs as [Hv Hi1]. simpl in Hv. apply val_ok_value_type in Hv; auto.
    assert (Hpt : path_ty (fr_contract F) (vd_name vd) [] = Some (vd_type vd)).
    { unfold path_ty. rewrite find_var_nodup; auto.
      - apply vars_nodup. apply Hwf.
      - apply Hin. simpl. auto. }
    destruct (write_storage_ok P F sg1 (vd_name vd) [] (vd_type vd) v Hi1 Hpt Hvt Hv)
      as [sg2 [Hws Hi2]].
    rewrite Hws. apply IH; auto.
  Qed.

  Lemma ctor_safe : forall fuel F sg args,
    frame_wf P F -> inv P F sg ->
    args_ok (ctor_params (fr_contract F)) args = true ->
    match exec_ctor_i fuel F sg (c_ctor (fr_contract F)) args with
    | Ok (XOk _, sg') => inv P F sg'
    | Ok (XRev _, _) | OutOfFuel => True
    | Stuck => False
    end.
  Proof.
    intros fuel F sg args Hwf Hi Ha. unfold ctor_params in Ha.
    destruct (c_ctor (fr_contract F)) as [cd|] eqn:Hc; simpl.
    - assert (Hcd : wt_ctor P (fr_contract F) cd).
      { destruct Hwf as [[_ [_ [_ [_ Hk]]]] _]. rewrite Hc in Hk. exact Hk. }
      destruct Hcd as [[Hn Hpw] [G' [mu Hb]]].
      apply args_ok_forall2 in Ha.
      destruct (bind_params_spec (cd_params cd) args SMap.empty Ha Hn)
        as [rho0 [Hbind [_ Hin]]].
      rewrite Hbind.
      assert (He0 : env_ok (tenv_of SMap.empty (cd_params cd)) rho0).
      { intros x t Hx. apply tenv_of_inv in Hx as [Hx|Hx]; eauto.
        rewrite SMap.get_empty in Hx. discriminate. }
      assert (Hr : rets_ok (mkK [] false false) [] (tenv_of SMap.empty (cd_params cd)))
        by (split; [reflexivity | intros y t []]).
      pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (safety P fuel))))) F [] rho0 sg
                    (mkK [] false false) _ (SBlock (cd_body cd)) _ mu Hwf
                    (W_Block _ _ _ _ _ _ _ Hb) He0 Hr Hi) as Hs.
      destruct (exec_s fuel F [] rho0 sg (SBlock (cd_body cd))) as [[[o rho'] sg']| |];
        auto.
      destruct Hs as [_ [_ [Ho Hi']]].
      destruct o; auto; destruct (Ho eq_refl); congruence.
    - destruct args; [exact Hi | discriminate].
  Qed.

  (** T3 para transações: a partir de um estado bem formado, o interpretador
      nunca fica preso, e o estado final é bem formado. *)
  Theorem interp_tx_safe : forall fuel sg t,
    state_ok P sg ->
    match interp_tx fuel P sg t with
    | Ok (_, sg') => state_ok P sg'
    | OutOfFuel => True
    | Stuck => False
    end.
  Proof.
    intros fuel sg t Hso. destruct t as [from to f args b|from a c args b]; simpl.
    - destruct (tx_valid_common sg from b && valid_addr to) eqn:Hv; simpl; auto.
      destruct (has_code sg to) eqn:Hc; simpl; auto.
      unfold has_code in Hc.
      destruct (ZMap.get sg to) as [acc|] eqn:Ha; [|discriminate].
      destruct (acc_code acc) as [cn|] eqn:Hcode; [|discriminate].
      destruct (Hso to acc cn Ha Hcode) as [C [HC Hst]]. rewrite HC.
      unfold tx_valid_common in Hv. repeat rewrite andb_true_iff in Hv.
      destruct Hv as [[[Hfrom Hb] _] Hto].
      pose proof (contract_wt _ _ HC) as HwC.
      pose proof (frame_wf_tx to C from b HwC Hfrom Hb) as Hwf.
      assert (Hi : inv P (mkFrame to C from b) sg).
      { split; auto. exists acc. simpl. repeat split; auto. intros cn' Hcn.
        rewrite Hcode in Hcn. injection Hcn as <-. exact HC. }
      unfold dispatch.
      destruct (find_fun (c_funs C) f) as [fd|] eqn:Hf.
      + destruct (is_external (fd_vis fd)); auto.
        destruct (args_ok (fd_params fd) args) eqn:Hargs; auto.
        apply args_ok_forall2 in Hargs.
        pose proof (proj1 (proj2 (proj2 (proj2 (safety P (fuel))))) (mkFrame to C from b)
                      sg f args fd Hwf Hf Hargs Hi) as Hs.
        destruct (call fuel (mkFrame to C from b) sg f args) as [[[rets|err] sg']| |];
          auto.
        destruct Hs as [_ [_ Hso']]. exact Hso'.
      + destruct (find_var (c_vars C) f) as [vd|] eqn:Hvd; auto.
        destruct (vd_vis vd); auto.
        destruct (getter_path (vd_type vd) args) as [ks|] eqn:Hg; auto.
        destruct (getter_path_ty _ _ _ Hg) as [t' [Hpt Hvt]].
        assert (Hp : path_ty C (vd_name vd) ks = Some t').
        { apply find_var_in in Hvd as Hvd'. destruct Hvd' as [_ Hname].
          unfold path_ty. rewrite Hname, Hvd. exact Hpt. }
        destruct (read_storage_ok P (mkFrame to C from b) sg (vd_name vd) ks t'
                    (proj1 Hi) Hp) as [sv [Hr Hsv]].
        simpl in Hr. rewrite Hr.
        inversion Hsv; subst; [exact Hso | discriminate].
    - destruct (tx_valid_common sg from b && valid_addr a && negb (has_code sg a)) eqn:Hv;
        simpl; auto.
      destruct (find_contract P c) as [C|] eqn:HC; auto.
      destruct (args_ok (ctor_params C) args) eqn:Hargs; simpl; auto.
      unfold tx_valid_common in Hv. repeat rewrite andb_true_iff in Hv.
      destruct Hv as [[[[Hfrom Hb] _] Ha] Hnc].
      pose proof (contract_wt _ _ HC) as HwC.
      pose proof (frame_wf_tx a C from b HwC Hfrom Hb) as Hwf.
      set (sg0 := ZMap.set sg a (mkAccount None (default_storage (c_vars C)))).
      assert (Hi0 : inv P (mkFrame a C from b) sg0).
      { split.
        - exists (mkAccount None (default_storage (c_vars C))). cbn [fr_this fr_contract].
          unfold sg0. rewrite ZMap.get_set_eq. repeat split; auto.
          + now apply default_storage_ok.
          + intros cn Hcn. discriminate.
        - intros a' acc cn Ha' Hcn. unfold sg0 in Ha'. rewrite ZMap.get_set in Ha'.
          destruct (Z.eqb_spec a' a); [injection Ha' as <-; discriminate | eauto]. }
      pose proof (inits_safe fuel (mkFrame a C from b) (c_vars C) sg0 Hwf
                    (fun vd H => H) Hi0) as Hin.
      fold sg0. destruct (exec_inits_i fuel (mkFrame a C from b) sg0 (c_vars C))
        as [[[u|err] sg1]| |]; auto.
      pose proof (ctor_safe fuel (mkFrame a C from b) sg1 args Hwf Hin Hargs) as Hct.
      simpl in Hct.
      destruct (exec_ctor_i fuel (mkFrame a C from b) sg1 (c_ctor C) args)
        as [[[u'|err] sg2]| |]; auto.
      destruct Hct as [[acc [Ha2 [Hst2 _]]] Hso2]. simpl in Ha2.
      unfold set_code. rewrite Ha2.
      intros a' acc' cn Ha' Hcn. rewrite ZMap.get_set in Ha'.
      destruct (Z.eqb_spec a' a).
      + injection Ha' as <-. simpl in Hcn. injection Hcn as <-. eauto.
      + eauto.
  Qed.
End TxSafety.
