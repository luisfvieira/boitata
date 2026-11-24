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
    sval_ok (SMap vt m) (TMapping kt vt)
| SV_Struct : forall s fs svs,
    wf_ty (TStruct s fs) = true ->
    Forall2 sval_ok svs fs ->
    sval_ok (SStruct svs) (TStruct s fs)
| SV_Fix : forall et n m,
    wf_ty (TArray et n) = true ->
    (forall z sv, ZMap.get m z = Some sv -> sval_ok sv et) ->
    sval_ok (SFix et n m) (TArray et n)
| SV_Dyn : forall et n m,
    wf_ty (TDArray et) = true ->
    0 <= n <= 2 ^ 64 ->
    (forall z sv, ZMap.get m z = Some sv -> sval_ok sv et) ->
    sval_ok (SDyn et n m) (TDArray et).

(** O tipo do componente selecionado por [k]. *)
Definition step_ty (t : ty) (k : selector) : option ty :=
  match t, k with
  | TMapping _ vt, SelKey _ => Some vt
  | TStruct _ fs, SelField i => nth_error fs i
  | TArray et _, SelIdx _ | TDArray et, SelIdx _ => Some et
  | _, _ => None
  end.

Fixpoint path_ty_from (t : ty) (ks : list selector) {struct ks} : option ty :=
  match ks with
  | [] => Some t
  | k :: ks' =>
      match step_ty t k with
      | Some t' => path_ty_from t' ks'
      | None => None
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
    para tipos referência (mapeamentos, structs e arrays). *)
Definition val_ok (C : contract) (v : value) (t : ty) : Prop :=
  match t with
  | TMapping _ _ | TStruct _ _ | TArray _ _ | TDArray _ =>
      exists s ks, v = VPtr s ks /\ path_ty C s ks = Some t
  | _ => vtype_ok t v = true
  end.

(** As locais (inclusive ponteiros de storage) têm valores dos tipos de Γ. *)
Definition env_ok (C : contract) (G : tenv) (rho : locals) : Prop :=
  forall x t, SMap.get G x = Some t -> exists v, SMap.get rho x = Some v /\ val_ok C v t.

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

Lemma wf_struct_inv : forall s fs, wf_ty (TStruct s fs) = true ->
  Forall (fun t => wf_ty t = true) fs.
Proof.
  intros s fs H. simpl in H. apply andb_true_iff in H as [_ H].
  induction fs as [|t fs IH]; constructor; apply andb_true_iff in H as [H1 H2]; auto.
Qed.

Lemma wf_elem : forall t et, wf_ty t = true -> elem_ty t = Some et -> wf_ty et = true.
Proof.
  intros [] et Hw He; simpl in *; try discriminate; injection He as <-; auto.
  now repeat rewrite andb_true_iff in Hw.
Qed.

Lemma val_ok_vtype : forall C t v, vtype_ok t v = true -> val_ok C v t.
Proof.
  intros C t v H. pose proof (vtype_ok_value_type t v H).
  destruct t; simpl in *; auto; discriminate.
Qed.

Lemma val_ok_value_type : forall C t v, is_value_type t = true ->
  val_ok C v t -> vtype_ok t v = true.
Proof. intros C t v Ht H. destruct t; simpl in *; auto; discriminate. Qed.

Lemma val_ok_ref : forall C t v, is_value_type t = false ->
  val_ok C v t -> exists s ks, v = VPtr s ks /\ path_ty C s ks = Some t.
Proof. intros C t v Ht H. destruct t; simpl in *; auto; discriminate. Qed.

Lemma vtype_bool : forall v, vtype_ok TBool v = true -> exists b, v = VBool b.
Proof. intros v H. destruct v; simpl in H; try discriminate; eauto. Qed.

Lemma vtype_int : forall t v, vtype_ok t v = true -> t <> TBool -> exists z, v = VInt z.
Proof.
  intros t v H Hne. destruct t, v; simpl in H; try discriminate; eauto; congruence.
Qed.

Lemma Forall2_map_l : forall {A B C} (R : C -> B -> Prop) (f : A -> C) l1 l2,
  Forall2 (fun a b => R (f a) b) l1 l2 -> Forall2 R (map f l1) l2.
Proof. intros A B C R f l1 l2 H. induction H; constructor; auto. Qed.

Lemma zero_sv_ok : forall t, wf_ty t = true -> sval_ok (zero_sv t) t.
Proof.
  induction t using ty_ind'; intros Hw;
    try (match goal with |- sval_ok _ ?t =>
           assert (Hv : wf_vty t = true) by (unfold wf_vty; simpl in *; exact Hw) end;
         apply SV_Val; [exact Hv | apply zero_value_ok; exact Hv]).
  - apply SV_Map; [exact Hw|]. intros z sv Hg. rewrite ZMap.get_empty in Hg. discriminate.
  - simpl. apply SV_Struct; [exact Hw|]. apply Forall2_map_l.
    pose proof (wf_struct_inv _ _ Hw) as Hfs. clear Hw.
    induction H as [|t fs Ht Hfs' IH]; constructor; inversion Hfs; subst; auto.
  - apply SV_Fix; [exact Hw|]. intros z sv Hg. rewrite ZMap.get_empty in Hg. discriminate.
  - apply SV_Dyn; [exact Hw | lia |]. intros z sv Hg. rewrite ZMap.get_empty in Hg.
    discriminate.
Qed.

Lemma sval_ok_wf : forall sv t, sval_ok sv t -> wf_ty t = true.
Proof. intros sv t H. inversion H; subst; auto. now apply wf_vty_wf. Qed.

Lemma sval_ok_value : forall sv t, sval_ok sv t -> is_value_type t = true ->
  exists v, sv = SVal v /\ vtype_ok t v = true.
Proof. intros sv t H Ht. inversion H; subst; simpl in Ht; try discriminate; eauto. Qed.

Lemma sval_ok_not_val : forall v t, sval_ok (SVal v) t -> is_value_type t = true.
Proof. intros v t H. inversion H; subst. now apply wf_vty_value. Qed.

Lemma get_or_zero_ok : forall et m z,
  wf_ty et = true -> (forall z sv, ZMap.get m z = Some sv -> sval_ok sv et) ->
  sval_ok (get_or_zero et m z) et.
Proof.
  intros et m z Hw Hm. unfold get_or_zero.
  destruct (ZMap.get m z) eqn:E; eauto using zero_sv_ok.
Qed.

Lemma Forall2_nth : forall {A B} (R : A -> B -> Prop) l1 l2 i b,
  Forall2 R l1 l2 -> nth_error l2 i = Some b -> exists a, nth_error l1 i = Some a /\ R a b.
Proof.
  intros A B R l1 l2 i b H. revert i. induction H as [|a b' l1 l2 Hab H IH]; intros [|i] Hn;
    simpl in Hn; try discriminate.
  - injection Hn as ->. exists a. simpl. auto.
  - simpl. auto.
Qed.

Lemma Forall2_replace : forall {A B} (R : A -> B -> Prop) l1 l2 i a b,
  Forall2 R l1 l2 -> nth_error l2 i = Some b -> R a b -> Forall2 R (replace_nth l1 i a) l2.
Proof.
  intros A B R l1 l2 i a b H. revert i. induction H as [|a' b' l1 l2 Hab H IH];
    intros [|i] Hn Hr; simpl in Hn; try discriminate; simpl.
  - injection Hn as <-. constructor; auto.
  - constructor; eauto.
Qed.

Ltac wfe := match goal with H : wf_ty _ = true |- wf_ty _ = true =>
                eapply wf_elem; [exact H | reflexivity] end.

Lemma step_ok : forall sv t k t',
  sval_ok sv t -> step_ty t k = Some t' ->
  exists sv', step sv k = Some sv' /\ sval_ok sv' t'.
Proof.
  intros sv t k t' Hs Hk. destruct t, k; simpl in Hk; try discriminate;
    inversion Hs; subst;
    try (match goal with H : wf_vty _ = true |- _ => simpl in H; discriminate H end).
  - injection Hk as <-. eexists. split; [reflexivity|].
    apply get_or_zero_ok; auto. now apply wf_map_inv in H2 as (_ & _ & ?).
  - destruct (Forall2_nth _ _ _ _ _ H3 Hk) as [sv' [Hn Hok]]. simpl. eauto.
  - injection Hk as <-. eexists. split; [reflexivity|].
    apply get_or_zero_ok; first [wfe | auto].
  - injection Hk as <-. eexists. split; [reflexivity|].
    apply get_or_zero_ok; first [wfe | auto].
Qed.

Lemma elems_set : forall et m z x,
  (forall z sv, ZMap.get m z = Some sv -> sval_ok sv et) -> sval_ok x et ->
  forall z' sv, ZMap.get (ZMap.set m z x) z' = Some sv -> sval_ok sv et.
Proof.
  intros et m z x Hm Hx z' sv Hg. rewrite ZMap.get_set in Hg.
  destruct (Z.eqb z' z); [injection Hg as <-; exact Hx | eauto].
Qed.

Lemma put_ok : forall sv t k t' x,
  sval_ok sv t -> step_ty t k = Some t' -> sval_ok x t' ->
  exists sv', put sv k x = Some sv' /\ sval_ok sv' t.
Proof.
  intros sv t k t' x Hs Hk Hx. destruct t, k; simpl in Hk; try discriminate;
    inversion Hs; subst;
    try (match goal with H : wf_vty _ = true |- _ => simpl in H; discriminate H end);
    simpl; eexists; (split; [reflexivity|]).
  - injection Hk as <-. constructor; auto. eapply elems_set; eauto.
  - constructor; auto. eapply Forall2_replace; eauto.
  - injection Hk as <-. constructor; auto. eapply elems_set; eauto.
  - injection Hk as <-. constructor; auto. eapply elems_set; eauto.
Qed.

Lemma path_ty_from_wf : forall ks t t', wf_ty t = true ->
  path_ty_from t ks = Some t' -> wf_ty t' = true.
Proof.
  induction ks as [|k ks IH]; intros t t' Hw H; simpl in H.
  - injection H as <-. exact Hw.
  - destruct (step_ty t k) as [t1|] eqn:Hk; [|discriminate]. apply (IH t1); auto.
    destruct t, k; simpl in Hk; try discriminate.
    + injection Hk as <-. now apply wf_map_inv in Hw as (_ & _ & ?).
    + apply wf_struct_inv in Hw. rewrite Forall_forall in Hw. apply Hw.
      eapply nth_error_In; eauto.
    + injection Hk as <-. wfe.
    + injection Hk as <-. wfe.
Qed.

Lemma path_ty_from_app : forall ks t k,
  path_ty_from t (ks ++ [k]) =
  match path_ty_from t ks with Some t' => step_ty t' k | None => None end.
Proof.
  induction ks as [|k' ks IH]; intros t k; simpl.
  - now destruct (step_ty t k).
  - destruct (step_ty t k'); auto.
Qed.

Lemma read_sv_ok : forall ks sv t t',
  sval_ok sv t -> path_ty_from t ks = Some t' ->
  exists sv', read_sv sv ks = Some sv' /\ sval_ok sv' t'.
Proof.
  induction ks as [|k ks IH]; intros sv t t' Hs Hp; simpl in *.
  - injection Hp as <-. eauto.
  - destruct (step_ty t k) as [t1|] eqn:Hk; [|discriminate].
    destruct (step_ok sv t k t1 Hs Hk) as [sv1 [Hst Hs1]]. rewrite Hst. eauto.
Qed.

Lemma update_sv_ok : forall ks sv t t' f,
  sval_ok sv t -> path_ty_from t ks = Some t' ->
  (forall old, sval_ok old t' -> exists new, f old = Some new /\ sval_ok new t') ->
  exists sv', update_sv sv ks f = Some sv' /\ sval_ok sv' t.
Proof.
  induction ks as [|k ks IH]; intros sv t t' f Hs Hp Hf; simpl in *.
  - injection Hp as <-. auto.
  - destruct (step_ty t k) as [t1|] eqn:Hk; [|discriminate].
    destruct (step_ok sv t k t1 Hs Hk) as [sv1 [Hst Hs1]]. rewrite Hst.
    destruct (IH sv1 t1 t' f Hs1 Hp Hf) as [sv1' [Hu Hs1']]. rewrite Hu.
    eapply put_ok; eauto.
Qed.

Lemma write_sv_ok : forall ks sv t t' v,
  sval_ok sv t -> path_ty_from t ks = Some t' -> is_value_type t' = true ->
  vtype_ok t' v = true ->
  exists sv', write_sv sv ks v = Some sv' /\ sval_ok sv' t.
Proof.
  intros ks sv t t' v Hs Hp Hv Hok. unfold write_sv. eapply update_sv_ok; eauto.
  intros old Hold. destruct (sval_ok_value old t' Hold Hv) as [v0 [-> _]].
  eexists. split; [reflexivity|]. constructor; auto.
  unfold wf_vty. rewrite Hv. eapply sval_ok_wf; eauto.
Qed.

(** ** Operações sobre valores de storage *)

Lemma fits_zero : forall t z, fits t z = true -> fits t 0 = true.
Proof.
  intros [] z H; simpl in *; try discriminate; unfold fits_uint, fits_int in *;
    repeat rewrite andb_true_iff in *; repeat rewrite Z.leb_le in *;
    repeat rewrite Z.ltb_lt in *; lia.
Qed.

Lemma clear_value_ok : forall t v, vtype_ok t v = true -> vtype_ok t (clear_value v) = true.
Proof.
  intros t v Hv. destruct v; simpl.
  - destruct t; simpl in Hv; try discriminate. reflexivity.
  - destruct t; try discriminate; exact (fits_zero _ z Hv).
  - destruct t; discriminate.
Qed.

Lemma elems_mapi : forall et (P' : sval -> Prop) m g,
  (forall z sv, ZMap.get m z = Some sv -> P' sv) ->
  (forall z x y, P' x -> g z x = Some y -> sval_ok y et) ->
  forall z sv, ZMap.get (ZMap.mapi g m) z = Some sv -> sval_ok sv et.
Proof.
  intros et P' m g Hm Hg z sv H. rewrite ZMap.get_mapi in H.
  destruct (ZMap.get m z) eqn:E; [|discriminate]. eauto.
Qed.

Lemma clear_val_sv_ok : forall v t, sval_ok (SVal v) t -> sval_ok (clear_sv (SVal v)) t.
Proof.
  intros v t H. inversion H; subst.
  assert (Hc : sval_ok (SVal (clear_value v)) t) by (constructor; auto; apply clear_value_ok; auto).
  destruct v; exact Hc.
Qed.

Lemma Forall2_ind_map : forall (f : sval -> sval) fs svs,
  Forall (fun t => forall sv, sval_ok sv t -> sval_ok (f sv) t) fs ->
  Forall2 sval_ok svs fs -> Forall2 sval_ok (map f svs) fs.
Proof.
  intros f fs svs H. revert svs. induction H as [|t fs Ht Hfs IH]; intros svs Hf;
    inversion Hf; subst; constructor; auto.
Qed.

Lemma clear_sv_ok : forall t sv, sval_ok sv t -> sval_ok (clear_sv sv) t.
Proof.
  induction t using ty_ind'; intros sv Hs; inversion Hs; subst;
    try (apply clear_val_sv_ok; exact Hs); simpl.
  - exact Hs.
  - constructor; auto. apply Forall2_ind_map; auto.
  - constructor; auto. apply (elems_mapi t (fun sv => sval_ok sv t)); [assumption|].
    intros z x y Hx Hy. injection Hy as <-. auto.
  - constructor; auto; [lia|]. apply (elems_mapi t (fun sv => sval_ok sv t)); [assumption|].
    intros z x y Hx Hy. injection Hy as <-. destruct (z <? n); auto.
Qed.
Lemma elems_union : forall (P' : sval -> Prop) m1 m2,
  (forall z sv, ZMap.get m1 z = Some sv -> P' sv) ->
  (forall z sv, ZMap.get m2 z = Some sv -> P' sv) ->
  forall z sv, ZMap.get (ZMap.union m1 m2) z = Some sv -> P' sv.
Proof.
  intros P' m1 m2 H1 H2 z sv H. rewrite ZMap.get_union in H.
  destruct (ZMap.get m1 z) eqn:E; [injection H as <-|]; eauto.
Qed.

Lemma copy_sv_ok : forall t y, sval_ok y t -> sval_ok (copy_sv y) t.
Proof.
  induction t using ty_ind'; intros y Hs; inversion Hs; subst; simpl; try exact Hs.
  - constructor; auto. apply Forall2_ind_map; auto.
  - constructor; auto. apply (elems_mapi t (fun sv => sval_ok sv t)); [assumption|].
    intros z x y Hx Hy. destruct (z <? n); [injection Hy as <-; auto | discriminate].
  - constructor; auto. apply (elems_mapi t (fun sv => sval_ok sv t)); [assumption|].
    intros z x y Hx Hy. destruct (z <? n); [injection Hy as <-; auto | discriminate].
Qed.

Lemma assign_sv_ok : forall t old src,
  sval_ok old t -> sval_ok src t -> sval_ok (assign_sv old src) t.
Proof.
  induction t using ty_ind'; intros old src Ho Hr; inversion Ho; subst; simpl; try exact Hr.
  - inversion Hr; subst; [exact Hr|]. constructor; auto.
    match goal with Hf : Forall2 sval_ok svs fs |- _ => rename Hf into Hfo end.
    match goal with Hf : Forall2 sval_ok svs0 fs |- _ => rename Hf into Hfr end.
    clear Ho Hr. revert svs svs0 Hfo Hfr. clear - H.
    induction H as [|t fs Ht Hfs IH]; intros olds srcs Ho Hr; inversion Ho; inversion Hr;
      subst; simpl; constructor; auto.
  - inversion Hr; subst; [exact Hr|]. constructor; auto.
    apply elems_union.
    + apply (elems_mapi t (fun sv => sval_ok sv t)); [assumption|].
      intros z x y Hx Hy. injection Hy as <-. destruct (z <? n); auto.
      apply IHt; auto; apply get_or_zero_ok; first [wfe | auto].
    + apply (elems_mapi t (fun sv => sval_ok sv t)); [assumption|].
      intros z x y Hx Hy. destruct (_ && _); [injection Hy as <-; now apply copy_sv_ok
                                             | discriminate].
  - inversion Hr; subst; [exact Hr|]. constructor; auto.
    apply elems_union.
    + apply (elems_mapi t (fun sv => sval_ok sv t)); [assumption|].
      intros z x y Hx Hy. injection Hy as <-. destruct (z <? n0).
      * apply IHt; auto; apply get_or_zero_ok; first [wfe | auto].
      * destruct (z <? n); auto. now apply clear_sv_ok.
    + apply (elems_mapi t (fun sv => sval_ok sv t)); [assumption|].
      intros z x y Hx Hy. destruct (_ && _); [injection Hy as <-; now apply copy_sv_ok
                                             | discriminate].
Qed.

Lemma has_map_mapping : forall kt vt, copyable (TMapping kt vt) = false.
Proof. reflexivity. Qed.

Lemma store_into_ok : forall t old src,
  sval_ok old t -> sval_ok src t -> copyable t = true ->
  exists new, store_into src old = Some new /\ sval_ok new t.
Proof.
  intros t old src Ho Hr Hc. inversion Ho; subst.
  - destruct (sval_ok_value src t Hr (wf_vty_value t H)) as [v' [-> _]]. simpl. eauto.
  - discriminate.
  - inversion Hr; subst; [simpl in *; discriminate|].
    match goal with |- exists new, store_into ?y ?o = Some new /\ _ =>
      exists (assign_sv o y) end.
    split; [reflexivity|]. now apply assign_sv_ok.
  - inversion Hr; subst; [simpl in *; discriminate|].
    match goal with |- exists new, store_into ?y ?o = Some new /\ _ =>
      exists (assign_sv o y) end.
    split; [reflexivity|]. now apply assign_sv_ok.
  - inversion Hr; subst; [simpl in *; discriminate|].
    match goal with |- exists new, store_into ?y ?o = Some new /\ _ =>
      exists (assign_sv o y) end.
    split; [reflexivity|]. now apply assign_sv_ok.
Qed.

Lemma push_sv_ok : forall et sv src,
  sval_ok sv (TDArray et) ->
  match src with None => True | Some y => sval_ok y et end ->
  exists r, push_sv src sv = Some r /\
    match r with Some sv' => sval_ok sv' (TDArray et) | None => True end.
Proof.
  intros et sv src Hs Hy. inversion Hs; subst; [simpl in *; discriminate|]. simpl.
  change (Z.pow_pos 2 64) with (2 ^ 64).
  destruct (n <? 2 ^ 64) eqn:Hn; [|exists None; split; [reflexivity | exact I]].
  apply Z.ltb_lt in Hn.
  assert (Hwe : wf_ty et = true) by assumption.
  destruct src as [y|]; eexists; (split; [reflexivity|]); constructor; auto; try lia.
  eapply elems_set; eauto. apply assign_sv_ok; auto. now apply get_or_zero_ok.
Qed.

Lemma pop_sv_ok : forall et sv,
  sval_ok sv (TDArray et) ->
  exists r, pop_sv sv = Some r /\
    match r with Some sv' => sval_ok sv' (TDArray et) | None => True end.
Proof.
  intros et sv Hs. inversion Hs; subst; [simpl in *; discriminate|]. simpl.
  destruct (n <=? 0) eqn:Hn; [exists None; split; [reflexivity | exact I]|].
  apply Z.leb_gt in Hn.
  eexists. split; [reflexivity|]. constructor; auto; try lia.
  eapply elems_set; eauto. apply clear_sv_ok. now apply get_or_zero_ok.
Qed.

Lemma fits_u256 : forall n, 0 <= n < 2 ^ 256 -> vtype_ok (TUint 256) (VInt n) = true.
Proof.
  intros n H. cbn [vtype_ok fits bits]. unfold fits_uint.
  apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

Lemma sv_length_ok : forall sv t et, sval_ok sv t -> elem_ty t = Some et ->
  exists n, sv_length sv = Some n /\ vtype_ok (TUint 256) (VInt n) = true.
Proof.
  intros sv t et Hs He. destruct t; simpl in He; try discriminate;
    inversion Hs; subst; try (simpl in *; discriminate).
  - exists n. split; [reflexivity|]. apply fits_u256.
    match goal with H : wf_ty (TArray _ _) = true |- _ => cbn [wf_ty] in H end.
    repeat rewrite andb_true_iff in *. rewrite Z.leb_le, Z.ltb_lt in *. lia.
  - exists n. split; [reflexivity|]. apply fits_u256.
    assert (2 ^ 64 < 2 ^ 256) by (apply Z.pow_lt_mono_r; lia). lia.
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

  Lemma update_storage_ok : forall F sg s ks t f,
    inv F sg -> path_ty (fr_contract F) s ks = Some t ->
    (forall old, sval_ok old t -> exists new, f old = Some new /\ sval_ok new t) ->
    exists sg', update_storage sg (fr_this F) s ks f = Some sg' /\ inv F sg'.
  Proof.
    intros F sg s ks t f [[acc [Ha [Hst Hc]]] Hso] Hp Hf. unfold path_ty in Hp.
    destruct (find_var (c_vars (fr_contract F)) s) as [vd|] eqn:Ev; [|discriminate].
    destruct (Hst s vd Ev) as [sv [Hg Hs]].
    destruct (update_sv_ok ks sv (vd_type vd) t f Hs Hp Hf) as [sv' [Hw Hs']].
    unfold update_storage. rewrite Ha, Hg, Hw. eexists. split; [reflexivity|].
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

  Lemma write_storage_ok : forall F sg s ks t v,
    inv F sg -> path_ty (fr_contract F) s ks = Some t -> is_value_type t = true ->
    vtype_ok t v = true ->
    exists sg', write_storage sg (fr_this F) s ks v = Some sg' /\ inv F sg'.
  Proof.
    intros F sg s ks t v Hi Hp Hv Hok. unfold write_storage.
    eapply update_storage_ok; eauto.
    intros old Hold. destruct (sval_ok_value old t Hold Hv) as [v0 [-> _]].
    eexists. split; [reflexivity|]. constructor; auto.
    unfold wf_vty. rewrite Hv. eapply sval_ok_wf; eauto.
  Qed.

  Lemma load_ok : forall F rho sg G l t,
    frame_ok F sg -> env_ok (fr_contract F) G rho -> place_ok (fr_contract F) G l t ->
    exists v, load F rho sg l = Some v /\ val_ok (fr_contract F) v t.
  Proof.
    intros F rho sg G l t Hf He Hp. destruct l as [x|s ks]; simpl in *.
    - destruct (He x t Hp) as [v [Hg Hv]]. eauto.
    - destruct (read_storage_ok F sg s ks t Hf Hp) as [sv [Hr Hs]]. rewrite Hr.
      inversion Hs; subst;
        try (exists (VPtr s ks); split; [reflexivity|]; unfold val_ok; simpl; eauto; fail).
      exists v. split; auto. now apply val_ok_vtype.
  Qed.

  Lemma src_sval_ok : forall F sg v t,
    frame_ok F sg -> wf_ty t = true -> val_ok (fr_contract F) v t ->
    exists y, src_sval F sg v = Some y /\ sval_ok y t.
  Proof.
    intros F sg v t Hf Hw Hv. destruct (is_value_type t) eqn:Ht.
    - apply val_ok_value_type in Hv; auto. destruct v; try (destruct t; discriminate);
        simpl; eexists; (split; [reflexivity|]); constructor; auto;
        unfold wf_vty; now rewrite Ht, Hw.
    - apply val_ok_ref in Hv as [s [ks [-> Hp]]]; auto. simpl.
      eapply read_storage_ok; eauto.
  Qed.

  Lemma store_place_ok : forall F rho sg G l t v,
    frame_wf F -> inv F sg -> env_ok (fr_contract F) G rho ->
    place_ok (fr_contract F) G l t -> val_ok (fr_contract F) v t ->
    match l with PSt _ _ => copyable t = true | PVar _ => True end ->
    exists rho' sg', store F rho sg l v = Some (rho', sg') /\
      env_ok (fr_contract F) G rho' /\ inv F sg'.
  Proof.
    intros F rho sg G l t v Hwf Hi He Hp Hv Hc. destruct l as [x|s ks]; simpl in *.
    - exists (SMap.set rho x v), sg. split; [reflexivity|]. split; auto.
      intros y ty Hy. rewrite SMap.get_set. destruct (String.eqb_spec y x).
      + subst. rewrite Hp in Hy. injection Hy as <-. eauto.
      + eauto.
    - assert (Hw : wf_ty t = true) by (eapply path_ty_wf; eauto).
      destruct (src_sval_ok F sg v t (proj1 Hi) Hw Hv) as [y [Hsrc Hy]]. rewrite Hsrc.
      destruct (update_storage_ok F sg s ks t (store_into y) Hi Hp) as [sg' [Hu Hi']].
      + intros old Hold. now apply store_into_ok.
      + rewrite Hu. eauto.
  Qed.

  Lemma delete_ok : forall F rho sg G l t,
    inv F sg -> env_ok (fr_contract F) G rho -> place_ok (fr_contract F) G l t ->
    match l with PVar _ => is_value_type t = true | PSt _ _ => True end ->
    exists rho' sg', delete F rho sg l = Some (rho', sg') /\
      env_ok (fr_contract F) G rho' /\ inv F sg'.
  Proof.
    intros F rho sg G l t Hi He Hp Hvt. destruct l as [x|s ks]; simpl in *.
    - destruct (He x t Hp) as [v [Hg Hv]]. rewrite Hg.
      apply val_ok_value_type in Hv; auto.
      exists (SMap.set rho x (clear_value v)), sg. split; [reflexivity|]. split; auto.
      intros y ty Hy. rewrite SMap.get_set. destruct (String.eqb_spec y x).
      + subst. rewrite Hp in Hy. injection Hy as <-. eexists. split; [reflexivity|].
        apply val_ok_vtype. now apply clear_value_ok.
      + eauto.
    - destruct (update_storage_ok F sg s ks t (fun old => Some (clear_sv old)) Hi Hp)
        as [sg' [Hu Hi']].
      + intros old Hold. eexists. split; [reflexivity|]. now apply clear_sv_ok.
      + rewrite Hu. eauto.
  Qed.
End Invariants.

(** ** Ambientes locais *)

Lemma env_ok_mono : forall C G G' rho,
  (forall x t, SMap.get G x = Some t -> SMap.get G' x = Some t) ->
  env_ok C G' rho -> env_ok C G rho.
Proof. intros C G G' rho Hext H x t Hx. eauto. Qed.

Lemma env_ok_set_fresh : forall C G rho x t v,
  SMap.get G x = None -> val_ok C v t -> env_ok C G rho ->
  env_ok C (SMap.set G x t) (SMap.set rho x v) /\ env_ok C G (SMap.set rho x v).
Proof.
  intros C G rho x t v Hx Hv He. split; intros y ty Hy.
  - rewrite SMap.get_set in Hy |- *. destruct (String.eqb_spec y x).
    + injection Hy as <-. eauto.
    + eauto.
  - rewrite SMap.get_set. destruct (String.eqb_spec y x).
    + subst. congruence.
    + eauto.
Qed.

Lemma env_ok_set_typed : forall C G rho x t v,
  SMap.get G x = Some t -> val_ok C v t -> env_ok C G rho ->
  env_ok C G (SMap.set rho x v).
Proof.
  intros C G rho x t v Hx Hv He y ty Hy. rewrite SMap.get_set.
  destruct (String.eqb_spec y x).
  - subst. rewrite Hx in Hy. injection Hy as <-. eauto.
  - eauto.
Qed.

Lemma env_ok_restrict : forall C G rho rho',
  env_ok C G rho -> env_ok C G rho' -> env_ok C G (SMap.restrict rho' rho).
Proof.
  intros C G rho rho' H H' x t Hx. rewrite SMap.get_restrict.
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

Lemma bind_params_spec : forall C ps vs rho,
  Forall2 (fun v t => val_ok C v t) vs (map snd ps) -> NoDup (map fst ps) ->
  exists rho', bind_params rho ps vs = Some rho' /\
    (forall x, ~ In x (map fst ps) -> SMap.get rho' x = SMap.get rho x) /\
    (forall x t, In (x, t) ps -> exists v, SMap.get rho' x = Some v /\ val_ok C v t).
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

Lemma bind_zero_spec : forall C rs rho,
  NoDup (map fst rs) -> Forall (fun p => wf_vty (snd p) = true) rs ->
  (forall x, ~ In x (map fst rs) -> SMap.get (bind_zero rho rs) x = SMap.get rho x) /\
  (forall x t, In (x, t) rs ->
     exists v, SMap.get (bind_zero rho rs) x = Some v /\ val_ok C v t).
Proof.
  induction rs as [|[y ty] rs IH]; intros rho Hn Hw; simpl in *.
  - split; auto. intros x t [].
  - inversion Hn; subst. inversion Hw; subst.
    destruct (IH (SMap.set rho y (zero_value ty)) H2 H4) as [Hout Hin]. split.
    + intros x Hx. rewrite Hout by tauto. apply SMap.get_set_neq. intro; subst; tauto.
    + intros x t [Heq|Hx].
      * injection Heq as <- <-. rewrite Hout by auto. rewrite SMap.get_set_eq.
        eexists; split; [reflexivity|]. apply val_ok_vtype. now apply zero_value_ok.
      * eauto.
Qed.

Lemma init_locals_ok : forall P C ps rs vs,
  names_ok P C (ps ++ rs) -> Forall (fun p => wf_vty (snd p) = true) rs ->
  Forall2 (fun v t => val_ok C v t) vs (map snd ps) ->
  exists rho0, init_locals ps rs vs = Some rho0 /\
    env_ok C (tenv_of SMap.empty (ps ++ rs)) rho0.
Proof.
  intros P C ps rs vs [Hn _] Hwr Hf. rewrite map_app in Hn.
  assert (Hnp : NoDup (map fst ps)) by (eapply NoDup_app_remove_r; eauto).
  assert (Hnr : NoDup (map fst rs)) by (eapply NoDup_app_remove_l; eauto).
  destruct (bind_params_spec C ps vs SMap.empty Hf Hnp) as [rho1 [Hb [_ Hin1]]].
  destruct (bind_zero_spec C rs rho1 Hnr Hwr) as [Hout Hin2].
  exists (bind_zero rho1 rs). unfold init_locals. rewrite Hb. split; [reflexivity|].
  intros x t Hx. apply tenv_of_inv in Hx as [Hx|Hx];
    [|rewrite SMap.get_empty in Hx; discriminate].
  apply in_app_or in Hx as [Hx|Hx].
  - rewrite Hout.
    + eauto.
    + eapply NoDup_app_disj; eauto. change x with (fst (x, t)). now apply in_map.
  - eauto.
Qed.

Lemma get_rets_ok : forall C rs G rho,
  env_ok C G rho -> (forall y t, In (y, t) rs -> SMap.get G y = Some t) ->
  exists vals, get_rets rho rs = Some vals /\
    Forall2 (fun v t => val_ok C v t) vals (map snd rs).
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
  - split; [reflexivity|]. destruct IHlv_type as [_ [mu' Ht]]. eexists.
    eapply T_ArrIdx; eauto.
  - split; [reflexivity|]. destruct IHlv_type as [_ [mu' Ht]]. eexists.
    eapply T_Field; eauto.
Qed.

(** Só uma variável local avalia para o lugar [PVar]. *)
Lemma eval_p_pvar : forall n F rho sg e x sg',
  eval_p n F rho sg e = Ok (XOk (PVar x), sg') -> e = EVar x.
Proof.
  intros [|n] F rho sg e x sg' H; [discriminate|].
  destruct e; simpl in H; try discriminate;
    try (injection H as -> _; reflexivity);
    repeat (match type of H with
            | context [match ?m with _ => _ end] => destruct m; try discriminate H
            end).
Qed.

(** Uma local é alvo [KLocal]; todo outro alvo é [KStore]. *)
Lemma lv_local : forall C u G lv t k mu,
  lv_type C u G lv t k mu -> k = KLocal -> exists x, lv = EVar x.
Proof. intros C u G lv t k mu H Hk. inversion H; subst; try discriminate; eauto. Qed.

(** ** Operadores *)

Lemma res_vt_ok : forall C t r, res_vt t r ->
  match r with XOk v => val_ok C v t | XRev _ => True end.
Proof.
  intros C t [v|e] H; [|exact I]. apply val_ok_vtype. now apply H.
Qed.

(** ** O lema principal *)

Section Safety.
  Variable P : program.

  Definition res_ok (C : contract) (r : xres value) (t : ty) : Prop :=
    match r with XOk v => val_ok C v t | XRev _ => True end.

  Definition out_ok (k : kctx) (o : outcome) : Prop :=
    k_loop k = false -> o <> OBrk /\ o <> OCont.

  Definition rets_ok (k : kctx) (ys : list ident) (G : tenv) : Prop :=
    ys = map fst (k_rets k) /\ (forall y t, In (y, t) (k_rets k) -> SMap.get G y = Some t) /\
    Forall (fun p => is_value_type (snd p) = true) (k_rets k).

  Definition safe_e (n : nat) : Prop :=
    forall F rho sg u G e t mu,
    frame_wf P F -> has_type (fr_contract F) u G e t mu -> env_ok (fr_contract F) G rho -> inv P F sg ->
    match eval_e n F rho sg e with
    | Ok (r, sg') => res_ok (fr_contract F) r t /\ inv P F sg'
    | OutOfFuel => True
    | Stuck => False
    end.

  Definition safe_p (n : nat) : Prop :=
    forall F rho sg u G e t mu,
    frame_wf P F -> has_type (fr_contract F) u G e t mu -> is_place e = true ->
    env_ok (fr_contract F) G rho -> inv P F sg ->
    match eval_p n F rho sg e with
    | Ok (XOk l, sg') => place_ok (fr_contract F) G l t /\ inv P F sg'
    | Ok (XRev _, sg') => inv P F sg'
    | OutOfFuel => True
    | Stuck => False
    end.

  Definition safe_l (n : nat) : Prop :=
    forall F rho sg u G es ts mu,
    frame_wf P F -> args_typed (fr_contract F) u G es ts mu -> env_ok (fr_contract F) G rho -> inv P F sg ->
    match eval_l n F rho sg es with
    | Ok (XOk vs, sg') => Forall2 (fun v t => val_ok (fr_contract F) v t) vs ts /\ inv P F sg'
    | Ok (XRev _, sg') => inv P F sg'
    | OutOfFuel => True
    | Stuck => False
    end.

  Definition safe_c (n : nat) : Prop :=
    forall F sg f vs fd,
    frame_wf P F -> find_fun (c_funs (fr_contract F)) f = Some fd ->
    Forall2 (fun v t => val_ok (fr_contract F) v t) vs (map snd (fd_params fd)) -> inv P F sg ->
    match call n F sg f vs with
    | Ok (XOk rets, sg') =>
        Forall2 (fun v t => vtype_ok t v = true) rets (map snd (fd_rets fd)) /\ inv P F sg'
    | Ok (XRev _, sg') => inv P F sg'
    | OutOfFuel => True
    | Stuck => False
    end.

  Definition safe_s (n : nat) : Prop :=
    forall F ys rho sg k G s G' mu,
    frame_wf P F -> wt_stmt P (fr_contract F) k G s G' mu -> env_ok (fr_contract F) G rho ->
    rets_ok k ys G -> inv P F sg ->
    match exec_s n F ys rho sg s with
    | Ok (o, rho', sg') =>
        env_ok (fr_contract F) G rho' /\ (o = ONorm -> env_ok (fr_contract F) G' rho') /\ out_ok k o /\ inv P F sg'
    | OutOfFuel => True
    | Stuck => False
    end.

  Definition safe_ss (n : nat) : Prop :=
    forall F ys rho sg k G ss G' mu,
    frame_wf P F -> wt_stmts P (fr_contract F) k G ss G' mu -> env_ok (fr_contract F) G rho ->
    rets_ok k ys G -> inv P F sg ->
    match exec_ss n F ys rho sg ss with
    | Ok (o, rho', sg') =>
        env_ok (fr_contract F) G rho' /\ (o = ONorm -> env_ok (fr_contract F) G' rho') /\ out_ok k o /\ inv P F sg'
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
  Proof. intros k ys G G' Hext [Hys [Hr Hv]]. split; auto. Qed.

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
      env_ok (fr_contract F) G rho -> inv P F sg ->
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
      destruct Ht as [t0 v Hw Hv|x t0 Hx|s vd Hs|a
                     |op t0 tr e1 mu1 Hu Hw H1
                     |op t0 t2 tr e1 e2 mu1 mu2 Hb Hw Hw2 H1 H2
                     |t1 t2 e1 mu1 Hc Hw1 Hw2 H1
                     |m e1 e2 mu1 mu2 Hw Hl H1 H2
                     |e0 e1 e2 t0 mu0 mu1 mu2 Hw H0 H1 H2
                     |e1 e2 mu1 mu2 H1 H2|e1 e2 mu1 mu2 H1 H2|e1 e2 kt vt mu1 mu2 H1 H2
                     |e1 e2 t0 et mu1 mu2 Hel H1 H2|e1 i s0 fs t0 mu1 Hn H1
                     |e1 t0 et mu1 Hel H1
                     |f args fd y t0 mu0 Hf Hx Hr Ha]; simpl.
      + split; auto. now apply val_ok_vtype.
      + apply (Hplace F rho sg u G (EVar x) t0 MPure); auto. now constructor.
      + apply (Hplace F rho sg u G (EState s) (vd_type vd) MView); auto. now constructor.
      + split; auto. apply val_ok_vtype. apply Hwf.
      + (* T-Un *)
        specialize (IHe F rho sg u G e1 t0 mu1 Hwf H1 He Hi) as IH1.
        destruct (eval_e n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto.
        destruct IH1 as [Hv1 Hi1].
        apply val_ok_value_type in Hv1; [|now apply wf_vty_value].
        destruct (unop_safe op t0 tr (mode_of u) v1 Hu Hw Hv1) as [r [Hr Hrok]].
        rewrite Hr. simpl. split; auto. now apply res_vt_ok.
      + (* T-Bin *)
        specialize (IHe F rho sg u G e1 t0 mu1 Hwf H1 He Hi) as IH1.
        destruct (eval_e n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto.
        destruct IH1 as [Hv1 Hi1].
        specialize (IHe F rho sg1 u G e2 t2 mu2 Hwf H2 He Hi1) as IH2.
        destruct (eval_e n F rho sg1 e2) as [[[v2|err] sg2]| |]; simpl in *; try tauto.
        destruct IH2 as [Hv2 Hi2].
        apply val_ok_value_type in Hv1; [|now apply wf_vty_value].
        apply val_ok_value_type in Hv2; [|now apply wf_vty_value].
        destruct (binop_safe op t0 t2 tr (mode_of u) v1 v2 Hb Hw Hw2 Hv1 Hv2)
          as [r [Hr Hrok]].
        rewrite Hr. simpl. split; auto. now apply res_vt_ok.
      + (* T-Conv *)
        specialize (IHe F rho sg u G e1 t1 mu1 Hwf H1 He Hi) as IH1.
        destruct (eval_e n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto.
        destruct IH1 as [Hv1 Hi1].
        apply val_ok_value_type in Hv1; [|now apply wf_vty_value].
        destruct (conv_safe t1 t2 v1 Hc Hw1 Hw2 Hv1) as [r [Hr Hrok]].
        rewrite Hr. simpl. split; auto. now apply res_vt_ok.
      + (* T-IdxB *)
        specialize (IHe F rho sg u G e1 (TBytes m) mu1 Hwf H1 He Hi) as IH1.
        destruct (eval_e n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto.
        destruct IH1 as [Hv1 Hi1]. simpl in Hv1.
        destruct v1 as [|z|]; try discriminate. simpl.
        specialize (IHe F rho sg1 u G e2 (TUint 256) mu2 Hwf H2 He Hi1) as IH2.
        destruct (eval_e n F rho sg1 e2) as [[[v2|err] sg2]| |]; simpl in *; try tauto.
        destruct IH2 as [Hv2 Hi2]. simpl in Hv2.
        destruct v2 as [|i|]; try discriminate. simpl.
        split; auto. apply res_vt_ok, byte_at_vt.
      + (* T-Cond *)
        specialize (IHe F rho sg u G e0 TBool mu0 Hwf H0 He Hi) as IH0.
        destruct (eval_e n F rho sg e0) as [[[v0|err] sg1]| |]; simpl in *; try tauto.
        destruct IH0 as [Hv0 Hi1]. simpl in Hv0. apply vtype_bool in Hv0 as [[|] ->].
        * exact (IHe F rho sg1 u G e1 t0 mu1 Hwf H1 He Hi1).
        * exact (IHe F rho sg1 u G e2 t0 mu2 Hwf H2 He Hi1).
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
      + apply (Hplace F rho sg u G (EArrIdx e1 e2) et (mut_join (mut_join mu1 mu2) MView));
          auto. eapply T_ArrIdx; eauto.
      + apply (Hplace F rho sg u G (EField e1 i) t0 (mut_join mu1 MView)); auto.
        eapply T_Field; eauto.
      + (* T-Length *)
        specialize (IHe F rho sg u G e1 t0 mu1 Hwf H1 He Hi) as IH1.
        destruct (eval_e n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto.
        destruct IH1 as [Hv1 Hi1].
        assert (Hnv : is_value_type t0 = false) by (destruct t0; simpl in Hel; try discriminate;
                                                    reflexivity).
        apply val_ok_ref in Hv1 as [s [ks [-> Hp]]]; auto. simpl.
        destruct (read_storage_ok P F sg1 s ks t0 (proj1 Hi1) Hp) as [sv [Hr Hsv]].
        rewrite Hr. simpl.
        destruct (sv_length_ok sv t0 et Hsv Hel) as [len [Hl Hlen]]. rewrite Hl. simpl.
        split; [exact Hlen | exact Hi1].
      + specialize (IHl F rho sg u G args _ mu0 Hwf Ha He Hi) as IHa.
        destruct (eval_l n F rho sg args) as [[[vs|err] sg1]| |]; simpl in *; try tauto.
        destruct IHa as [Hvs Hi1].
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
      + (* L-IdxS *)
        inversion Ht; subst.
        match goal with
        | Hel : elem_ty ?t1 = Some t, H3 : has_type _ _ _ e1 ?t1 ?m1,
          H4 : has_type _ _ _ e2 (TUint 256) ?m2 |- _ =>
            rename Hel into Hel'; rename H3 into Hty1; rename H4 into Hty2;
            rename m1 into mu1; rename m2 into mu2; rename t1 into ta
        end.
        specialize (IHe F rho sg u G e1 _ mu1 Hwf Hty1 He Hi) as IH1.
        destruct (eval_e n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto.
        destruct IH1 as [Hv1 Hi1].
        assert (Hnv : is_value_type ta = false)
          by (destruct ta; simpl in Hel'; try discriminate; reflexivity).
        apply val_ok_ref in Hv1 as [s [ks [-> Hpt]]]; auto. simpl.
        specialize (IHe F rho sg1 u G e2 (TUint 256) mu2 Hwf Hty2 He Hi1) as IH2.
        destruct (eval_e n F rho sg1 e2) as [[[v2|err] sg2]| |]; simpl in *; try tauto.
        destruct IH2 as [Hv2 Hi2]. simpl in Hv2. destruct v2 as [|i|]; try discriminate.
        simpl.
        destruct (read_storage_ok P F sg2 s ks ta (proj1 Hi2) Hpt) as [sv [Hr Hsv]].
        rewrite Hr. simpl.
        destruct (sv_length_ok sv ta t Hsv Hel') as [len [Hl _]]. rewrite Hl. simpl.
        destruct ((0 <=? i) && (i <? len)); [|exact Hi2].
        split; auto. unfold place_ok, path_ty in Hpt |- *.
        destruct (find_var (c_vars (fr_contract F)) s); [|discriminate].
        rewrite path_ty_from_app, Hpt. destruct ta; simpl in Hel'; try discriminate;
          injection Hel' as <-; reflexivity.
      + (* L-CampoS *)
        inversion Ht; subst.
        match goal with
        | Hn : nth_error ?fs0 _ = Some t, H3 : has_type _ _ _ e (TStruct ?s0 ?fs0) ?m1 |- _ =>
            rename Hn into Hn'; rename H3 into Hty1; rename m1 into mu1
        end.
        specialize (IHe F rho sg u G e _ mu1 Hwf Hty1 He Hi) as IH1.
        destruct (eval_e n F rho sg e) as [[[v1|err] sg1]| |]; simpl in *; try tauto.
        destruct IH1 as [Hv1 Hi1]. simpl in Hv1. destruct Hv1 as [sv0 [ks [-> Hpt]]]. simpl.
        split; auto. unfold place_ok, path_ty in Hpt |- *.
        destruct (find_var (c_vars (fr_contract F)) sv0); [|discriminate].
        rewrite path_ty_from_app, Hpt. exact Hn'.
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
      destruct (frame_fun_wt F f fd Hwf Hf) as [Hn [Hpt [Hrt [Hlen [G' [mu [Hb Hm]]]]]]].
      destruct (init_locals_ok P (fr_contract F) (fd_params fd) (fd_rets fd) vs Hn Hrt Hvs)
        as [rho0 [Hinit He0]].
      rewrite Hinit.
      assert (Hrv : Forall (fun p => is_value_type (snd p) = true) (fd_rets fd)).
      { rewrite Forall_forall in Hrt |- *. intros p Hp. apply wf_vty_value. auto. }
      assert (Hrets : rets_ok (mkK (fd_rets fd) false false) (map fst (fd_rets fd))
                        (tenv_of SMap.empty (fd_params fd ++ fd_rets fd))).
      { split; [reflexivity|]. split; [|exact Hrv]. intros y t Hin. simpl in Hin.
        apply tenv_of_in.
        - destruct Hn as [Hn _]. exact Hn.
        - apply in_or_app. auto. }
      specialize (IHs F (map fst (fd_rets fd)) rho0 sg (mkK (fd_rets fd) false false) _
                    (SBlock (fd_body fd)) _ mu Hwf (W_Block _ _ _ _ _ _ _ Hb) He0 Hrets Hi)
        as IHb.
      destruct (exec_s n F (map fst (fd_rets fd)) rho0 sg (SBlock (fd_body fd)))
        as [[[o rhof] sg']| |]; auto.
      destruct IHb as [Hef [_ [Hout Hi']]].
      assert (Hmv : Forall (fun t => is_value_type t = true) (map snd (fd_rets fd))).
      { rewrite Forall_forall in Hrv |- *. intros t Ht.
        apply in_map_iff in Ht as [p [<- Hp]]. auto. }
      destruct o; simpl; auto.
      + destruct (get_rets_ok _ (fd_rets fd) _ rhof Hef (proj1 (proj2 Hrets))) as [vals [Hg Hv]].
        rewrite Hg. simpl. split; auto. eapply forall2_val_vtype; eauto.
      + destruct (Hout eq_refl); congruence.
      + destruct (Hout eq_refl); congruence.
      + destruct (get_rets_ok _ (fd_rets fd) _ rhof Hef (proj1 (proj2 Hrets))) as [vals [Hg Hv]].
        rewrite Hg. simpl. split; auto. eapply forall2_val_vtype; eauto.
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
                     |k G e m mu0 Ht Heff|k G m|k G e mu0 Ht Heff
                     |k G lv t kd mu0 Hlv Hdk Hnm|k G lv et kd mu0 Hlv
                     |k G lv et kd mu0 e mu' Hlv Hcp Ht Heff Hsim|k G lv et kd mu0 Hlv]; simpl.
      + destruct Hfr as [Hx _].
        destruct (env_ok_set_fresh _ G rho x t (zero_value t) Hx
                    (val_ok_vtype _ _ _ (zero_value_ok t Hw)) He) as [He1 He2].
        fin.
      + destruct Hfr as [Hx _].
        specialize (IHe F rho sg _ G e t mu0 Hwf Ht He Hi) as IH1.
        destruct (eval_e n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto.
        * destruct IH1 as [Hv Hi1].
          destruct (env_ok_set_fresh _ G rho x t v Hx Hv He) as [He1 He2].
          fin.
        * fin.
      + specialize (IHe F rho sg _ G e t mu2 Hwf Ht He Hi) as IH1.
        destruct (eval_e n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto.
        * destruct IH1 as [Hv Hi1].
          destruct (lv_has_type _ _ _ _ _ _ _ Hlv) as [Hpl [mu' Hlt]].
          specialize (IHp F rho sg1 _ G lv t mu' Hwf Hlt Hpl He Hi1) as IH2.
          destruct (eval_p n F rho sg1 lv) as [[[l|err] sg2]| |] eqn:Ep; simpl in *; try tauto.
          -- destruct IH2 as [Hpo Hi2].
             assert (Hcp : match l with PSt _ _ => copyable t = true | PVar _ => True end).
             { destruct l as [x0|s0 ks0]; [exact I|]. destruct Hvt as [Hk|Hc]; [|exact Hc].
               destruct (lv_local _ _ _ _ _ _ _ Hlv Hk) as [x ->].
               destruct n; simpl in Ep; congruence. }
             destruct (store_place_ok P F rho sg2 G l t v Hwf Hi2 He Hpo Hv Hcp)
               as [rho' [sg3 [Hst [He' Hi3]]]].
             rewrite Hst. fin.
          -- fin.
        * fin.
      + specialize (IHl F rho sg _ G args _ mu0 Hwf Ha He Hi) as IHa.
        destruct (eval_l n F rho sg args) as [[[vs|err] sg1]| |]; simpl in *; try tauto.
        * destruct IHa as [Hvs Hi1].
          specialize (IHc F sg1 f vs fd Hwf Hf Hvs Hi1) as IHf.
          destruct (call n F sg1 f vs) as [[[rets|err] sg2]| |]; simpl in *; try tauto.
          -- destruct IHf as [_ Hi2]. fin.
          -- fin.
        * fin.
      + specialize (IHss F ys rho sg k G ss G1 mu0 Hwf Hss He Hr Hi) as IHb.
        destruct (exec_ss n F ys rho sg ss) as [[[o rho'] sg']| |]; simpl in *; try tauto.
        destruct IHb as [He' [_ [Ho Hi']]].
        pose proof (env_ok_restrict _ G rho rho' He He').
        refine (conj _ (conj _ (conj Ho Hi'))); auto.
      + assert (Hr' : rets_ok (set_unck k) ys G) by exact Hr.
        specialize (IHss F ys rho sg (set_unck k) G ss G1 mu0 Hwf Hss He Hr' Hi) as IHb.
        destruct (exec_ss n F ys rho sg ss) as [[[o rho'] sg']| |]; simpl in *; try tauto.
        destruct IHb as [He' [_ [Ho Hi']]].
        pose proof (env_ok_restrict _ G rho rho' He He').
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
        * destruct IH1 as [Hv Hi1]. destruct Hr as [Hys [Hrin _]].
          rewrite Hk in Hys. simpl in Hys. subst ys.
          assert (Hy : SMap.get G y = Some t) by (apply Hrin; rewrite Hk; simpl; auto).
          pose proof (env_ok_set_typed _ G rho y t v Hy Hv He).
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
      + (* S-Del *)
        destruct (lv_has_type _ _ _ _ _ _ _ Hlv) as [Hpl [mu' Hlt]].
        specialize (IHp F rho sg _ G lv t mu' Hwf Hlt Hpl He Hi) as IH1.
        destruct (eval_p n F rho sg lv) as [[[l|err] sg1]| |] eqn:Ep; simpl in *; try tauto.
        * destruct IH1 as [Hpo Hi1].
          assert (Hvt : match l with PVar _ => is_value_type t = true | PSt _ _ => True end).
          { destruct l as [x0|s0 ks0]; [|exact I].
            apply eval_p_pvar in Ep. subst lv. inversion Hlv; subst.
            destruct Hdk as [Hk|Hv]; [discriminate | exact Hv]. }
          destruct (delete_ok P F rho sg1 G l t Hi1 He Hpo Hvt) as [rho' [sg2 [Hd [He' Hi2]]]].
          rewrite Hd. fin.
        * fin.
      + (* S-Push sem valor *)
        destruct (lv_has_type _ _ _ _ _ _ _ Hlv) as [Hpl [mu' Hlt]].
        specialize (IHe F rho sg _ G lv _ mu' Hwf Hlt He Hi) as IH1.
        destruct (eval_e n F rho sg lv) as [[[v|err] sg1]| |]; simpl in *; try tauto.
        * destruct IH1 as [Hv Hi1]. simpl in Hv. destruct Hv as [s0 [ks [-> Hpt]]]. simpl.
          destruct (read_storage_ok P F sg1 s0 ks _ (proj1 Hi1) Hpt) as [sv [Hrd Hsv]].
          rewrite Hrd. simpl.
          destruct (push_sv_ok et sv None Hsv I) as [r [Hpu Hr2]]. rewrite Hpu.
          destruct r as [sv'|]; [|fin].
          destruct (update_storage_ok P F sg1 s0 ks _ (fun _ => Some sv') Hi1 Hpt)
            as [sg2 [Hu Hi2]]; [intros; eauto|].
          rewrite Hu. simpl. fin.
        * fin.
      + (* S-Push *)
        destruct (lv_has_type _ _ _ _ _ _ _ Hlv) as [Hpl [mu1 Hlt]].
        specialize (IHe F rho sg _ G lv _ mu1 Hwf Hlt He Hi) as IH1.
        destruct (eval_e n F rho sg lv) as [[[v|err] sg1]| |]; simpl in *; try tauto.
        * destruct IH1 as [Hv Hi1]. simpl in Hv. destruct Hv as [s0 [ks [-> Hpt]]]. simpl.
          specialize (IHe F rho sg1 _ G e et mu' Hwf Ht He Hi1) as IH2.
          destruct (eval_e n F rho sg1 e) as [[[v2|err] sg2]| |]; simpl in *; try tauto.
          -- destruct IH2 as [Hv2 Hi2].
             assert (Hwe : wf_ty et = true).
             { pose proof (path_ty_wf P F s0 ks _ Hwf Hpt) as Hw. exact Hw. }
             destruct (src_sval_ok P F sg2 v2 et (proj1 Hi2) Hwe Hv2) as [y [Hsrc Hy]].
             rewrite Hsrc. simpl.
             destruct (read_storage_ok P F sg2 s0 ks _ (proj1 Hi2) Hpt) as [sv [Hrd Hsv]].
             rewrite Hrd. simpl.
             destruct (push_sv_ok et sv (Some y) Hsv Hy) as [r [Hpu Hr2]]. rewrite Hpu.
             destruct r as [sv'|]; [|fin].
             destruct (update_storage_ok P F sg2 s0 ks _ (fun _ => Some sv') Hi2 Hpt)
               as [sg3 [Hu Hi3]]; [intros; eauto|].
             rewrite Hu. simpl. fin.
          -- fin.
        * fin.
      + (* S-Pop *)
        destruct (lv_has_type _ _ _ _ _ _ _ Hlv) as [Hpl [mu' Hlt]].
        specialize (IHe F rho sg _ G lv _ mu' Hwf Hlt He Hi) as IH1.
        destruct (eval_e n F rho sg lv) as [[[v|err] sg1]| |]; simpl in *; try tauto.
        * destruct IH1 as [Hv Hi1]. simpl in Hv. destruct Hv as [s0 [ks [-> Hpt]]]. simpl.
          destruct (read_storage_ok P F sg1 s0 ks _ (proj1 Hi1) Hpt) as [sv [Hrd Hsv]].
          rewrite Hrd. simpl.
          destruct (pop_sv_ok et sv Hsv) as [r [Hpo Hr2]]. rewrite Hpo.
          destruct r as [sv'|]; [|fin].
          destruct (update_storage_ok P F sg1 s0 ks _ (fun _ => Some sv') Hi1 Hpt)
            as [sg2 [Hu Hi2]]; [intros; eauto|].
          rewrite Hu. simpl. fin.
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

Lemma struct_getter_ok : forall fs svs,
  Forall2 sval_ok svs fs ->
  forallb is_value_type (filter (fun t1 => negb (getter_skips t1)) fs) = true ->
  exists vs, struct_getter_vals fs svs = Some vs.
Proof.
  intros fs svs H. induction H as [|sv t svs fs Hs Hf IH]; intros Hv; simpl in *; eauto.
  destruct (getter_skips t) eqn:Hsk; simpl in Hv.
  - destruct (IH Hv) as [vs Hvs]. rewrite Hvs. eauto.
  - apply andb_true_iff in Hv as [Ht Hv]. destruct (IH Hv) as [vs Hvs]. rewrite Hvs.
    destruct (sval_ok_value sv t Hs Ht) as [v [-> _]]. eauto.
Qed.

Lemma getter_read_ok : forall t sv args,
  sval_ok sv t -> forallb is_value_type (snd (getter_sig t)) = true ->
  exists r, getter_read t sv args = Some r.
Proof.
  induction t using ty_ind'; intros sv args Hs Hg; destruct args as [|a args]; simpl in *;
    eauto; inversion Hs; subst; try (simpl in *; discriminate); eauto.
  - (* mapeamento *)
    destruct (vtype_ok t1 a) eqn:Hka; eauto.
    assert (Hw := H2). apply wf_map_inv in Hw as (Hkv & _ & Hwv).
    destruct (key_of_value_type t1 a Hka) as [z Hz]. rewrite Hz.
    simpl. apply IHt2; [apply get_or_zero_ok; auto | ].
    destruct (getter_sig t2) as [ps rs]. exact Hg.
  - (* struct *)
    destruct (struct_getter_ok fs svs H4 Hg) as [vs Hvs]. rewrite Hvs. simpl. eauto.
  - (* array fixo *)
    destruct a as [|i|]; eauto. destruct (fits_uint 256 i); eauto. simpl.
    destruct (i <? n); eauto. simpl. apply IHt; [apply get_or_zero_ok; auto; wfe|].
    destruct (getter_sig t) as [ps rs]. exact Hg.
  - (* array dinâmico *)
    destruct a as [|i|]; eauto. destruct (fits_uint 256 i); eauto. simpl.
    destruct (i <? n); eauto. simpl. apply IHt; [apply get_or_zero_ok; auto; wfe|].
    destruct (getter_sig t) as [ps rs]. exact Hg.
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
    destruct Hvd as [Hw [_ [_ Hie]]]. rewrite Hinit in Hie.
    destruct Hie as [Hvt [[mu Hty] _]].
    assert (He0 : env_ok (fr_contract F) SMap.empty SMap.empty)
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
      destruct Hcd as [[[Hn _] Hpw] [G' [mu Hb]]].
      apply args_ok_forall2 in Ha.
      assert (Ha' : Forall2 (fun v t => val_ok (fr_contract F) v t) args (map snd (cd_params cd))).
      { clear -Ha. induction Ha; constructor; auto. now apply val_ok_vtype. }
      destruct (bind_params_spec (fr_contract F) (cd_params cd) args SMap.empty Ha' Hn)
        as [rho0 [Hbind [_ Hin]]].
      rewrite Hbind.
      assert (He0 : env_ok (fr_contract F) (tenv_of SMap.empty (cd_params cd)) rho0).
      { intros x t Hx. apply tenv_of_inv in Hx as [Hx|Hx]; eauto.
        rewrite SMap.get_empty in Hx. discriminate. }
      assert (Hr : rets_ok (mkK [] false false) [] (tenv_of SMap.empty (cd_params cd)))
        by (split; [reflexivity | split; [intros y t [] | constructor]]).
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
        assert (Hargs' : Forall2 (fun v t => val_ok C v t) args (map snd (fd_params fd))).
        { clear -Hargs. induction Hargs; constructor; auto. now apply val_ok_vtype. }
        pose proof (proj1 (proj2 (proj2 (proj2 (safety P (fuel))))) (mkFrame to C from b)
                      sg f args fd Hwf Hf Hargs' Hi) as Hs.
        destruct (call fuel (mkFrame to C from b) sg f args) as [[[rets|err] sg']| |];
          auto.
        destruct Hs as [_ [_ Hso']]. exact Hso'.
      + destruct (find_var (c_vars C) f) as [vd|] eqn:Hvd; auto.
        destruct (vd_vis vd) eqn:Hvis; auto.
        assert (Hp : path_ty C (vd_name vd) [] = Some (vd_type vd)).
        { apply find_var_in in Hvd as Hvd'. destruct Hvd' as [_ Hname].
          unfold path_ty. rewrite Hname, Hvd. reflexivity. }
        destruct (read_storage_ok P (mkFrame to C from b) sg (vd_name vd) [] (vd_type vd)
                    (proj1 Hi) Hp) as [sv [Hr Hsv]].
        simpl in Hr. rewrite Hr.
        assert (Hgo : getter_ok vd = true).
        { destruct HwC as [_ [_ [Hvs _]]]. rewrite Forall_forall in Hvs.
          apply find_var_in in Hvd as [Hin _]. destruct (Hvs vd Hin) as [_ [_ [Hgo _]]].
          exact Hgo. }
        unfold getter_ok in Hgo. rewrite Hvis in Hgo.
        destruct (getter_read_ok (vd_type vd) sv args Hsv Hgo) as [r Hgr]. rewrite Hgr.
        destruct r; exact Hso.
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
