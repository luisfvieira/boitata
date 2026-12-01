(** * TypeSafety — T3: segurança de tipos

    Para um programa bem tipado e uma configuração bem formada (valores
    compatíveis com os tipos de Γ, storage compatível com as declarações), o
    interpretador produz um resultado normal, um revert ou [OutOfFuel], nunca
    [Stuck]. Os resultados preservam a boa formação. O teorema final,
    [interp_tx_safe], vale para transações a partir de qualquer estado bem
    formado; os lemas intermediários valem para expressões, lugares, listas,
    chamadas internas e comandos.

    Com a memória (ADR 0012), o invariante inclui o heap: cada objeto tem
    componentes do tipo certo ([heap_ok]), e toda referência aponta para um
    objeto do tipo esperado. Os tipos dos objetos nunca mudam e o heap só
    cresce ([hext]), então uma avaliação preserva a boa tipagem das
    referências guardadas pelo chamador. *)

From Stdlib Require Import ZArith String List Bool Lia.
From SolPbt Require Import Maps Syntax Values Keccak State Interp Locality Typing.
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

(** Valores de expressões: tipos valor, caminhos de storage bem tipados para
    tipos referência em storage (mapeamentos, structs e arrays), e referências
    para objetos do tipo certo para tipos em memória. *)
Definition val_ok (C : contract) (h : heap) (v : value) (t : ty) : Prop :=
  match t with
  | TMapping _ _ | TStruct _ _ | TArray _ _ | TDArray _ =>
      exists s ks, v = VPtr s ks /\ path_ty C s ks = Some t
  | TMem t1 => exists r vs, v = VRef r /\ h_get h r = Some (HObj t1 vs)
  | _ => vtype_ok t v = true
  end.

(** As locais (inclusive ponteiros de storage e referências de memória) têm
    valores dos tipos de Γ. *)
Definition env_ok (C : contract) (h : heap) (G : tenv) (rho : locals) : Prop :=
  forall x t, SMap.get G x = Some t -> exists v, SMap.get rho x = Some v /\ val_ok C h v t.

(** O tipo do componente [i] de um objeto em memória de tipo [t]. *)
Definition comp_ty (t : ty) (i : Z) : option ty :=
  match t with
  | TStruct _ fs => option_map mem_of (nth_error fs (Z.to_nat i))
  | TArray et _ | TDArray et => Some (mem_of et)
  | _ => None
  end.

(** Um objeto em memória bem formado: tipo que pode estar em memória,
    componentes dos tipos [mem_of τ_i], e o comprimento de um array fixo é o
    do tipo. *)
Definition obj_ok (C : contract) (h : heap) (t : ty) (vs : list value) : Prop :=
  mem_ok t = true /\
  match t with
  | TStruct _ fs => Forall2 (fun v ft => val_ok C h v (mem_of ft)) vs fs
  | TArray et n => Z.of_nat (length vs) = n /\ Forall (fun v => val_ok C h v (mem_of et)) vs
  | TDArray et =>
      Z.of_nat (length vs) <= 2 ^ 64 /\ Forall (fun v => val_ok C h v (mem_of et)) vs
  | _ => False
  end.

(** O heap é bem formado: objetos bem formados, e nada a partir de
    [h_next]. *)
Definition heap_ok (C : contract) (h : heap) : Prop :=
  (forall r t vs, h_get h r = Some (HObj t vs) -> obj_ok C h t vs) /\
  (forall r, h_next h <= r -> h_get h r = None).

(** [h'] estende [h]: os objetos de [h] continuam em [h'], com os mesmos
    tipos (os componentes podem ter mudado). *)
Definition hext (h h' : heap) : Prop :=
  forall r t vs, h_get h r = Some (HObj t vs) -> exists vs', h_get h' r = Some (HObj t vs').

(** Alocação: os objetos de [h] continuam em [h'], inalterados. *)
Definition hpres (h h' : heap) : Prop :=
  forall r o, h_get h r = Some o -> h_get h' r = Some o.

Definition place_ok (C : contract) (h : heap) (G : tenv) (l : place) (t : ty) : Prop :=
  match l with
  | PVar x => SMap.get G x = Some t
  | PSt s ks => path_ty C s ks = Some t
  | PMem r i =>
      exists t1 vs, h_get h r = Some (HObj t1 vs) /\ 0 <= i < Z.of_nat (length vs) /\
        comp_ty t1 i = Some t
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

Lemma val_ok_vtype : forall C h t v, vtype_ok t v = true -> val_ok C h v t.
Proof.
  intros C h t v H. pose proof (vtype_ok_value_type t v H).
  destruct t; simpl in *; auto; discriminate.
Qed.

Lemma val_ok_value_type : forall C h t v, is_value_type t = true ->
  val_ok C h v t -> vtype_ok t v = true.
Proof. intros C h t v Ht H. destruct t; simpl in *; auto; discriminate. Qed.

Lemma val_ok_ref : forall C h t v, is_value_type t = false -> is_mem t = false ->
  val_ok C h v t -> exists s ks, v = VPtr s ks /\ path_ty C s ks = Some t.
Proof. intros C h t v Ht Hm H. destruct t; simpl in *; auto; discriminate. Qed.

(** ** O heap cresce *)

Lemma hext_refl : forall h, hext h h.
Proof. intros h r t vs H. eauto. Qed.

Lemma hext_trans : forall h1 h2 h3, hext h1 h2 -> hext h2 h3 -> hext h1 h3.
Proof.
  intros h1 h2 h3 H12 H23 r t vs H. destruct (H12 r t vs H) as [vs' H']. eauto.
Qed.

Lemma hpres_refl : forall h, hpres h h.
Proof. intros h r o H. exact H. Qed.

Lemma hpres_trans : forall h1 h2 h3, hpres h1 h2 -> hpres h2 h3 -> hpres h1 h3.
Proof. intros h1 h2 h3 H12 H23 r o H. auto. Qed.

Lemma hpres_hext : forall h h', hpres h h' -> hext h h'.
Proof. intros h h' H r t vs Hg. exists vs. auto. Qed.

#[local] Hint Resolve hext_refl hpres_refl hpres_hext : core.

Lemma val_ok_hext : forall C h h' v t, hext h h' -> val_ok C h v t -> val_ok C h' v t.
Proof.
  intros C h h' v t Hx Hv. destruct t; simpl in *; auto.
  destruct Hv as [r [vs [-> Hg]]]. destruct (Hx r t vs Hg) as [vs' Hg']. eauto.
Qed.

Lemma env_ok_hext : forall C h h' G rho, hext h h' -> env_ok C h G rho -> env_ok C h' G rho.
Proof.
  intros C h h' G rho Hx He x t Hg. destruct (He x t Hg) as [v [Hv Hok]].
  eauto using val_ok_hext.
Qed.

Lemma Forall2_val_hext : forall C h h' vs ts, hext h h' ->
  Forall2 (fun v t => val_ok C h v t) vs ts -> Forall2 (fun v t => val_ok C h' v t) vs ts.
Proof.
  intros C h h' vs ts Hx H. induction H; constructor; eauto using val_ok_hext.
Qed.

Lemma obj_ok_hext : forall C h h' t vs, hext h h' -> obj_ok C h t vs -> obj_ok C h' t vs.
Proof.
  intros C h h' t vs Hx [Hm Ho]. split; [exact Hm|]. clear Hm.
  destruct t; auto.
  - induction Ho; constructor; eauto using val_ok_hext.
  - destruct Ho as [Hl Ho]. split; [exact Hl|]. clear Hl.
    induction Ho; constructor; eauto using val_ok_hext.
  - destruct Ho as [Hl Ho]. split; [exact Hl|]. clear Hl.
    induction Ho; constructor; eauto using val_ok_hext.
Qed.

Lemma vtype_bool : forall v, vtype_ok TBool v = true -> exists b, v = VBool b.
Proof. intros v H. destruct v; simpl in H; try discriminate; eauto. Qed.

Lemma vtype_int : forall t v, vtype_ok t v = true -> t <> TBool -> t <> TString ->
  exists z, v = VInt z.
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
  - destruct t; discriminate.
  - destruct t; simpl in Hv; try discriminate. reflexivity.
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

(** ** Objetos e operações do heap *)

Lemma Forall_nth_some : forall {A} (Q : A -> Prop) l i a,
  Forall Q l -> nth_error l i = Some a -> Q a.
Proof.
  intros A Q l i a H. revert i. induction H as [|x l Hx H IH]; intros [|i] Hn;
    simpl in Hn; try discriminate; [injection Hn as <-; exact Hx | eauto].
Qed.

Lemma Forall_replace : forall {A} (Q : A -> Prop) l i a,
  Forall Q l -> Q a -> Forall Q (replace_nth l i a).
Proof.
  intros A Q l i a H. revert i. induction H as [|x l Hx H IH]; intros [|i] Ha; simpl;
    constructor; auto.
Qed.

Lemma replace_nth_length : forall {A} (l : list A) i a, length (replace_nth l i a) = length l.
Proof. intros A l. induction l as [|x l IH]; intros [|i] a; simpl; auto. Qed.

Lemma Forall2_map_r : forall {A B C} (R : A -> C -> Prop) (f : B -> C) l1 l2,
  Forall2 R l1 (map f l2) -> Forall2 (fun a b => R a (f b)) l1 l2.
Proof.
  intros A B C R f l1 l2. revert l1. induction l2 as [|b l2 IH]; intros l1 H; simpl in H;
    inversion H; subst; constructor; auto.
Qed.

Lemma mem_of_kind : forall t, is_value_type (mem_of t) = true \/ is_mem (mem_of t) = true.
Proof. intro t. unfold mem_of. destruct (is_value_type t) eqn:E; auto. Qed.

Lemma mem_of_ref : forall t, is_value_type t = false -> mem_of t = TMem t.
Proof. intros t H. unfold mem_of. now rewrite H. Qed.

Lemma mem_of_val : forall t, is_value_type t = true -> mem_of t = t.
Proof. intros t H. unfold mem_of. now rewrite H. Qed.

Lemma comp_ty_kind : forall t i ct, comp_ty t i = Some ct ->
  is_value_type ct = true \/ is_mem ct = true.
Proof.
  intros t i ct H. destruct t; simpl in H; try discriminate.
  - destruct (nth_error fs (Z.to_nat i)); simpl in H; [|discriminate].
    injection H as <-. apply mem_of_kind.
  - injection H as <-. apply mem_of_kind.
  - injection H as <-. apply mem_of_kind.
Qed.

Lemma mem_ok_inv : forall t, mem_ok t = true ->
  wf_ty t = true /\ is_value_type t = false /\ has_map t = false.
Proof.
  intros t H. unfold mem_ok in H. repeat rewrite andb_true_iff in H.
  destruct H as [[H1 H2] H3]. apply negb_true_iff in H2, H3. auto.
Qed.

Lemma mem_ok_not_mem : forall t, mem_ok t = true -> is_mem t = false.
Proof. intros t H. apply mem_ok_inv in H as [Hw _]. destruct t; auto; simpl in Hw; discriminate. Qed.

Lemma has_map_struct : forall s fs, has_map (TStruct s fs) = false ->
  Forall (fun t => has_map t = false) fs.
Proof.
  intros s fs H. simpl in H. induction fs as [|t fs IH]; constructor;
    apply orb_false_iff in H as [H1 H2]; auto.
Qed.

Lemma obj_comp_ok : forall C h t vs i ct,
  obj_ok C h t vs -> comp_ty t i = Some ct -> 0 <= i < Z.of_nat (length vs) ->
  exists v, nth_error vs (Z.to_nat i) = Some v /\ val_ok C h v ct.
Proof.
  intros C h t vs i ct [_ Ho] Hc Hi.
  destruct (nth_error vs (Z.to_nat i)) as [v|] eqn:En.
  2: { apply nth_error_None in En. lia. }
  exists v. split; [reflexivity|].
  destruct t; simpl in Hc; try discriminate.
  - destruct (nth_error fs (Z.to_nat i)) as [ft|] eqn:Ef; simpl in Hc; [|discriminate].
    injection Hc as <-. destruct (Forall2_nth _ _ _ _ _ Ho Ef) as [v' [Hv' Hok]].
    rewrite En in Hv'. injection Hv' as <-. exact Hok.
  - injection Hc as <-. destruct Ho as [_ Ho]. exact (Forall_nth_some _ _ _ _ Ho En).
  - injection Hc as <-. destruct Ho as [_ Ho]. exact (Forall_nth_some _ _ _ _ Ho En).
Qed.

Lemma obj_replace_ok : forall C h t vs i ct v,
  obj_ok C h t vs -> comp_ty t i = Some ct -> val_ok C h v ct ->
  obj_ok C h t (replace_nth vs (Z.to_nat i) v).
Proof.
  intros C h t vs i ct v [Hm Ho] Hc Hv. split; [exact Hm|].
  destruct t; simpl in Hc; try discriminate.
  - destruct (nth_error fs (Z.to_nat i)) as [ft|] eqn:Ef; simpl in Hc; [|discriminate].
    injection Hc as <-. eapply Forall2_replace; eauto.
  - injection Hc as <-. destruct Ho as [Hl Ho]. rewrite replace_nth_length.
    split; [exact Hl|]. now apply Forall_replace.
  - injection Hc as <-. destruct Ho as [Hl Ho]. rewrite replace_nth_length.
    split; [exact Hl|]. now apply Forall_replace.
Qed.

Lemma heap_ok_empty : forall C, heap_ok C empty_heap.
Proof.
  intro C. split.
  - intros r t vs H. unfold h_get in H. simpl in H. discriminate.
  - intros r _. reflexivity.
Qed.

Lemma val_ok_mem_obj : forall C h v t, heap_ok C h -> val_ok C h v (TMem t) ->
  exists r vs, v = VRef r /\ h_get h r = Some (HObj t vs) /\ obj_ok C h t vs.
Proof.
  intros C h v t [Ho _] [r [vs [-> Hg]]]. exists r, vs. split; [reflexivity|]. split; eauto.
Qed.

Lemma val_ok_mem_ok : forall C h v t, heap_ok C h -> val_ok C h v (TMem t) -> mem_ok t = true.
Proof.
  intros C h v t Hh Hv. destruct (val_ok_mem_obj C h v t Hh Hv) as [r [vs [_ [_ [Hm _]]]]].
  exact Hm.
Qed.

Lemma h_alloc_ok : forall C h t vs r h',
  heap_ok C h -> obj_ok C h t vs -> h_alloc (HObj t vs) h = (r, h') ->
  heap_ok C h' /\ hpres h h' /\ h_get h' r = Some (HObj t vs).
Proof.
  intros C h t vs r h' [Ho Hf] Hobj Ha. unfold h_alloc in Ha. injection Ha as <- <-.
  assert (Hp : hpres h (mkHeap (h_next h + 1)
                         (ZMap.set (h_objs h) (h_next h) (HObj t vs)))).
  { intros r o Hg. unfold h_get in *. simpl. rewrite ?ZMap.get_set.
    destruct (Z.eqb_spec r (h_next h)) as [->|]; [|exact Hg].
    rewrite (Hf (h_next h)) in Hg; [discriminate | lia]. }
  split; [split|split; [exact Hp|]].
  - intros r t' vs' Hg. unfold h_get in Hg. simpl in Hg. rewrite ?ZMap.get_set in Hg.
    destruct (Z.eqb_spec r (h_next h)).
    + injection Hg as <- <-. eapply obj_ok_hext; [apply hpres_hext; exact Hp | exact Hobj].
    + eapply obj_ok_hext; [apply hpres_hext; exact Hp|]. apply (Ho r). exact Hg.
  - intros r Hr. unfold h_get. simpl in *. rewrite ?ZMap.get_set.
    destruct (Z.eqb_spec r (h_next h)); [lia|]. apply Hf. lia.
  - unfold h_get. simpl. rewrite Z.eqb_refl. reflexivity.
Qed.

(** Daqui em diante, [simpl] não expande [h_alloc]: as provas usam [h_alloc_ok]. *)
#[local] Opaque h_alloc.

Lemma h_write_ok : forall C h r t vs i ct v,
  heap_ok C h -> h_get h r = Some (HObj t vs) -> comp_ty t i = Some ct -> val_ok C h v ct ->
  exists h', h_write h r i v = Some h' /\ heap_ok C h' /\ hext h h' /\
    h_get h' r = Some (HObj t (replace_nth vs (Z.to_nat i) v)).
Proof.
  intros C h r t vs i ct v [Ho Hf] Hg Hc Hv. unfold h_write. rewrite Hg.
  eexists. split; [reflexivity|].
  set (h' := h_set h r (HObj t (replace_nth vs (Z.to_nat i) v))).
  assert (Hg' : forall r', h_get h' r' =
            if Z.eqb r' r then Some (HObj t (replace_nth vs (Z.to_nat i) v)) else h_get h r').
  { intro r'. unfold h', h_get, h_set. simpl. reflexivity. }
  assert (Hx : hext h h').
  { intros r' t' vs' Hr'. rewrite Hg'. destruct (Z.eqb_spec r' r).
    - subst. rewrite Hg in Hr'. injection Hr' as <- <-. eauto.
    - eauto. }
  split; [split|split; [exact Hx|]].
  - intros r' t' vs' Hr'. rewrite Hg' in Hr'. destruct (Z.eqb_spec r' r).
    + injection Hr' as <- <-. eapply obj_ok_hext; [exact Hx|].
      eapply obj_replace_ok; eauto.
    + eapply obj_ok_hext; [exact Hx|]. eauto.
  - intros r' Hr'. rewrite Hg'. unfold h', h_set in Hr'. simpl in Hr'.
    destruct (Z.eqb_spec r' r).
    + subst. rewrite Hf in Hg; [discriminate | exact Hr'].
    + apply Hf. exact Hr'.
  - rewrite Hg', Z.eqb_refl. reflexivity.
Qed.

(** *** Alocação de objetos zerados *)

Fixpoint alloc_fields (fs : list ty) (h : heap) : list value * heap :=
  match fs with
  | [] => ([], h)
  | t1 :: l' =>
      let '(v, h1) := alloc_zero t1 h in
      let '(vs, h2) := alloc_fields l' h1 in (v :: vs, h2)
  end.

Lemma alloc_zero_struct : forall s fs h, alloc_zero (TStruct s fs) h =
  let '(vs, h1) := alloc_fields fs h in
  let '(r, h2) := h_alloc (HObj (TStruct s fs) vs) h1 in (VRef r, h2).
Proof. reflexivity. Qed.

Lemma alloc_zero_array : forall et n h, alloc_zero (TArray et n) h =
  let '(vs, h1) := alloc_zeros et (Z.to_nat n) h in
  let '(r, h2) := h_alloc (HObj (TArray et n) vs) h1 in (VRef r, h2).
Proof. reflexivity. Qed.

Lemma alloc_zeros_S : forall et k h, alloc_zeros et (S k) h =
  let '(v, h1) := alloc_zero et h in
  let '(vs, h2) := alloc_zeros et k h1 in (v :: vs, h2).
Proof. reflexivity. Qed.

Lemma alloc_zeros_ok : forall et C,
  (forall h v h', heap_ok C h -> alloc_zero et h = (v, h') ->
     heap_ok C h' /\ hpres h h' /\ val_ok C h' v (mem_of et)) ->
  forall k h vs h', heap_ok C h -> alloc_zeros et k h = (vs, h') ->
  heap_ok C h' /\ hpres h h' /\ length vs = k /\
  Forall (fun v => val_ok C h' v (mem_of et)) vs.
Proof.
  intros et C Hz k. induction k as [|k IH]; intros h vs h' Hh Ha.
  - simpl in Ha. injection Ha as <- <-. auto.
  - rewrite alloc_zeros_S in Ha. revert Ha. destruct (alloc_zero et h) as [v h1] eqn:E1.
    destruct (alloc_zeros et k h1) as [vs1 h2] eqn:E2. intro Ha. injection Ha as <- <-.
    destruct (Hz h v h1 Hh E1) as [Hh1 [Hp1 Hv]].
    destruct (IH h1 vs1 h2 Hh1 E2) as [Hh2 [Hp2 [Hl Hf]]].
    split; [exact Hh2|]. split; [eapply hpres_trans; eauto|]. split; [simpl; auto|].
    constructor; auto. eapply val_ok_hext; [apply hpres_hext; exact Hp2 | exact Hv].
Qed.

Lemma alloc_zero_ok : forall t C h v h', wf_ty t = true -> has_map t = false ->
  heap_ok C h -> alloc_zero t h = (v, h') ->
  heap_ok C h' /\ hpres h h' /\ val_ok C h' v (mem_of t).
Proof.
  induction t using ty_ind'; intros C h v h' Hw Hm Hh Ha;
    try (simpl in Ha; injection Ha as <- <-; refine (conj Hh (conj (hpres_refl _) _));
         rewrite mem_of_val by reflexivity; apply val_ok_vtype;
         change (vtype_ok t (zero_value t) = true) || apply zero_value_ok;
         unfold wf_vty; simpl in *; first [exact Hw | reflexivity]).
  - simpl in Hm. discriminate.
  - rewrite alloc_zero_struct in Ha. revert Ha.
    destruct (alloc_fields fs h) as [vs h1] eqn:E1.
    destruct (h_alloc (HObj (TStruct s fs) vs) h1) as [r h2] eqn:E2.
    intro Ha. injection Ha as <- <-.
    pose proof (wf_struct_inv _ _ Hw) as Hwf. pose proof (has_map_struct _ _ Hm) as Hmf.
    assert (Aux : forall l h0 vs0 h1',
      Forall (fun t => forall C h v h', wf_ty t = true -> has_map t = false -> heap_ok C h ->
                alloc_zero t h = (v, h') ->
                heap_ok C h' /\ hpres h h' /\ val_ok C h' v (mem_of t)) l ->
      Forall (fun t => wf_ty t = true) l -> Forall (fun t => has_map t = false) l ->
      heap_ok C h0 -> alloc_fields l h0 = (vs0, h1') ->
      heap_ok C h1' /\ hpres h0 h1' /\ Forall2 (fun v ft => val_ok C h1' v (mem_of ft)) vs0 l).
    { induction l as [|t1 l IHl]; intros h0 vs0 h1' HF HW HM Hh0 Ha0; simpl in Ha0.
      - injection Ha0 as <- <-. auto.
      - inversion HF as [|? ? Ht1 HF']; subst. inversion HW; subst. inversion HM; subst.
        revert Ha0. destruct (alloc_zero t1 h0) as [v1 ha] eqn:Ea.
        destruct (alloc_fields l ha) as [vs1 hb] eqn:Eb. intro Ha0. injection Ha0 as <- <-.
        destruct (Ht1 C h0 v1 ha ltac:(assumption) ltac:(assumption) Hh0 Ea)
          as [Hha [Hpa Hva]].
        destruct (IHl ha vs1 hb HF' ltac:(assumption) ltac:(assumption) Hha Eb)
          as [Hhb [Hpb Hfb]].
        split; [exact Hhb|]. split; [eapply hpres_trans; eauto|].
        constructor; auto. eapply val_ok_hext; [apply hpres_hext; exact Hpb | exact Hva]. }
    destruct (Aux fs h vs h1 H Hwf Hmf Hh E1) as [Hh1 [Hp1 Hf1]].
    assert (Hobj : obj_ok C h1 (TStruct s fs) vs).
    { split; [unfold mem_ok; rewrite Hw, Hm; reflexivity | exact Hf1]. }
    destruct (h_alloc_ok C h1 _ vs r h2 Hh1 Hobj E2) as [Hh2 [Hp2 Hg2]].
    split; [exact Hh2|]. split; [eapply hpres_trans; eauto|].
    simpl. eauto.
  - rewrite alloc_zero_array in Ha. revert Ha.
    destruct (alloc_zeros t (Z.to_nat n) h) as [vs h1] eqn:E1.
    destruct (h_alloc (HObj (TArray t n) vs) h1) as [r h2] eqn:E2.
    intro Ha. injection Ha as <- <-.
    assert (Hwt : wf_ty t = true) by (eapply wf_elem; [exact Hw | reflexivity]).
    simpl in Hm.
    destruct (alloc_zeros_ok t C (fun h0 v0 h0' Hh0 Ha0 => IHt C h0 v0 h0' Hwt Hm Hh0 Ha0)
                (Z.to_nat n) h vs h1 Hh E1) as [Hh1 [Hp1 [Hl Hf1]]].
    assert (Hobj : obj_ok C h1 (TArray t n) vs).
    { split; [unfold mem_ok; rewrite Hw; simpl; rewrite Hm; reflexivity|].
      split; [|exact Hf1]. rewrite Hl. simpl in Hw. repeat rewrite andb_true_iff in Hw.
      rewrite Z.leb_le in Hw. lia. }
    destruct (h_alloc_ok C h1 _ vs r h2 Hh1 Hobj E2) as [Hh2 [Hp2 Hg2]].
    split; [exact Hh2|]. split; [eapply hpres_trans; eauto|]. simpl. eauto.
  - simpl in Ha. revert Ha.
    destruct (h_alloc (HObj (TDArray t) []) h) as [r h2] eqn:E2. intro Ha.
    injection Ha as <- <-.
    assert (Hobj : obj_ok C h (TDArray t) []).
    { split; [unfold mem_ok; simpl; simpl in Hw, Hm; rewrite Hw, Hm; reflexivity|].
      simpl. split; [lia | constructor]. }
    destruct (h_alloc_ok C h _ [] r h2 Hh Hobj E2) as [Hh2 [Hp2 Hg2]].
    split; [exact Hh2|]. split; [exact Hp2|]. simpl. eauto.
  - simpl in Hw. discriminate.
Qed.

Lemma alloc_new_ok : forall et n C h v h', wf_ty et = true -> has_map et = false ->
  alloc_ok n = true -> heap_ok C h -> alloc_new et n h = (v, h') ->
  heap_ok C h' /\ hpres h h' /\ val_ok C h' v (TMem (TDArray et)).
Proof.
  intros et n C h v h' Hw Hm Hok Hh Ha. unfold alloc_new in Ha. revert Ha.
  destruct (alloc_zeros et (Z.to_nat n) h) as [vs h1] eqn:E1.
  destruct (h_alloc (HObj (TDArray et) vs) h1) as [r h2] eqn:E2.
  intro Ha. injection Ha as <- <-.
  destruct (alloc_zeros_ok et C (fun h0 v0 h0' Hh0 Ha0 => alloc_zero_ok et C h0 v0 h0' Hw Hm Hh0 Ha0)
              (Z.to_nat n) h vs h1 Hh E1) as [Hh1 [Hp1 [Hl Hf1]]].
  assert (Hobj : obj_ok C h1 (TDArray et) vs).
  { split; [unfold mem_ok; simpl; rewrite Hw, Hm; reflexivity|].
    split; [|exact Hf1]. rewrite Hl. unfold alloc_ok in Hok. apply Z.ltb_lt in Hok. lia. }
  destruct (h_alloc_ok C h1 _ vs r h2 Hh1 Hobj E2) as [Hh2 [Hp2 Hg2]].
  split; [exact Hh2|]. split; [eapply hpres_trans; eauto|]. simpl. eauto.
Qed.

Lemma local_zero_ok : forall t C h v h', decl0_ok t = true -> heap_ok C h ->
  local_zero t h = (v, h') -> heap_ok C h' /\ hpres h h' /\ val_ok C h' v t.
Proof.
  intros t C h v h' Hd Hh Ha. unfold local_zero in Ha. unfold decl0_ok in Hd.
  destruct t; try (injection Ha as <- <-; refine (conj Hh (conj (hpres_refl _) _));
    apply val_ok_vtype; apply zero_value_ok; rewrite orb_false_r in Hd; exact Hd).
  simpl in Hd. apply mem_ok_inv in Hd as (Hw & Hv & Hm).
  destruct (alloc_zero_ok t C h v h' Hw Hm Hh Ha) as [Hh' [Hp Hok]].
  rewrite mem_of_ref in Hok by exact Hv. auto.
Qed.

(** *** Cópia de storage para memória *)

Fixpoint alloc_svs (fs : list ty) (svs : list sval) (h : heap) : option (list value * heap) :=
  match fs, svs with
  | [], [] => Some ([], h)
  | t1 :: l', sv1 :: svs' =>
      match alloc_sv t1 sv1 h with
      | Some (v, h1) =>
          match alloc_svs l' svs' h1 with
          | Some (vs, h2) => Some (v :: vs, h2)
          | None => None
          end
      | None => None
      end
  | _, _ => None
  end.

Definition alloc_elems (et : ty) (m : ZMap.t sval)
    : nat -> Z -> heap -> option (list value * heap) :=
  fix go (k : nat) (i : Z) (h : heap) : option (list value * heap) :=
    match k with
    | O => Some ([], h)
    | S k' =>
        match alloc_sv et (get_or_zero et m i) h with
        | Some (v, h1) =>
            match go k' (i + 1) h1 with
            | Some (vs, h2) => Some (v :: vs, h2)
            | None => None
            end
        | None => None
        end
    end.

Lemma alloc_elems_S : forall et m k i h, alloc_elems et m (S k) i h =
  match alloc_sv et (get_or_zero et m i) h with
  | Some (v, h1) =>
      match alloc_elems et m k (i + 1) h1 with
      | Some (vs, h2) => Some (v :: vs, h2)
      | None => None
      end
  | None => None
  end.
Proof. reflexivity. Qed.

Lemma alloc_sv_struct : forall s fs svs h, alloc_sv (TStruct s fs) (SStruct svs) h =
  match alloc_svs fs svs h with
  | Some (vs, h1) =>
      let '(r, h2) := h_alloc (HObj (TStruct s fs) vs) h1 in Some (VRef r, h2)
  | None => None
  end.
Proof. reflexivity. Qed.

Lemma alloc_sv_fix : forall et n0 et' n m h, alloc_sv (TArray et n0) (SFix et' n m) h =
  match alloc_elems et m (Z.to_nat n) 0 h with
  | Some (vs, h1) =>
      let '(r, h2) := h_alloc (HObj (TArray et n0) vs) h1 in Some (VRef r, h2)
  | None => None
  end.
Proof. reflexivity. Qed.

Lemma alloc_sv_dyn : forall et et' n m h, alloc_sv (TDArray et) (SDyn et' n m) h =
  match alloc_elems et m (Z.to_nat n) 0 h with
  | Some (vs, h1) =>
      let '(r, h2) := h_alloc (HObj (TDArray et) vs) h1 in Some (VRef r, h2)
  | None => None
  end.
Proof. reflexivity. Qed.

Lemma alloc_elems_ok : forall et C m, wf_ty et = true ->
  (forall z sv, ZMap.get m z = Some sv -> sval_ok sv et) ->
  (forall h sv, sval_ok sv et -> heap_ok C h -> exists v h', alloc_sv et sv h = Some (v, h') /\
     heap_ok C h' /\ hpres h h' /\ val_ok C h' v (mem_of et)) ->
  forall k i h, heap_ok C h -> exists vs h', alloc_elems et m k i h = Some (vs, h') /\
    heap_ok C h' /\ hpres h h' /\ length vs = k /\
    Forall (fun v => val_ok C h' v (mem_of et)) vs.
Proof.
  intros et C m Hw Hm Ha k. induction k as [|k IH]; intros i h Hh.
  - exists [], h. auto.
  - rewrite alloc_elems_S. destruct (Ha h (get_or_zero et m i) (get_or_zero_ok et m i Hw Hm) Hh)
      as [v [h1 [E1 [Hh1 [Hp1 Hv]]]]].
    rewrite E1. destruct (IH (i + 1) h1 Hh1) as [vs [h2 [E2 [Hh2 [Hp2 [Hl Hf]]]]]].
    rewrite E2. exists (v :: vs), h2. split; [reflexivity|]. split; [exact Hh2|].
    split; [eapply hpres_trans; eauto|]. split; [simpl; auto|].
    constructor; auto. eapply val_ok_hext; [apply hpres_hext; exact Hp2 | exact Hv].
Qed.

Lemma alloc_sv_ok : forall t C h sv, sval_ok sv t -> has_map t = false -> heap_ok C h ->
  exists v h', alloc_sv t sv h = Some (v, h') /\ heap_ok C h' /\ hpres h h' /\
    val_ok C h' v (mem_of t).
Proof.
  induction t using ty_ind'; intros C h sv Hs Hm Hh; inversion Hs; subst;
    try (match goal with H : wf_vty _ = true |- _ =>
           unfold wf_vty in H; simpl in H; discriminate H end);
    try (simpl in Hm; discriminate);
    try (exists v, h; split; [reflexivity|]; refine (conj Hh (conj (hpres_refl _) _));
         rewrite mem_of_val by reflexivity; apply val_ok_vtype; assumption).
  - (* struct *)
    rewrite alloc_sv_struct.
    pose proof (has_map_struct _ _ Hm) as Hmf.
    match goal with Hf : Forall2 sval_ok _ fs |- _ => rename Hf into Hf2 end.
    assert (Aux : forall l svs0 h0,
      Forall (fun t => forall C h sv, sval_ok sv t -> has_map t = false -> heap_ok C h ->
                exists v h', alloc_sv t sv h = Some (v, h') /\ heap_ok C h' /\ hpres h h' /\
                  val_ok C h' v (mem_of t)) l ->
      Forall (fun t => has_map t = false) l -> Forall2 sval_ok svs0 l -> heap_ok C h0 ->
      exists vs h1, alloc_svs l svs0 h0 = Some (vs, h1) /\ heap_ok C h1 /\ hpres h0 h1 /\
        Forall2 (fun v ft => val_ok C h1 v (mem_of ft)) vs l).
    { intros l svs0 h0 HF HM H2. revert h0.
      induction H2 as [|sv1 t1 svs1 l1 Hs1 H2 IH2]; intros h0 Hh0; simpl.
      - exists [], h0. auto.
      - inversion HF as [|? ? Ht1 HF']; subst. inversion HM; subst.
        destruct (Ht1 C h0 sv1 Hs1 ltac:(assumption) Hh0) as [v1 [ha [Ea [Hha [Hpa Hva]]]]].
        rewrite Ea. destruct (IH2 HF' ltac:(assumption) ha Hha) as [vs1 [hb [Eb [Hhb [Hpb Hfb]]]]].
        rewrite Eb. exists (v1 :: vs1), hb. split; [reflexivity|]. split; [exact Hhb|].
        split; [eapply hpres_trans; eauto|].
        constructor; auto. eapply val_ok_hext; [apply hpres_hext; exact Hpb | exact Hva]. }
    destruct (Aux fs svs h H Hmf Hf2 Hh) as [vs [h1 [E1 [Hh1 [Hp1 Hf1]]]]].
    rewrite E1.
    destruct (h_alloc (HObj (TStruct s fs) vs) h1) as [r h2] eqn:E2.
    assert (Hobj : obj_ok C h1 (TStruct s fs) vs).
    { split; [unfold mem_ok; match goal with Hw : wf_ty (TStruct _ _) = true |- _ =>
                rewrite Hw end; rewrite Hm; reflexivity | exact Hf1]. }
    destruct (h_alloc_ok C h1 _ vs r h2 Hh1 Hobj E2) as [Hh2 [Hp2 Hg2]].
    exists (VRef r), h2. split; [reflexivity|]. split; [exact Hh2|].
    split; [eapply hpres_trans; eauto|]. simpl. eauto.
  - (* array fixo *)
    rewrite alloc_sv_fix. simpl in Hm.
    match goal with Hw : wf_ty (TArray _ _) = true |- _ => rename Hw into Hwa end.
    assert (Hwt : wf_ty t = true) by (eapply wf_elem; [exact Hwa | reflexivity]).
    match goal with He : forall z sv, ZMap.get m z = Some sv -> sval_ok sv t |- _ =>
      rename He into Hel end.
    destruct (alloc_elems_ok t C m Hwt Hel (fun h0 sv0 Hs0 Hh0 => IHt C h0 sv0 Hs0 Hm Hh0)
                (Z.to_nat n) 0 h Hh) as [vs [h1 [E1 [Hh1 [Hp1 [Hl Hf1]]]]]].
    rewrite E1.
    destruct (h_alloc (HObj (TArray t n) vs) h1) as [r h2] eqn:E2.
    assert (Hobj : obj_ok C h1 (TArray t n) vs).
    { split; [unfold mem_ok; rewrite Hwa; simpl; rewrite Hm; reflexivity|].
      split; [|exact Hf1]. rewrite Hl. simpl in Hwa. repeat rewrite andb_true_iff in Hwa.
      rewrite Z.leb_le in Hwa. lia. }
    destruct (h_alloc_ok C h1 _ vs r h2 Hh1 Hobj E2) as [Hh2 [Hp2 Hg2]].
    exists (VRef r), h2. split; [reflexivity|]. split; [exact Hh2|].
    split; [eapply hpres_trans; eauto|]. simpl. eauto.
  - (* array dinâmico *)
    rewrite alloc_sv_dyn. simpl in Hm.
    match goal with Hw : wf_ty (TDArray _) = true |- _ => rename Hw into Hwa end.
    assert (Hwt : wf_ty t = true) by exact Hwa.
    match goal with He : forall z sv, ZMap.get m z = Some sv -> sval_ok sv t |- _ =>
      rename He into Hel end.
    destruct (alloc_elems_ok t C m Hwt Hel (fun h0 sv0 Hs0 Hh0 => IHt C h0 sv0 Hs0 Hm Hh0)
                (Z.to_nat n) 0 h Hh) as [vs [h1 [E1 [Hh1 [Hp1 [Hl Hf1]]]]]].
    rewrite E1.
    destruct (h_alloc (HObj (TDArray t) vs) h1) as [r h2] eqn:E2.
    assert (Hobj : obj_ok C h1 (TDArray t) vs).
    { split; [unfold mem_ok; simpl; rewrite Hwt, Hm; reflexivity|].
      split; [|exact Hf1]. rewrite Hl. lia. }
    destruct (h_alloc_ok C h1 _ vs r h2 Hh1 Hobj E2) as [Hh2 [Hp2 Hg2]].
    exists (VRef r), h2. split; [reflexivity|]. split; [exact Hh2|].
    split; [eapply hpres_trans; eauto|]. simpl. eauto.
Qed.

(** *** Argumentos profundos (ADR 0013) *)

Definition alloc_ds : list ty -> list dval -> heap -> list value * heap :=
  fix go (l : list ty) (ds : list dval) (h : heap) : list value * heap :=
    match l, ds with
    | t1 :: l', d1 :: ds' =>
        let '(v, h1) := alloc_d t1 d1 h in
        let '(vs, h2) := go l' ds' h1 in (v :: vs, h2)
    | _, _ => ([], h)
    end.

Definition alloc_es (et : ty) : list dval -> heap -> list value * heap :=
  fix go (ds : list dval) (h : heap) : list value * heap :=
    match ds with
    | [] => ([], h)
    | d1 :: ds' =>
        let '(v, h1) := alloc_d et d1 h in
        let '(vs, h2) := go ds' h1 in (v :: vs, h2)
    end.

Definition dval_ok_l : list ty -> list dval -> bool :=
  fix go (l : list ty) (ds : list dval) : bool :=
    match l, ds with
    | [], [] => true
    | t1 :: l', d1 :: ds' => dval_ok t1 d1 && go l' ds'
    | _, _ => false
    end.

Lemma alloc_d_struct : forall s fs ds h, alloc_d (TStruct s fs) (DTup ds) h =
  let '(vs, h1) := alloc_ds fs ds h in
  let '(r, h2) := h_alloc (HObj (TStruct s fs) vs) h1 in (VRef r, h2).
Proof. reflexivity. Qed.

Lemma alloc_d_fix : forall et n ds h, alloc_d (TArray et n) (DArr ds) h =
  let '(vs, h1) := alloc_es et ds h in
  let '(r, h2) := h_alloc (HObj (TArray et n) vs) h1 in (VRef r, h2).
Proof. reflexivity. Qed.

Lemma alloc_d_dyn : forall et ds h, alloc_d (TDArray et) (DArr ds) h =
  let '(vs, h1) := alloc_es et ds h in
  let '(r, h2) := h_alloc (HObj (TDArray et) vs) h1 in (VRef r, h2).
Proof. reflexivity. Qed.

Lemma dval_ok_struct : forall s fs ds, dval_ok (TStruct s fs) (DTup ds) = dval_ok_l fs ds.
Proof. reflexivity. Qed.

Lemma alloc_es_cons : forall et d ds h, alloc_es et (d :: ds) h =
  let '(v, h1) := alloc_d et d h in
  let '(vs, h2) := alloc_es et ds h1 in (v :: vs, h2).
Proof. reflexivity. Qed.

Lemma alloc_ds_cons : forall t l d ds h, alloc_ds (t :: l) (d :: ds) h =
  let '(v, h1) := alloc_d t d h in
  let '(vs, h2) := alloc_ds l ds h1 in (v :: vs, h2).
Proof. reflexivity. Qed.

Lemma alloc_es_ok : forall et C,
  (forall d h v h', dval_ok et d = true -> heap_ok C h -> alloc_d et d h = (v, h') ->
     heap_ok C h' /\ hpres h h' /\ val_ok C h' v (mem_of et)) ->
  forall ds h vs h', forallb (dval_ok et) ds = true -> heap_ok C h ->
  alloc_es et ds h = (vs, h') ->
  heap_ok C h' /\ hpres h h' /\ length vs = length ds /\
  Forall (fun v => val_ok C h' v (mem_of et)) vs.
Proof.
  intros et C Hd ds. induction ds as [|d ds IH]; intros h vs h' Hok Hh Ha.
  - simpl in Ha. injection Ha as <- <-. auto.
  - rewrite alloc_es_cons in Ha. simpl in Hok. apply andb_true_iff in Hok as [Hd1 Hok].
    revert Ha. destruct (alloc_d et d h) as [v h1] eqn:E1.
    destruct (alloc_es et ds h1) as [vs1 h2] eqn:E2. intro Ha. injection Ha as <- <-.
    destruct (Hd d h v h1 Hd1 Hh E1) as [Hh1 [Hp1 Hv]].
    destruct (IH h1 vs1 h2 Hok Hh1 E2) as [Hh2 [Hp2 [Hl Hf]]].
    split; [exact Hh2|]. split; [eapply hpres_trans; eauto|]. split; [simpl; auto|].
    constructor; auto. eapply val_ok_hext; [apply hpres_hext; exact Hp2 | exact Hv].
Qed.

Lemma alloc_d_ok : forall t C h d v h', wf_ty t = true -> has_map t = false ->
  dval_ok t d = true -> heap_ok C h -> alloc_d t d h = (v, h') ->
  heap_ok C h' /\ hpres h h' /\ val_ok C h' v (mem_of t).
Proof.
  induction t using ty_ind'; intros C h d v h' Hw Hm Hd Hh Ha;
    try (simpl in Hm; discriminate);
    try (simpl in Hw; discriminate);
    try (destruct d; simpl in Hd; try discriminate; simpl in Ha; injection Ha as <- <-;
         refine (conj Hh (conj (hpres_refl _) _)); rewrite mem_of_val by reflexivity;
         apply val_ok_vtype; exact Hd);
    destruct d as [v0|ds|ds]; try (simpl in Hd; discriminate).
  - (* struct *)
    rewrite dval_ok_struct in Hd. rewrite alloc_d_struct in Ha. revert Ha.
    destruct (alloc_ds fs ds h) as [vs h1] eqn:E1.
    destruct (h_alloc (HObj (TStruct s fs) vs) h1) as [r h2] eqn:E2.
    intro Ha. injection Ha as <- <-.
    pose proof (wf_struct_inv _ _ Hw) as Hwf. pose proof (has_map_struct _ _ Hm) as Hmf.
    assert (Aux : forall l ds0 h0 vs0 h1',
      Forall (fun t => forall C h d v h', wf_ty t = true -> has_map t = false ->
                dval_ok t d = true -> heap_ok C h -> alloc_d t d h = (v, h') ->
                heap_ok C h' /\ hpres h h' /\ val_ok C h' v (mem_of t)) l ->
      Forall (fun t => wf_ty t = true) l -> Forall (fun t => has_map t = false) l ->
      dval_ok_l l ds0 = true -> heap_ok C h0 -> alloc_ds l ds0 h0 = (vs0, h1') ->
      heap_ok C h1' /\ hpres h0 h1' /\ Forall2 (fun v ft => val_ok C h1' v (mem_of ft)) vs0 l).
    { induction l as [|t1 l IHl]; intros ds0 h0 vs0 h1' HF HW HM Hok Hh0 Ha0;
        destruct ds0 as [|d1 ds0]; simpl in Hok; try discriminate.
      - simpl in Ha0. injection Ha0 as <- <-. auto.
      - inversion HF as [|? ? Ht1 HF']; subst. inversion HW; subst. inversion HM; subst.
        apply andb_true_iff in Hok as [Hd1 Hok].
        rewrite alloc_ds_cons in Ha0. revert Ha0.
        destruct (alloc_d t1 d1 h0) as [v1 ha] eqn:Ea.
        destruct (alloc_ds l ds0 ha) as [vs1 hb] eqn:Eb. intro Ha0. injection Ha0 as <- <-.
        destruct (Ht1 C h0 d1 v1 ha ltac:(assumption) ltac:(assumption) Hd1 Hh0 Ea)
          as [Hha [Hpa Hva]].
        destruct (IHl ds0 ha vs1 hb HF' ltac:(assumption) ltac:(assumption) Hok Hha Eb)
          as [Hhb [Hpb Hfb]].
        split; [exact Hhb|]. split; [eapply hpres_trans; eauto|].
        constructor; auto. eapply val_ok_hext; [apply hpres_hext; exact Hpb | exact Hva]. }
    destruct (Aux fs ds h vs h1 H Hwf Hmf Hd Hh E1) as [Hh1 [Hp1 Hf1]].
    assert (Hobj : obj_ok C h1 (TStruct s fs) vs).
    { split; [unfold mem_ok; rewrite Hw, Hm; reflexivity | exact Hf1]. }
    destruct (h_alloc_ok C h1 _ vs r h2 Hh1 Hobj E2) as [Hh2 [Hp2 Hg2]].
    split; [exact Hh2|]. split; [eapply hpres_trans; eauto|]. simpl. eauto.
  - (* array fixo *)
    cbn [dval_ok] in Hd. apply andb_true_iff in Hd as [Hn Hd]. apply Z.eqb_eq in Hn.
    rewrite alloc_d_fix in Ha. revert Ha.
    destruct (alloc_es t ds h) as [vs h1] eqn:E1.
    destruct (h_alloc (HObj (TArray t n) vs) h1) as [r h2] eqn:E2.
    intro Ha. injection Ha as <- <-. simpl in Hm.
    assert (Hwt : wf_ty t = true) by (eapply wf_elem; [exact Hw | reflexivity]).
    destruct (alloc_es_ok t C (fun d0 h0 v0 h0' Hd0 Hh0 Ha0 => IHt C h0 d0 v0 h0' Hwt Hm Hd0 Hh0 Ha0)
                ds h vs h1 Hd Hh E1) as [Hh1 [Hp1 [Hl Hf1]]].
    assert (Hobj : obj_ok C h1 (TArray t n) vs).
    { split; [unfold mem_ok; rewrite Hw; simpl; rewrite Hm; reflexivity|].
      split; [|exact Hf1]. rewrite Hl. exact Hn. }
    destruct (h_alloc_ok C h1 _ vs r h2 Hh1 Hobj E2) as [Hh2 [Hp2 Hg2]].
    split; [exact Hh2|]. split; [eapply hpres_trans; eauto|]. simpl. eauto.
  - (* array dinâmico *)
    cbn [dval_ok] in Hd. apply andb_true_iff in Hd as [Hn Hd]. apply Z.leb_le in Hn.
    rewrite alloc_d_dyn in Ha. revert Ha.
    destruct (alloc_es t ds h) as [vs h1] eqn:E1.
    destruct (h_alloc (HObj (TDArray t) vs) h1) as [r h2] eqn:E2.
    intro Ha. injection Ha as <- <-. simpl in Hm.
    assert (Hwt : wf_ty t = true) by exact Hw.
    destruct (alloc_es_ok t C (fun d0 h0 v0 h0' Hd0 Hh0 Ha0 => IHt C h0 d0 v0 h0' Hwt Hm Hd0 Hh0 Ha0)
                ds h vs h1 Hd Hh E1) as [Hh1 [Hp1 [Hl Hf1]]].
    assert (Hobj : obj_ok C h1 (TDArray t) vs).
    { split; [unfold mem_ok; simpl; rewrite Hwt, Hm; reflexivity|].
      split; [|exact Hf1]. rewrite Hl. exact Hn. }
    destruct (h_alloc_ok C h1 _ vs r h2 Hh1 Hobj E2) as [Hh2 [Hp2 Hg2]].
    split; [exact Hh2|]. split; [eapply hpres_trans; eauto|]. simpl. eauto.
Qed.

Lemma dval_ok_value : forall t d h, wf_vty t = true -> dval_ok t d = true ->
  exists v, d = DVal v /\ vtype_ok t v = true /\ alloc_d t d h = (v, h).
Proof.
  intros t d h Ht Hd. destruct t; unfold wf_vty in Ht; simpl in Ht; try discriminate;
    destruct d; simpl in Hd; try discriminate; eauto.
Qed.

(** Os argumentos de uma transação, alocados: valores dos tipos dos
    parâmetros (tipos valor ou referências em memória). *)
Lemma alloc_args_ok : forall C ps ds h vs h',
  Forall (fun p => decl0_ok (snd p) = true) ps -> dvals_ok ps ds = true -> heap_ok C h ->
  alloc_args ps ds h = (vs, h') ->
  heap_ok C h' /\ hpres h h' /\ Forall2 (fun v t => val_ok C h' v t) vs (map snd ps).
Proof.
  intros C ps. induction ps as [|[x t] ps IH]; intros ds h vs h' Hp Hd Hh Ha;
    destruct ds as [|d ds]; simpl in Hd; try discriminate.
  - simpl in Ha. injection Ha as <- <-. auto.
  - inversion Hp as [|? ? Ht Hp']; subst. simpl in Ht.
    apply andb_true_iff in Hd as [Hd1 Hd]. simpl in Ha. revert Ha.
    destruct (alloc_d t d h) as [v h1] eqn:E1.
    destruct (alloc_args ps ds h1) as [vs1 h2] eqn:E2. intro Ha. injection Ha as <- <-.
    assert (Hv : heap_ok C h1 /\ hpres h h1 /\ val_ok C h1 v t).
    { unfold decl0_ok in Ht. apply orb_true_iff in Ht as [Ht|Ht].
      - destruct (dval_ok_value t d h Ht Hd1) as [v0 [_ [Hv0 E]]].
        rewrite E in E1. injection E1 as <- <-. refine (conj Hh (conj (hpres_refl _) _)).
        now apply val_ok_vtype.
      - destruct t as [| | | | | | | | | | | | |t1]; simpl in Ht; try discriminate.
        apply mem_ok_inv in Ht as (Hw & Hval & Hm).
        destruct (alloc_d_ok t1 C h d v h1 Hw Hm Hd1 Hh E1) as [Hh1 [Hp1 Hv1]].
        rewrite mem_of_ref in Hv1 by exact Hval. auto. }
    destruct Hv as [Hh1 [Hp1 Hv1]].
    destruct (IH ds h1 vs1 h2 Hp' Hd Hh1 E2) as [Hh2 [Hp2 Hf]].
    split; [exact Hh2|]. split; [eapply hpres_trans; eauto|].
    constructor; auto. eapply val_ok_hext; [apply hpres_hext; exact Hp2 | exact Hv1].
Qed.

(** *** A tradução da ABI ([trad], ADR 0018) produz valores do tipo esperado *)

Lemma dec_ok : forall t w v, dec t w = Some v -> vtype_ok t v = true.
Proof.
  intros t w v H. unfold dec in H. cbv zeta in H.
  match type of H with context [if ?c then _ else _] => destruct c eqn:E end; [|discriminate].
  injection H as <-. now apply andb_true_iff in E as [E _].
Qed.

Lemma trad_ok : forall td to d d', trad td to d = Some d' -> dval_ok td d' = true.
Proof.
  induction td using ty_ind'; intros to d d' Htr.
  (* tipos valor e mapeamentos *)
  all: try (simpl in Htr; destruct d as [v|ds|ds]; try discriminate;
            repeat match type of Htr with
                   | context [match dec ?t ?w with _ => _ end] =>
                       destruct (dec t w) as [v'|] eqn:Ed; try discriminate
                   | context [if ?c then _ else _] => destruct c eqn:?; try discriminate
                   end;
            injection Htr as <-; exact (dec_ok _ _ _ Ed)).
  - (* string *)
    simpl in Htr. destruct (unmem to); destruct d as [v|ds|ds]; try discriminate;
      destruct v; simpl in Htr; try discriminate; injection Htr as <-; reflexivity.
  - (* struct *)
    simpl in Htr. destruct (unmem to) as [| | | | | | | | | |sn fo| | | ] eqn:Eto;
      destruct d as [v|ds|ds]; try discriminate;
      try (match type of Htr with context [if ?c then _ else _] => destruct c end; discriminate).
    match type of Htr with context [match ?x with Some _ => _ | None => _ end] =>
      destruct x as [xs|] eqn:Eg; [|discriminate] end.
    injection Htr as <-. rewrite dval_ok_struct.
    clear Eto. revert fo ds xs Eg. induction H as [|t1 fs' Ht1 Hfs IH];
      intros [|o fo'] [|d1 ds'] xs Eg; simpl in Eg; try discriminate.
    + injection Eg as <-. reflexivity.
    + destruct (trad t1 o d1) as [x|] eqn:E1; [|discriminate].
      match type of Eg with context [match ?y with Some _ => _ | None => _ end] =>
        destruct y as [xs'|] eqn:E2; [|discriminate] end.
      injection Eg as <-. simpl. rewrite (Ht1 _ _ _ E1). simpl. eapply IH; eauto.
  - (* array fixo *)
    simpl in Htr. destruct (unmem to) as [| | | | | | | | | | |eo no| | ] eqn:Eto;
      destruct d as [v|ds|ds]; try discriminate;
      try (match type of Htr with context [if ?c then _ else _] => destruct c end; discriminate).
    destruct (Z.of_nat (length ds) =? n) eqn:El; [|discriminate].
    match type of Htr with context [match ?x with Some _ => _ | None => _ end] =>
      destruct x as [xs|] eqn:Eg; [|discriminate] end.
    injection Htr as <-.
    assert (Hg : forallb (dval_ok td) xs = true /\ length xs = length ds).
    { clear El Eto. revert xs Eg. induction ds as [|d1 ds' IH]; intros xs Eg; simpl in Eg.
      - injection Eg as <-. auto.
      - destruct (trad td eo d1) as [x|] eqn:E1; [|discriminate].
        match type of Eg with context [match ?y with Some _ => _ | None => _ end] =>
          destruct y as [xs'|] eqn:E2; [|discriminate] end.
        injection Eg as <-. destruct (IH xs' eq_refl) as [A B]. simpl.
        rewrite (IHtd _ _ _ E1), A. simpl. auto. }
    destruct Hg as [Hg Hlen]. simpl. rewrite Hlen, El, Hg. reflexivity.
  - (* array dinâmico *)
    simpl in Htr. destruct (unmem to) as [| | | | | | | | | | | |eo| ] eqn:Eto;
      destruct d as [v|ds|ds]; try discriminate;
      try (match type of Htr with context [if ?c then _ else _] => destruct c end; discriminate).
    match type of Htr with context [if ?c then _ else _] =>
      destruct c eqn:El; [|discriminate] end.
    match type of Htr with context [match ?x with Some _ => _ | None => _ end] =>
      destruct x as [xs|] eqn:Eg; [|discriminate] end.
    injection Htr as <-.
    assert (Hg : forallb (dval_ok td) xs = true /\ length xs = length ds).
    { clear El Eto. revert xs Eg. induction ds as [|d1 ds' IH]; intros xs Eg; simpl in Eg.
      - injection Eg as <-. auto.
      - destruct (trad td eo d1) as [x|] eqn:E1; [|discriminate].
        match type of Eg with context [match ?y with Some _ => _ | None => _ end] =>
          destruct y as [xs'|] eqn:E2; [|discriminate] end.
        injection Eg as <-. destruct (IH xs' eq_refl) as [A B]. simpl.
        rewrite (IHtd _ _ _ E1), A. simpl. auto. }
    destruct Hg as [Hg Hlen]. simpl. rewrite Hlen, El, Hg. reflexivity.
  - (* memória *)
    simpl in Htr. simpl. eapply IHtd; eauto.
Qed.

Lemma trad_l_ok : forall td to ds ds' ps,
  trad_l td to ds = Some ds' -> map snd ps = td -> dvals_ok ps ds' = true.
Proof.
  induction td as [|t td IH]; intros to ds ds' ps H Hp; simpl in H.
  - injection H as <-. destruct ps; [reflexivity | discriminate].
  - destruct to as [|o to']; [discriminate|]. destruct ds as [|d ds0]; [discriminate|].
    destruct (trad t o d) as [x|] eqn:E1; [|discriminate].
    destruct (trad_l td to' ds0) as [xs|] eqn:E2; [|discriminate].
    injection H as <-. destruct ps as [|[y t'] ps]; [discriminate|].
    simpl in Hp. injection Hp as -> Hp. simpl. rewrite (trad_ok _ _ _ _ E1). simpl.
    eapply IH; eauto.
Qed.

Lemma alloc_rets_ok : forall C rs ds h us h',
  forallb decl0_ok rs = true -> dvals_ok (map (fun t => (EmptyString, t)) rs) ds = true ->
  heap_ok C h -> alloc_rets rs ds h = (us, h') ->
  heap_ok C h' /\ hpres h h' /\ Forall2 (fun v t => val_ok C h' v t) us rs.
Proof.
  intros C rs ds h us h' Hd Hok Hh Ha. unfold alloc_rets in Ha.
  assert (Hp : Forall (fun p => decl0_ok (snd p) = true) (map (fun t => (EmptyString, t)) rs)).
  { apply Forall_forall. intros [x t] Hin. apply in_map_iff in Hin as [t' [E Hin]].
    injection E as <- <-. rewrite forallb_forall in Hd. simpl. auto. }
  destruct (alloc_args_ok C _ _ _ _ _ Hp Hok Hh Ha) as [A [B Cc]].
  rewrite map_map in Cc. simpl in Cc. rewrite map_id in Cc. auto.
Qed.

(** *** Cópia de memória para storage *)

Definition mem_svs (h : heap) : list ty -> list value -> option (list sval) :=
  fix go (l : list ty) (vs : list value) : option (list sval) :=
    match l, vs with
    | [], [] => Some []
    | t1 :: l', v1 :: vs' =>
        match mem_sv h t1 v1, go l' vs' with
        | Some sv1, Some svs => Some (sv1 :: svs)
        | _, _ => None
        end
    | _, _ => None
    end.

Lemma mem_svs_cons : forall h t1 l v1 vs, mem_svs h (t1 :: l) (v1 :: vs) =
  match mem_sv h t1 v1, mem_svs h l vs with
  | Some sv1, Some svs => Some (sv1 :: svs)
  | _, _ => None
  end.
Proof. reflexivity. Qed.

Definition mem_elems (h : heap) (et : ty) : list value -> option (list sval) :=
  fix go (vs : list value) : option (list sval) :=
    match vs with
    | [] => Some []
    | v1 :: vs' =>
        match mem_sv h et v1, go vs' with
        | Some sv1, Some svs => Some (sv1 :: svs)
        | _, _ => None
        end
    end.

Lemma mem_elems_cons : forall h et v1 vs, mem_elems h et (v1 :: vs) =
  match mem_sv h et v1, mem_elems h et vs with
  | Some sv1, Some svs => Some (sv1 :: svs)
  | _, _ => None
  end.
Proof. reflexivity. Qed.

Lemma mem_sv_struct : forall h s fs r, mem_sv h (TStruct s fs) (VRef r) =
  match h_get h r with
  | Some (HObj _ vs) =>
      match mem_svs h fs vs with Some svs => Some (SStruct svs) | None => None end
  | None => None
  end.
Proof. reflexivity. Qed.

Lemma mem_sv_fix : forall h et n r, mem_sv h (TArray et n) (VRef r) =
  match h_get h r with
  | Some (HObj _ vs) =>
      match mem_elems h et vs with
      | Some svs => Some (SFix et (Z.of_nat (length vs)) (zmap_of_list 0 svs))
      | None => None
      end
  | None => None
  end.
Proof. reflexivity. Qed.

Lemma mem_sv_dyn : forall h et r, mem_sv h (TDArray et) (VRef r) =
  match h_get h r with
  | Some (HObj _ vs) =>
      match mem_elems h et vs with
      | Some svs => Some (SDyn et (Z.of_nat (length vs)) (zmap_of_list 0 svs))
      | None => None
      end
  | None => None
  end.
Proof. reflexivity. Qed.

Lemma zmap_of_list_in : forall {A} (l : list A) i z x,
  ZMap.get (zmap_of_list i l) z = Some x -> In x l.
Proof.
  intros A l. induction l as [|y l IH]; intros i z x H; simpl in H.
  - discriminate.
  - destruct (z =? i).
    + injection H as <-. left. reflexivity.
    + right. eauto.
Qed.

Lemma mem_elems_ok : forall C h et vs,
  (forall v, val_ok C h v (mem_of et) -> exists sv, mem_sv h et v = Some sv /\ sval_ok sv et) ->
  Forall (fun v => val_ok C h v (mem_of et)) vs ->
  exists svs, mem_elems h et vs = Some svs /\ Forall (fun sv => sval_ok sv et) svs /\
    length svs = length vs.
Proof.
  intros C h et vs Hm Hf. induction Hf as [|v vs Hv Hf IH].
  - exists []. auto.
  - rewrite mem_elems_cons. destruct (Hm v Hv) as [sv [E1 Hs]]. rewrite E1.
    destruct IH as [svs [E2 [Hf2 Hl]]]. rewrite E2. exists (sv :: svs). simpl. auto.
Qed.

Lemma mem_sv_ok : forall t C h v, heap_ok C h -> wf_ty t = true -> has_map t = false ->
  val_ok C h v (mem_of t) -> exists sv, mem_sv h t v = Some sv /\ sval_ok sv t.
Proof.
  induction t using ty_ind'; intros C h v Hh Hw Hm Hv;
    try (unfold mem_of in Hv; simpl in Hv; eexists; split; [reflexivity|];
         constructor; [unfold wf_vty; simpl in *; rewrite ?Hw; reflexivity | exact Hv]).
  - simpl in Hm. discriminate.
  - rewrite mem_of_ref in Hv by reflexivity.
    destruct (val_ok_mem_obj C h v _ Hh Hv) as [r [vs [-> [Hg [_ Ho]]]]].
    rewrite mem_sv_struct, Hg.
    pose proof (wf_struct_inv _ _ Hw) as Hwf. pose proof (has_map_struct _ _ Hm) as Hmf.
    assert (Aux : forall l vs0,
      Forall (fun t => forall C h v, heap_ok C h -> wf_ty t = true -> has_map t = false ->
                val_ok C h v (mem_of t) -> exists sv, mem_sv h t v = Some sv /\ sval_ok sv t) l ->
      Forall (fun t => wf_ty t = true) l -> Forall (fun t => has_map t = false) l ->
      Forall2 (fun v ft => val_ok C h v (mem_of ft)) vs0 l ->
      exists svs, mem_svs h l vs0 = Some svs /\ Forall2 sval_ok svs l).
    { intros l vs0 HF HW HM H2. induction H2 as [|v1 t1 vs1 l1 Hv1 H2 IH2].
      - exists []. auto.
      - rewrite mem_svs_cons.
        inversion HF as [|? ? Ht1 HF']; subst. inversion HW; subst. inversion HM; subst.
        destruct (Ht1 C h v1 Hh ltac:(assumption) ltac:(assumption) Hv1) as [sv1 [E1 Hs1]].
        rewrite E1. destruct (IH2 HF' ltac:(assumption) ltac:(assumption)) as [svs [E2 Hs2]].
        rewrite E2. eauto. }
    destruct (Aux fs vs H Hwf Hmf Ho) as [svs [E Hs]]. rewrite E.
    eexists. split; [reflexivity|]. constructor; auto.
  - rewrite mem_of_ref in Hv by reflexivity.
    destruct (val_ok_mem_obj C h v _ Hh Hv) as [r [vs [-> [Hg [_ [Hl Ho]]]]]].
    rewrite mem_sv_fix, Hg. simpl in Hm.
    assert (Hwt : wf_ty t = true) by (eapply wf_elem; [exact Hw | reflexivity]).
    destruct (mem_elems_ok C h t vs (fun v0 Hv0 => IHt C h v0 Hh Hwt Hm Hv0) Ho)
      as [svs [E [Hs Hls]]].
    rewrite E. eexists. split; [reflexivity|]. rewrite Hl. constructor; auto.
    intros z sv Hz. apply zmap_of_list_in in Hz. rewrite Forall_forall in Hs. auto.
  - rewrite mem_of_ref in Hv by reflexivity.
    destruct (val_ok_mem_obj C h v _ Hh Hv) as [r [vs [-> [Hg [_ [Hl Ho]]]]]].
    rewrite mem_sv_dyn, Hg. simpl in Hm. simpl in Hw.
    destruct (mem_elems_ok C h t vs (fun v0 Hv0 => IHt C h v0 Hh Hw Hm Hv0) Ho)
      as [svs [E [Hs Hls]]].
    rewrite E. eexists. split; [reflexivity|]. constructor; auto; [lia|].
    intros z sv Hz. apply zmap_of_list_in in Hz. rewrite Forall_forall in Hs. auto.
  - simpl in Hw. discriminate.
Qed.

(** O comprimento de um array em memória cabe em [uint256]. *)
Lemma obj_len_ok : forall C h t vs et, obj_ok C h t vs -> elem_ty (TMem t) = Some et ->
  vtype_ok (TUint 256) (VInt (Z.of_nat (length vs))) = true.
Proof.
  intros C h t vs et [Hm Ho] He. apply mem_ok_inv in Hm as [Hw _].
  apply fits_u256. destruct t; simpl in He; try discriminate.
  - destruct Ho as [Hl _]. rewrite Hl. simpl in Hw. repeat rewrite andb_true_iff in Hw.
    rewrite Z.leb_le, Z.ltb_lt in Hw. lia.
  - destruct Ho as [Hl _]. assert (2 ^ 64 < 2 ^ 256) by (apply Z.pow_lt_mono_r; lia). lia.
Qed.

(** ** Ambientes locais *)

Lemma env_ok_mono : forall C h G G' rho,
  (forall x t, SMap.get G x = Some t -> SMap.get G' x = Some t) ->
  env_ok C h G' rho -> env_ok C h G rho.
Proof. intros C h G G' rho Hext H x t Hx. eauto. Qed.

Lemma env_ok_set_fresh : forall C h G rho x t v,
  SMap.get G x = None -> val_ok C h v t -> env_ok C h G rho ->
  env_ok C h (SMap.set G x t) (SMap.set rho x v) /\ env_ok C h G (SMap.set rho x v).
Proof.
  intros C h G rho x t v Hx Hv He. split; intros y ty Hy.
  - rewrite SMap.get_set in Hy |- *. destruct (String.eqb_spec y x).
    + injection Hy as <-. eauto.
    + eauto.
  - rewrite SMap.get_set. destruct (String.eqb_spec y x).
    + subst. congruence.
    + eauto.
Qed.

Lemma env_ok_set_typed : forall C h G rho x t v,
  SMap.get G x = Some t -> val_ok C h v t -> env_ok C h G rho ->
  env_ok C h G (SMap.set rho x v).
Proof.
  intros C h G rho x t v Hx Hv He y ty Hy. rewrite SMap.get_set.
  destruct (String.eqb_spec y x).
  - subst. rewrite Hx in Hy. injection Hy as <-. eauto.
  - eauto.
Qed.

Lemma env_ok_restrict : forall C h G rho rho',
  env_ok C h G rho -> env_ok C h G rho' -> env_ok C h G (SMap.restrict rho' rho).
Proof.
  intros C h G rho rho' H H' x t Hx. rewrite SMap.get_restrict.
  destruct (H x t Hx) as [v [Hv _]]. rewrite Hv. eauto.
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

  (** Todo saldo cabe em [uint256] (ADR 0017). *)
  Definition bal_ok (sg : state) : Prop :=
    forall a acc, ZMap.get sg a = Some acc -> fits_uint 256 (acc_balance acc) = true.

  Definition inv (F : frame) (sg : state) : Prop := frame_ok F sg /\ state_ok sg /\ bal_ok sg.

  Lemma balance_fits : forall sg, bal_ok sg -> forall a, fits_uint 256 (balance_of sg a) = true.
  Proof.
    intros sg H a. unfold balance_of. destruct (ZMap.get sg a) as [acc|] eqn:E; [eauto|reflexivity].
  Qed.

  (** O invariante dos juízos de uma transação: estado global e heap. *)
  Definition minv (F : frame) (ms : mstate) : Prop :=
    inv F (ms_st ms) /\ heap_ok (fr_contract F) (ms_heap ms).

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
    intros F sg s ks t f [[acc [Ha [Hst Hc]]] [Hso Hbo]] Hp Hf. unfold path_ty in Hp.
    destruct (find_var (c_vars (fr_contract F)) s) as [vd|] eqn:Ev; [|discriminate].
    destruct (Hst s vd Ev) as [sv [Hg Hs]].
    destruct (update_sv_ok ks sv (vd_type vd) t f Hs Hp Hf) as [sv' [Hw Hs']].
    unfold update_storage. rewrite Ha, Hg, Hw. eexists. split; [reflexivity|].
    assert (Hst' : store_ok (fr_contract F) (SMap.set (acc_store acc) s sv')).
    { intros s' vd' Ev'. rewrite SMap.get_set. destruct (String.eqb_spec s' s).
      - subst. rewrite Ev in Ev'. injection Ev' as <-. eauto.
      - eauto. }
    split; [|split].
    - exists (mkAccount (acc_code acc) (SMap.set (acc_store acc) s sv') (acc_balance acc)).
      rewrite ZMap.get_set_eq. simpl. auto.
    - intros a acc' cn Ha' Hc'. rewrite ZMap.get_set in Ha'.
      destruct (Z.eqb_spec a (fr_this F)).
      + injection Ha' as <-. simpl in Hc'. exists (fr_contract F). auto.
      + eauto.
    - intros a acc' Ha'. rewrite ZMap.get_set in Ha'.
      destruct (Z.eqb_spec a (fr_this F)).
      + injection Ha' as <-. simpl. eauto.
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

  Lemma load_ok : forall F rho ms G l t,
    minv F ms -> env_ok (fr_contract F) (ms_heap ms) G rho ->
    place_ok (fr_contract F) (ms_heap ms) G l t ->
    exists v, load F rho ms l = Some v /\ val_ok (fr_contract F) (ms_heap ms) v t.
  Proof.
    intros F rho ms G l t [[Hf _] [Ho _]] He Hp. destruct l as [x|s ks|r i]; simpl in *.
    - destruct (He x t Hp) as [v [Hg Hv]]. eauto.
    - destruct (read_storage_ok F (ms_st ms) s ks t Hf Hp) as [sv [Hr Hs]]. rewrite Hr.
      inversion Hs; subst;
        try (exists (VPtr s ks); split; [reflexivity|]; unfold val_ok; simpl; eauto; fail).
      exists v. split; auto. now apply val_ok_vtype.
    - destruct Hp as [t1 [vs [Hg [Hi Hc]]]]. unfold h_comp. rewrite Hg.
      eapply obj_comp_ok; eauto.
  Qed.

  (** O valor de storage que uma origem de tipo [t] (em storage) ou [TMem t]
      (em memória) grava. *)
  Lemma src_sval_ok : forall F ms v t te,
    minv F ms -> wf_ty t = true -> (te = t \/ te = TMem t) ->
    val_ok (fr_contract F) (ms_heap ms) v te ->
    exists y, src_sval F ms v = Some y /\ sval_ok y t.
  Proof.
    intros F ms v t te [[Hf _] Hh] Hw [->| ->] Hv.
    - destruct (is_value_type t) eqn:Ht.
      + apply val_ok_value_type in Hv; auto. destruct v; try (destruct t; discriminate);
          simpl; eexists; (split; [reflexivity|]); constructor; auto;
          unfold wf_vty; now rewrite Ht, Hw.
      + assert (Hm : is_mem t = false) by (destruct t; auto; discriminate).
        apply val_ok_ref in Hv as [s [ks [-> Hp]]]; auto. simpl.
        eapply read_storage_ok; eauto.
    - destruct (val_ok_mem_obj _ _ v t Hh Hv) as [r [vs [-> [Hg [Hm _]]]]].
      simpl. rewrite Hg. apply mem_ok_inv in Hm as (Hw' & Hvt & Hmp).
      apply (mem_sv_ok t (fr_contract F) (ms_heap ms)); auto.
      rewrite mem_of_ref by exact Hvt. exact Hv.
  Qed.

  (** A origem de uma gravação no lugar [l], de tipo [t]: o próprio tipo, ou,
      num alvo de storage, o tipo em memória (cópia de memória para
      storage). *)
  Definition src_place_ok (l : place) (t te : ty) : Prop :=
    match l with PSt _ _ => assign_ok KStore t te = true | _ => te = t end.

  Lemma store_place_ok : forall F rho ms G l t te v,
    frame_wf F -> minv F ms -> env_ok (fr_contract F) (ms_heap ms) G rho ->
    place_ok (fr_contract F) (ms_heap ms) G l t ->
    val_ok (fr_contract F) (ms_heap ms) v te -> src_place_ok l t te ->
    exists rho' ms', store F rho ms l v = Some (rho', ms') /\
      env_ok (fr_contract F) (ms_heap ms') G rho' /\ minv F ms' /\
      hext (ms_heap ms) (ms_heap ms').
  Proof.
    intros F rho ms G l t te v Hwf Hi He Hp Hv Hc.
    destruct l as [x|s ks|r i]; simpl in *.
    - subst te. exists (SMap.set rho x v), ms. split; [reflexivity|].
      split; [|split; [exact Hi | apply hext_refl]].
      intros y ty Hy. rewrite SMap.get_set. destruct (String.eqb_spec y x).
      + subst. rewrite Hp in Hy. injection Hy as <-. eauto.
      + eauto.
    - assert (Hw : wf_ty t = true) by (eapply path_ty_wf; eauto).
      unfold assign_ok in Hc. apply orb_true_iff in Hc as [Hc|Hc];
        apply andb_true_iff in Hc as [Heq Hc];
        apply (reflect_iff _ _ (ty_eqb_spec _ _)) in Heq; subst te.
      + destruct (src_sval_ok F ms v t t Hi Hw (or_introl eq_refl) Hv) as [y [Hsrc Hy]].
        rewrite Hsrc.
        destruct (update_storage_ok F (ms_st ms) s ks t (store_into y) (proj1 Hi) Hp)
          as [sg' [Hu Hi']].
        * intros old Hold. now apply store_into_ok.
        * rewrite Hu. eexists _, _. split; [reflexivity|]. simpl.
          split; [exact He|]. split; [split; [exact Hi' | exact (proj2 Hi)] | apply hext_refl].
      + destruct (src_sval_ok F ms v t (TMem t) Hi Hw (or_intror eq_refl) Hv) as [y [Hsrc Hy]].
        rewrite Hsrc.
        pose proof (val_ok_mem_ok _ _ _ _ (proj2 Hi) Hv) as Hmo.
        apply mem_ok_inv in Hmo as (_ & _ & Hmp).
        destruct (update_storage_ok F (ms_st ms) s ks t (store_into y) (proj1 Hi) Hp)
          as [sg' [Hu Hi']].
        * intros old Hold. apply store_into_ok; auto. unfold copyable. rewrite Hmp.
          apply orb_true_r.
        * rewrite Hu. eexists _, _. split; [reflexivity|]. simpl.
          split; [exact He|]. split; [split; [exact Hi' | exact (proj2 Hi)] | apply hext_refl].
    - subst te. destruct Hp as [t1 [vs [Hg [Hb Hct]]]].
      destruct (h_write_ok _ _ r t1 vs i t v (proj2 Hi) Hg Hct Hv) as [h' [Hw [Hh' [Hx _]]]].
      rewrite Hw. eexists _, _. split; [reflexivity|]. simpl.
      split; [eapply env_ok_hext; eauto|]. split; [split; [exact (proj1 Hi) | exact Hh'] | exact Hx].
  Qed.

  (** O valor que [delete] grava. *)
  Lemma cleared_ok : forall C h v t, heap_ok C h -> val_ok C h v t ->
    is_value_type t = true \/ is_mem t = true ->
    exists v' h', cleared h v = Some (v', h') /\ heap_ok C h' /\ hpres h h' /\ val_ok C h' v' t.
  Proof.
    intros C h v t Hh Hv [Ht|Ht].
    - apply val_ok_value_type in Hv; auto.
      assert (Hnr : forall r, v <> VRef r)
        by (intros r ->; destruct t; discriminate).
      exists (clear_value v), h. split.
      + destruct v; auto. exfalso. eapply Hnr; reflexivity.
      + split; [exact Hh|]. split; [apply hpres_refl|]. apply val_ok_vtype.
        now apply clear_value_ok.
    - destruct t as [| | | | | | | | | | | | |t1]; try discriminate.
      destruct (val_ok_mem_obj C h v t1 Hh Hv) as [r [vs [-> [Hg [Hm _]]]]].
      apply mem_ok_inv in Hm as (Hw & Hvt & Hmp).
      destruct (alloc_zero t1 h) as [v' h'] eqn:Ha.
      destruct (alloc_zero_ok t1 C h v' h' Hw Hmp Hh Ha) as [Hh' [Hp Hok]].
      exists v', h'. simpl. rewrite Hg, Ha. split; [reflexivity|].
      rewrite mem_of_ref in Hok by exact Hvt. auto.
  Qed.

  Lemma delete_ok : forall F rho ms G l t,
    minv F ms -> env_ok (fr_contract F) (ms_heap ms) G rho ->
    place_ok (fr_contract F) (ms_heap ms) G l t ->
    match l with PVar _ => is_value_type t = true \/ is_mem t = true | _ => True end ->
    exists rho' ms', delete F rho ms l = Some (rho', ms') /\
      env_ok (fr_contract F) (ms_heap ms') G rho' /\ minv F ms' /\
      hext (ms_heap ms) (ms_heap ms').
  Proof.
    intros F rho ms G l t Hi He Hp Hvt. destruct l as [x|s ks|r i]; simpl in *.
    - destruct (He x t Hp) as [v [Hg Hv]]. rewrite Hg.
      destruct (cleared_ok _ _ v t (proj2 Hi) Hv Hvt) as [v' [h' [Hc [Hh' [Hpr Hv']]]]].
      rewrite Hc. eexists _, _. split; [reflexivity|]. simpl.
      split; [|split; [split; [exact (proj1 Hi) | exact Hh'] | apply hpres_hext; exact Hpr]].
      eapply env_ok_set_typed; eauto. eapply env_ok_hext; [apply hpres_hext; exact Hpr | exact He].
    - destruct (update_storage_ok F (ms_st ms) s ks t (fun old => Some (clear_sv old))
                  (proj1 Hi) Hp) as [sg' [Hu Hi']].
      + intros old Hold. eexists. split; [reflexivity|]. now apply clear_sv_ok.
      + rewrite Hu. eexists _, _. split; [reflexivity|]. simpl.
        split; [exact He|]. split; [split; [exact Hi' | exact (proj2 Hi)] | apply hext_refl].
    - destruct Hp as [t1 [vs [Hg [Hb Hct]]]].
      destruct (obj_comp_ok _ _ t1 vs i t (proj1 (proj2 Hi) r t1 vs Hg) Hct Hb) as [v [Hn Hv]].
      unfold h_comp. rewrite Hg, Hn.
      destruct (cleared_ok _ _ v t (proj2 Hi) Hv (comp_ty_kind _ _ _ Hct))
        as [v' [h1 [Hc [Hh1 [Hpr Hv']]]]].
      rewrite Hc.
      destruct (h_write_ok _ h1 r t1 vs i t v' Hh1 (Hpr _ _ Hg) Hct Hv') as [h2 [Hw [Hh2 [Hx _]]]].
      rewrite Hw. eexists _, _. split; [reflexivity|]. simpl.
      assert (Hx2 : hext (ms_heap ms) h2) by (eapply hext_trans; [apply hpres_hext; exact Hpr | exact Hx]).
      split; [eapply env_ok_hext; eauto|]. split; [split; [exact (proj1 Hi) | exact Hh2] | exact Hx2].
  Qed.
End Invariants.

(** Depois de uma chamada externa, o quadro do chamador continua válido: o
    estado só mudou por quadros em contas com código ([Locality.v]). *)
Lemma frame_ok_pres_nc : forall P F st st',
  frame_ok P F st -> state_ok P st' -> pres_nc st st' -> frame_ok P F st'.
Proof.
  intros P F st st' [acc [Ha [Hst Hc]]] Hso Hp.
  destruct (Hp _ _ Ha) as [acc' [Ha' [Hc' Hs']]].
  exists acc'. split; [exact Ha'|]. split; [|rewrite Hc'; exact Hc].
  destruct (acc_code acc) as [cn|] eqn:Ecn.
  - destruct (Hso _ _ cn Ha' ltac:(congruence)) as [C' [HC' HsC']].
    rewrite (Hc cn eq_refl) in HC'. injection HC' as <-. exact HsC'.
  - rewrite Hs' by reflexivity. exact Hst.
Qed.

Lemma entry_of_sig : forall C m e, entry_of C m = Some e -> dispatch_sig C (m_fun m) (m_tys m) = Some e.
Proof. intros C m e H. unfold entry_of in H. destruct (m_empty m); [discriminate | exact H]. Qed.

Lemma dispatch_sig_fun : forall C f ts fd,
  dispatch_sig C f ts = Some (EntFun fd) ->
  find_fun (c_funs C) f = Some fd /\ is_external (fd_vis fd) = true.
Proof.
  intros C f ts fd H. unfold dispatch_sig, dispatch in H.
  destruct (find_fun (c_funs C) f) as [fd'|] eqn:Ef.
  - destruct (is_external (fd_vis fd')) eqn:Ex; [|discriminate].
    destruct (sig_eqb _ ts); [|discriminate]. injection H as <-. auto.
  - destruct (find_var (c_vars C) f) as [vd|]; [|discriminate].
    destruct (vd_vis vd); try discriminate. destruct (sig_eqb _ ts); discriminate.
Qed.

Lemma dispatch_sig_getter : forall C f ts vd,
  dispatch_sig C f ts = Some (EntGetter vd) ->
  find_var (c_vars C) f = Some vd /\ vd_vis vd = Public.
Proof.
  intros C f ts vd H. unfold dispatch_sig, dispatch in H.
  destruct (find_fun (c_funs C) f) as [fd'|] eqn:Ef.
  - destruct (is_external (fd_vis fd')); [|discriminate].
    destruct (sig_eqb _ ts); discriminate.
  - destruct (find_var (c_vars C) f) as [vd'|]; [|discriminate].
    destruct (vd_vis vd') eqn:Ev; try discriminate.
    destruct (sig_eqb _ ts); [|discriminate]. injection H as <-. auto.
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

Lemma bind_params_spec : forall C h ps vs rho,
  Forall2 (fun v t => val_ok C h v t) vs (map snd ps) -> NoDup (map fst ps) ->
  exists rho', bind_params rho ps vs = Some rho' /\
    (forall x, ~ In x (map fst ps) -> SMap.get rho' x = SMap.get rho x) /\
    (forall x t, In (x, t) ps -> exists v, SMap.get rho' x = Some v /\ val_ok C h v t).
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

Lemma bind_zero_spec : forall C rs rho h rho' h',
  NoDup (map fst rs) -> Forall (fun p => decl0_ok (snd p) = true) rs -> heap_ok C h ->
  bind_zero rho rs h = (rho', h') ->
  heap_ok C h' /\ hpres h h' /\
  (forall x, ~ In x (map fst rs) -> SMap.get rho' x = SMap.get rho x) /\
  (forall x t, In (x, t) rs -> exists v, SMap.get rho' x = Some v /\ val_ok C h' v t).
Proof.
  induction rs as [|[y ty] rs IH]; intros rho h rho' h' Hn Hw Hh Hb; simpl in *.
  - injection Hb as <- <-. split; [exact Hh|]. split; [apply hpres_refl|].
    split; auto. intros x t [].
  - inversion Hn; subst. inversion Hw; subst. revert Hb.
    destruct (local_zero ty h) as [v h1] eqn:Hz. intro Hb.
    destruct (local_zero_ok ty C h v h1 ltac:(assumption) Hh Hz) as [Hh1 [Hp1 Hv]].
    destruct (IH (SMap.set rho y v) h1 rho' h' H2 H4 Hh1 Hb) as [Hh' [Hp' [Hout Hin]]].
    split; [exact Hh'|]. split; [eapply hpres_trans; eauto|]. split.
    + intros x Hx. rewrite Hout by tauto. apply SMap.get_set_neq. intro; subst; tauto.
    + intros x t [Heq|Hx].
      * injection Heq as <- <-. rewrite Hout by auto. rewrite SMap.get_set_eq.
        eexists; split; [reflexivity|]. eapply val_ok_hext; [apply hpres_hext; exact Hp' | exact Hv].
      * eauto.
Qed.

Lemma init_locals_ok : forall P C ps rs vs h,
  names_ok P C (ps ++ rs) -> Forall (fun p => decl0_ok (snd p) = true) rs ->
  Forall2 (fun v t => val_ok C h v t) vs (map snd ps) -> heap_ok C h ->
  exists rho0 h0, init_locals ps rs vs h = Some (rho0, h0) /\
    env_ok C h0 (tenv_of SMap.empty (ps ++ rs)) rho0 /\ heap_ok C h0 /\ hpres h h0.
Proof.
  intros P C ps rs vs h [Hn _] Hwr Hf Hh. rewrite map_app in Hn.
  assert (Hnp : NoDup (map fst ps)) by (eapply NoDup_app_remove_r; eauto).
  assert (Hnr : NoDup (map fst rs)) by (eapply NoDup_app_remove_l; eauto).
  destruct (bind_params_spec C h ps vs SMap.empty Hf Hnp) as [rho1 [Hb [_ Hin1]]].
  destruct (bind_zero rho1 rs h) as [rho0 h0] eqn:Hz.
  destruct (bind_zero_spec C rs rho1 h rho0 h0 Hnr Hwr Hh Hz) as [Hh0 [Hp0 [Hout Hin2]]].
  exists rho0, h0. unfold init_locals. rewrite Hb, Hz. split; [reflexivity|].
  split; [|split; [exact Hh0 | exact Hp0]].
  intros x t Hx. apply tenv_of_inv in Hx as [Hx|Hx];
    [|rewrite SMap.get_empty in Hx; discriminate].
  apply in_app_or in Hx as [Hx|Hx].
  - rewrite Hout.
    + destruct (Hin1 x t Hx) as [v [Hg Hv]]. exists v. split; [exact Hg|].
      eapply val_ok_hext; [apply hpres_hext; exact Hp0 | exact Hv].
    + eapply NoDup_app_disj; eauto. change x with (fst (x, t)). now apply in_map.
  - eauto.
Qed.

Lemma get_rets_ok : forall C h rs G rho,
  env_ok C h G rho -> (forall y t, In (y, t) rs -> SMap.get G y = Some t) ->
  exists vals, get_rets rho rs = Some vals /\
    Forall2 (fun v t => val_ok C h v t) vals (map snd rs).
Proof.
  induction rs as [|[y t] rs IH]; intros G rho He Hr; simpl.
  - eauto.
  - destruct (He y t (Hr y t (or_introl eq_refl))) as [v [Hv Hok]]. rewrite Hv.
    assert (Hr' : forall y' t', In (y', t') rs -> SMap.get G y' = Some t')
      by (intros; apply Hr; simpl; auto).
    destruct (IH G rho He Hr') as [vals [Hg Hf]].
    rewrite Hg. eauto.
Qed.

(** As locais novas de [SCall], [SExt] e [try] só estendem Γ. *)
Lemma tenv_opt_mono : forall xs ts G x t,
  ~ In x (somes xs) -> SMap.get G x = Some t -> SMap.get (tenv_opt G xs ts) x = Some t.
Proof.
  intros xs. induction xs as [|o xs IH]; intros ts G x t Hn Hx; [exact Hx|].
  destruct o as [y|], ts as [|t' ts]; simpl in Hn |- *; [exact Hx| |exact Hx|].
  - apply IH; [tauto|]. rewrite SMap.get_set_neq; [exact Hx|]. intro E; subst; tauto.
  - apply IH; [tauto | exact Hx].
Qed.

Lemma fresh_not_in : forall P C G xs x t,
  Forall (fresh P C G) (somes xs) -> SMap.get G x = Some t -> ~ In x (somes xs).
Proof.
  intros P C G xs x t Hf Hx Hin. rewrite Forall_forall in Hf. destruct (Hf x Hin). congruence.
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
  - (* W_Call *) eapply tenv_opt_mono; [eapply fresh_not_in|]; eauto.
  - (* W_Ext *) eapply tenv_opt_mono; [eapply fresh_not_in|]; eauto.
  - (* W_Low *)
    match goal with Hl : lt_ok _ _ _ ?kt _ |- _ =>
      destruct kt as [|y|y]; simpl in Hl;
      [subst; auto
      | destruct Hl as [[Hf _] ->]; rewrite SMap.get_set_neq; auto; intro; subst; congruence
      | destruct Hl as [_ ->]; auto] end.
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
Lemma eval_p_pvar : forall P n F rho sg e x sg',
  eval_p P n F rho sg e = Ok (XOk (PVar x), sg') -> e = EVar x.
Proof.
  intros P [|n] F rho sg e x sg' H; [discriminate|].
  destruct e; simpl in H; try discriminate;
    try (injection H as -> _; reflexivity);
    repeat (match type of H with
            | context [match ?m with _ => _ end] => destruct m; try discriminate H
            end).
Qed.

(** Uma local é alvo [KLocal]; todo outro alvo é [KStore] ou [KMem]. *)
Lemma lv_local : forall C u G lv t k mu,
  lv_type C u G lv t k mu -> k = KLocal -> exists x, lv = EVar x.
Proof.
  intros C u G lv t k mu H Hk. subst k. inversion H; subst; eauto;
    match goal with Hk : kind_of _ = KLocal |- _ =>
      unfold kind_of in Hk; destruct (is_mem _); discriminate end.
Qed.

(** Um alvo em memória tem tipo valor ou é uma referência de memória. *)
Lemma lv_mem_kind : forall C u G lv t mu,
  lv_type C u G lv t KMem mu -> is_value_type t = true \/ is_mem t = true.
Proof.
  intros C u G lv t mu H. inversion H; subst; unfold kind_of in *.
  - match goal with Hk : (if is_mem ?t1 then KMem else KStore) = KMem,
                    He : elem_ty ?t1 = Some t |- _ =>
      destruct t1 as [| | | | | | | | | | | | |[| | | | | | | | | | | | | ]]; simpl in Hk, He;
      try discriminate; injection He as <-; apply mem_of_kind end.
  - match goal with Hk : (if is_mem ?t1 then KMem else KStore) = KMem,
                    He : field_ty ?t1 _ = Some t |- _ =>
      destruct t1 as [| | | | | | | | | | | | |[| | | | | | | | | | | | | ]]; simpl in Hk, He;
      try discriminate end.
    match goal with He : option_map mem_of ?x = Some t |- _ =>
      destruct x; simpl in He; [injection He as <-; apply mem_of_kind | discriminate] end.
Qed.

(** ** Operadores *)

Lemma res_vt_ok : forall C h t r, res_vt t r ->
  match r with XOk v => val_ok C h v t | XRev _ => True end.
Proof.
  intros C h t [v|e] H; [|exact I]. apply val_ok_vtype. now apply H.
Qed.

Lemma ret_ty_decl0 : forall vis t, ret_ty_ok vis t = true -> decl0_ok t = true.
Proof.
  intros vis t H. exact H.
Qed.

Ltac hx := solve [eauto using hext_trans, hpres_hext, hext_refl].

(** ** O lema principal

    As expressões, os lugares e as listas são avaliados com as locais
    tipadas num heap [h0] anterior ao atual ([hext h0 (ms_heap sg)]); o heap
    resultante ainda estende [h0]. *)


(** ** Transações *)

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
  Forall2 sval_ok svs fs -> exists ds, struct_getter_vals fs svs = Some ds.
Proof.
  intros fs svs H. induction H as [|sv t svs fs Hs Hf IH]; simpl in *; eauto.
  destruct IH as [ds Hds]. rewrite Hds. destruct (getter_skips t); eauto.
Qed.

Lemma getter_read_ok : forall t sv args,
  sval_ok sv t -> forallb getter_ret_ok (snd (getter_sig t)) = true ->
  exists r, getter_read t sv args = Some r.
Proof.
  induction t using ty_ind'; intros sv args Hs Hg; destruct args as [|[a| |] args]; simpl in *;
    eauto; inversion Hs; subst; try (simpl in *; discriminate); eauto.
  - (* mapeamento *)
    destruct (vtype_ok t1 a) eqn:Hka; eauto.
    assert (Hw := H2). apply wf_map_inv in Hw as (Hkv & _ & Hwv).
    destruct (key_of_value_type t1 a Hka) as [z Hz]. rewrite Hz.
    simpl. apply IHt2; [apply get_or_zero_ok; auto | ].
    destruct (getter_sig t2) as [ps rs]. exact Hg.
  - (* struct *)
    match goal with Hf : Forall2 sval_ok svs fs |- _ =>
      destruct (struct_getter_ok fs svs Hf) as [ds Hds] end.
    rewrite Hds. simpl. eauto.
  - (* array fixo *)
    destruct a as [|i| | |]; eauto. destruct (fits_uint 256 i); eauto. simpl.
    destruct (i <? n); eauto. simpl. apply IHt; [apply get_or_zero_ok; auto; wfe|].
    destruct (getter_sig t) as [ps rs]. exact Hg.
  - (* array dinâmico *)
    destruct a as [|i| | |]; eauto. destruct (fits_uint 256 i); eauto. simpl.
    destruct (i <? n); eauto. simpl. apply IHt; [apply get_or_zero_ok; auto; wfe|].
    destruct (getter_sig t) as [ps rs]. exact Hg.
Qed.


Section Balances.
  Variable P : program.

  (** *** Saldos (ADR 0017) *)

  Definition wf_state (sg : state) : Prop := state_ok P sg /\ bal_ok sg.

  Lemma set_balance_get_neq : forall sg a n b,
    b <> a -> ZMap.get (set_balance sg a n) b = ZMap.get sg b.
  Proof.
    intros sg a n b Hne. unfold set_balance.
    destruct (ZMap.get sg a); apply ZMap.get_set_neq; auto.
  Qed.

  Lemma set_balance_get_eq : forall sg a n,
    ZMap.get (set_balance sg a n) a =
    Some (match ZMap.get sg a with
          | Some acc => mkAccount (acc_code acc) (acc_store acc) n
          | None => mkAccount None SMap.empty n
          end).
  Proof. intros. unfold set_balance. destruct (ZMap.get sg a); apply ZMap.get_set_eq. Qed.

  Lemma balance_of_set : forall sg a n b,
    balance_of (set_balance sg a n) b = if Z.eqb b a then n else balance_of sg b.
  Proof.
    intros. unfold balance_of at 1. destruct (Z.eqb_spec b a).
    - subst. rewrite set_balance_get_eq. destruct (ZMap.get sg a); reflexivity.
    - rewrite set_balance_get_neq by auto. reflexivity.
  Qed.

  Lemma set_balance_ok : forall sg a n,
    wf_state sg -> fits_uint 256 n = true -> wf_state (set_balance sg a n).
  Proof.
    intros sg a n [Hso Hbo] Hn. split.
    - intros b acc' cn Hb Hc. destruct (Z.eqb_spec b a).
      + subst. rewrite set_balance_get_eq in Hb. injection Hb as <-.
        destruct (ZMap.get sg a) as [acc|] eqn:Ea; simpl in Hc |- *; [exact (Hso a acc cn Ea Hc) | discriminate].
      + rewrite set_balance_get_neq in Hb by auto. eauto.
    - intros b acc' Hb. destruct (Z.eqb_spec b a).
      + subst. rewrite set_balance_get_eq in Hb. injection Hb as <-.
        destruct (ZMap.get sg a); exact Hn.
      + rewrite set_balance_get_neq in Hb by auto. eauto.
  Qed.

  Lemma set_balance_frame : forall F sg a n,
    frame_ok P F sg -> frame_ok P F (set_balance sg a n).
  Proof.
    intros F sg a n [acc [Ha [Hst Hc]]]. unfold frame_ok.
    destruct (Z.eqb_spec (fr_this F) a) as [e|e].
    - rewrite e in Ha |- *. rewrite set_balance_get_eq, Ha.
      eexists. split; [reflexivity|]. simpl. auto.
    - rewrite set_balance_get_neq by auto. exists acc. auto.
  Qed.

  Lemma transfer_ok : forall sg from to v,
    wf_state sg -> value_ok sg from to v = true -> wf_state (transfer sg from to v).
  Proof.
    intros sg from to v Hw Hv. unfold value_ok in Hv. repeat rewrite andb_true_iff in Hv.
    destruct Hv as [[Hv Hle] Hto]. apply fits_uint_spec in Hv, Hto. apply Z.leb_le in Hle.
    pose proof (balance_fits sg (proj2 Hw) from) as Hf. apply fits_uint_spec in Hf.
    unfold transfer. apply set_balance_ok.
    - apply set_balance_ok; [exact Hw|]. apply fits_uint_spec. lia.
    - apply fits_uint_spec. rewrite balance_of_set.
      destruct (Z.eqb_spec to from); [subst; lia | lia].
  Qed.

  Lemma transfer_frame : forall F sg from to v,
    frame_ok P F sg -> frame_ok P F (transfer sg from to v).
  Proof. intros. unfold transfer. now do 2 apply set_balance_frame. Qed.

  Lemma transfer_get_neq : forall sg from to v b,
    b <> from -> b <> to -> ZMap.get (transfer sg from to v) b = ZMap.get sg b.
  Proof. intros. unfold transfer. now rewrite !set_balance_get_neq. Qed.

  Lemma frame_wf_tx : forall a C from v st b,
    wt_contract P C -> valid_addr a = true -> valid_addr from = true -> fits_uint 256 v = true ->
    valid_block b = true -> frame_wf P (mkFrame a C from v st b).
  Proof.
    intros a C from v st b HC Ha Hf Hv Hb. split; [exact HC|].
    unfold valid_block in Hb. repeat rewrite andb_true_iff in Hb.
    destruct Hb as [[Ht Hn] Hr]. intros []; simpl; auto.
  Qed.

End Balances.

(** *** Chamada de baixo nível e [try] (ADR 0019) *)

Lemma low_bind_ok : forall P C h G rho kt G' b,
  lt_ok P C G kt G' -> env_ok C h G rho ->
  env_ok C h G (low_bind rho kt b) /\ env_ok C h G' (low_bind rho kt b) /\
  (forall x t, SMap.get G x = Some t -> SMap.get G' x = Some t).
Proof.
  intros P C h G rho [|x|x] G' b Hl He; simpl in Hl |- *.
  - subst G'. auto.
  - destruct Hl as [[Hx _] ->].
    assert (Hv : val_ok C h (VBool b) TBool) by (apply val_ok_vtype; reflexivity).
    destruct (env_ok_set_fresh C h G rho x TBool (VBool b) Hx Hv He) as [H1 H2].
    split; [exact H2|]. split; [exact H1|]. intros y t Hy. rewrite SMap.get_set_neq; auto.
    intro E; subst; congruence.
  - destruct Hl as [Hx ->].
    assert (Hv : val_ok C h (VBool b) TBool) by (apply val_ok_vtype; reflexivity).
    pose proof (env_ok_set_typed C h G rho x TBool (VBool b) Hx Hv He). auto.
Qed.

Lemma bind_opt_ok : forall C h rets rs us G rho,
  Forall2 (fun v t => val_ok C h v t) us rs ->
  NoDup (somes rets) -> (forall x, In x (somes rets) -> SMap.get G x = None) ->
  (rets = [] \/ List.length rets = List.length rs) ->
  env_ok C h G rho ->
  env_ok C h (tenv_opt G rets rs) (bind_opt rho rets us) /\
  (forall x t, SMap.get G x = Some t -> SMap.get (tenv_opt G rets rs) x = Some t).
Proof.
  intros C h rets. induction rets as [|o rets IH]; intros rs us G rho Hus Hnd Hfr Hl He.
  - simpl. auto.
  - destruct Hl as [Hl|Hl]; [discriminate|].
    destruct Hus as [|v t us' rs' Hv Hus']; [discriminate|].
    simpl in Hl. injection Hl as Hl.
    destruct o as [x|]; simpl.
    + simpl in Hnd. inversion Hnd as [|? ? Hnin Hnd']; subst.
      assert (Hx : SMap.get G x = None) by (apply Hfr; simpl; auto).
      destruct (env_ok_set_fresh C h G rho x t v Hx Hv He) as [He1 _].
      destruct (IH rs' us' (SMap.set G x t) (SMap.set rho x v) Hus' Hnd') as [A B].
      * intros y Hy. rewrite SMap.get_set_neq; [apply Hfr; simpl; auto|].
        intro E; subst; contradiction.
      * right; exact Hl.
      * exact He1.
      * split; [exact A|]. intros y ty Hy. apply B. rewrite SMap.get_set_neq; auto.
        intro E; subst; congruence.
    + destruct (IH rs' us' G rho Hus' Hnd) as [A B]; auto.
Qed.

(** Uma mensagem bem tipada dá dados de revert. *)
Lemma msg_data_ok : forall C h m vs,
  Forall2 (fun v t => val_ok C h v t) vs (msg_tys m) -> exists err, msg_data vs = Some err.
Proof.
  intros C h [em|] vs H; unfold msg_tys in H; simpl in H.
  - inversion H as [|v t vs' ts' Hv Hr]; subst. inversion Hr; subst.
    simpl in Hv. destruct v; try discriminate. simpl. eauto.
  - inversion H; subst. simpl. eauto.
Qed.

Lemma catch_sel_ok : forall P C k h G rho cerr cpanic call err rho1 b Ge mue Gp mup Ga mua,
  env_ok C h G rho -> pfresh P C G cerr -> pfresh P C G cpanic ->
  wt_stmts P C k (ebind G cerr) (pbody cerr) Ge mue ->
  wt_stmts P C k (pbind G cpanic) (pbody cpanic) Gp mup ->
  wt_stmts P C k G (opt_body call) Ga mua ->
  catch_sel cerr cpanic call rho err = Some (rho1, b) ->
  exists G0 G1 mu1, wt_stmts P C k G0 b G1 mu1 /\ env_ok C h G0 rho1 /\
    (forall x t, SMap.get G x = Some t -> SMap.get G0 x = Some t).
Proof.
  intros P C k h G rho cerr cpanic call err rho1 b Ge mue Gp mup Ga mua He Hpe Hpf He0 Hp0 Ha0 Hs.
  assert (Hall : forall b', call = Some b' -> b = b' -> rho1 = rho ->
                 exists G0 G1 mu1, wt_stmts P C k G0 b G1 mu1 /\ env_ok C h G0 rho1 /\
                   (forall x t, SMap.get G x = Some t -> SMap.get G0 x = Some t)).
  { intros b' -> -> ->. exists G, Ga, mua. simpl in Ha0. auto. }
  unfold catch_sel in Hs.
  destruct err as [|msg|n|sg ds]; destruct cerr as [[xe be]|]; destruct cpanic as [[x bp]|];
    try (destruct call as [ba|]; [|discriminate]; injection Hs as <- <-; eapply Hall; reflexivity).
  1, 2: injection Hs as <- <-; exists (ebind G (Some (xe, be))), Ge, mue; simpl in He0 |- *;
    destruct xe as [y|]; simpl in Hpe |- *; [|auto];
    destruct Hpe as [Hy _];
    assert (Hv : val_ok C h (VStr msg) TString) by (apply val_ok_vtype; reflexivity);
    destruct (env_ok_set_fresh C h G rho y _ _ Hy Hv He) as [A _];
    split; [exact He0|]; split; [exact A|]; intros z t Hz;
    destruct (String.eqb_spec z y); [subst; congruence | exact Hz].
  - injection Hs as <- <-. exists (pbind G (Some (x, bp))), Gp, mup. simpl in Hp0 |- *.
    destruct x as [y|]; simpl in Hpf |- *; [|auto].
    destruct Hpf as [Hy _].
    assert (Hv : val_ok C h (VInt (n mod 2 ^ 256)) (TUint 256)).
    { apply val_ok_vtype. simpl. apply fits_uint_spec. apply Z.mod_pos_bound. lia. }
    destruct (env_ok_set_fresh C h G rho y _ _ Hy Hv He) as [A _].
    split; [exact Hp0|]. split; [exact A|]. intros z t Hz.
    destruct (String.eqb_spec z y); [subst; congruence | exact Hz].
  - injection Hs as <- <-. exists (pbind G (Some (x, bp))), Gp, mup. simpl in Hp0 |- *.
    destruct x as [y|]; simpl in Hpf |- *; [|auto].
    destruct Hpf as [Hy _].
    assert (Hv : val_ok C h (VInt (n mod 2 ^ 256)) (TUint 256)).
    { apply val_ok_vtype. simpl. apply fits_uint_spec. apply Z.mod_pos_bound. lia. }
    destruct (env_ok_set_fresh C h G rho y _ _ Hy Hv He) as [A _].
    split; [exact Hp0|]. split; [exact A|]. intros z t Hz.
    destruct (String.eqb_spec z y); [subst; congruence | exact Hz].
Qed.

Section Safety.
  Variable P : program.
  Hypothesis HP : wt_program P.

  Definition res_ok (C : contract) (h : heap) (r : xres value) (t : ty) : Prop :=
    match r with XOk v => val_ok C h v t | XRev _ => True end.

  Definition out_ok (k : kctx) (o : outcome) : Prop :=
    k_loop k = false -> o <> OBrk /\ o <> OCont.

  (** Os retornos da função em execução: os de [κ] e, no corpo de um
      modificador, os que o [_] restaura (ADR 0016). No corpo de um
      modificador, [κ] não tem retornos, e [ys] são os da função. *)
  Definition rets_ok (k : kctx) (ys : list ident) (G : tenv) : Prop :=
    (k_rets k <> [] -> ys = map fst (k_rets k)) /\
    (forall y t, In (y, t) (k_rets k) -> SMap.get G y = Some t) /\
    (forall rs c, k_mod k = Some (rs, c) ->
       (rs <> [] -> ys = map fst rs) /\ (forall y t, In (y, t) rs -> SMap.get G y = Some t)).

  Definition safe_e (n : nat) : Prop :=
    forall F rho sg u G e t mu h0,
    frame_wf P F -> has_type (fr_contract F) u G e t mu -> env_ok (fr_contract F) h0 G rho ->
    hext h0 (ms_heap sg) -> minv P F sg ->
    match eval_e P n F rho sg e with
    | Ok (r, sg') =>
        res_ok (fr_contract F) (ms_heap sg') r t /\ minv P F sg' /\ hext (ms_heap sg) (ms_heap sg')
    | OutOfFuel => True
    | Stuck => False
    end.

  Definition safe_p (n : nat) : Prop :=
    forall F rho sg u G e t mu h0,
    frame_wf P F -> has_type (fr_contract F) u G e t mu -> is_place e = true ->
    env_ok (fr_contract F) h0 G rho -> hext h0 (ms_heap sg) -> minv P F sg ->
    match eval_p P n F rho sg e with
    | Ok (XOk l, sg') =>
        place_ok (fr_contract F) (ms_heap sg') G l t /\ minv P F sg' /\
        hext (ms_heap sg) (ms_heap sg')
    | Ok (XRev _, sg') => minv P F sg' /\ hext (ms_heap sg) (ms_heap sg')
    | OutOfFuel => True
    | Stuck => False
    end.

  Definition safe_l (n : nat) : Prop :=
    forall F rho sg u G es ts mu h0,
    frame_wf P F -> args_typed (fr_contract F) u G es ts mu ->
    env_ok (fr_contract F) h0 G rho -> hext h0 (ms_heap sg) -> minv P F sg ->
    match eval_l P n F rho sg es with
    | Ok (XOk vs, sg') =>
        Forall2 (fun v t => val_ok (fr_contract F) (ms_heap sg') v t) vs ts /\
        minv P F sg' /\ hext (ms_heap sg) (ms_heap sg')
    | Ok (XRev _, sg') => minv P F sg' /\ hext (ms_heap sg) (ms_heap sg')
    | OutOfFuel => True
    | Stuck => False
    end.

  Definition safe_c (n : nat) : Prop :=
    forall F sg f vs fd,
    frame_wf P F -> find_fun (c_funs (fr_contract F)) f = Some fd ->
    Forall2 (fun v t => val_ok (fr_contract F) (ms_heap sg) v t) vs (map snd (fd_params fd)) ->
    minv P F sg ->
    match call P n F sg f vs with
    | Ok (XOk rets, sg') =>
        Forall2 (fun v t => val_ok (fr_contract F) (ms_heap sg') v t) rets (map snd (fd_rets fd))
        /\ minv P F sg' /\ hext (ms_heap sg) (ms_heap sg')
    | Ok (XRev _, sg') => minv P F sg' /\ hext (ms_heap sg) (ms_heap sg')
    | OutOfFuel => True
    | Stuck => False
    end.

  Definition safe_s (n : nat) : Prop :=
    forall F ys rho sg k G s G' mu,
    frame_wf P F -> wt_stmt P (fr_contract F) k G s G' mu ->
    env_ok (fr_contract F) (ms_heap sg) G rho -> rets_ok k ys G -> minv P F sg ->
    match exec_s P n F ys rho sg s with
    | Ok (o, rho', sg') =>
        env_ok (fr_contract F) (ms_heap sg') G rho' /\
        (o = ONorm -> env_ok (fr_contract F) (ms_heap sg') G' rho') /\ out_ok k o /\
        minv P F sg' /\ hext (ms_heap sg) (ms_heap sg')
    | OutOfFuel => True
    | Stuck => False
    end.

  Definition safe_ss (n : nat) : Prop :=
    forall F ys rho sg k G ss G' mu,
    frame_wf P F -> wt_stmts P (fr_contract F) k G ss G' mu ->
    env_ok (fr_contract F) (ms_heap sg) G rho -> rets_ok k ys G -> minv P F sg ->
    match exec_ss P n F ys rho sg ss with
    | Ok (o, rho', sg') =>
        env_ok (fr_contract F) (ms_heap sg') G rho' /\
        (o = ONorm -> env_ok (fr_contract F) (ms_heap sg') G' rho') /\ out_ok k o /\
        minv P F sg' /\ hext (ms_heap sg) (ms_heap sg')
    | OutOfFuel => True
    | Stuck => False
    end.

  (** E-Ext: a lista avaliada, a chamada de mensagem e os retornos. *)
  Definition safe_x (n : nat) : Prop :=
    forall F rho sg u G e0 d f ps rs m ev args mu h0,
    frame_wf P F ->
    args_typed (fr_contract F) u G (e0 :: value_expr ev :: args) (TContract d :: TUint 256 :: ps) mu ->
    forallb decl0_ok rs = true ->
    env_ok (fr_contract F) h0 G rho -> hext h0 (ms_heap sg) -> minv P F sg ->
    match ext_c P n F rho sg e0 f ps rs m ev args with
    | Ok (COk us, sg') =>
        Forall2 (fun v t => val_ok (fr_contract F) (ms_heap sg') v t) us rs /\
        minv P F sg' /\ hext (ms_heap sg) (ms_heap sg')
    | Ok (CRev _, sg') | Ok (CFail _, sg') => minv P F sg' /\ hext (ms_heap sg) (ms_heap sg')
    | OutOfFuel => True
    | Stuck => False
    end.

  (** A chamada de mensagem: de um estado bem formado, com remetente, destino,
      valor e bloco válidos, o estado final é bem formado. *)
  Definition safe_m (n : nat) : Prop :=
    forall m st lg,
    wf_state P st -> valid_addr (m_from m) = true -> valid_addr (m_to m) = true ->
    fits_uint 256 (m_value m) = true -> valid_block (m_block m) = true ->
    match msg_c P n m st lg with
    | Ok (_, st', _) => wf_state P st'
    | OutOfFuel => True
    | Stuck => False
    end.

  Lemma contract_wt_s : forall c C, find_contract P c = Some C -> wt_contract P C.
  Proof.
    intros c C H. apply find_contract_in in H as [Hin _].
    destruct HP as [_ HF]. rewrite Forall_forall in HF. auto.
  Qed.

  Lemma frame_valid : forall F, frame_wf P F ->
    valid_addr (fr_this F) = true /\ valid_block (fr_block F) = true.
  Proof.
    intros F [_ Hv]. split.
    - exact (Hv EvThis).
    - unfold valid_block. pose proof (Hv EvTimestamp) as A. pose proof (Hv EvNumber) as B.
      pose proof (Hv EvPrevrandao) as Cc. simpl in A, B, Cc. now rewrite A, B, Cc.
  Qed.

  Lemma frame_fun_wt : forall F f fd,
    frame_wf P F -> find_fun (c_funs (fr_contract F)) f = Some fd ->
    wt_fun P (fr_contract F) fd.
  Proof.
    intros F f fd [[_ [_ [_ [Hf _]]]] _] H. apply find_fun_in in H as [Hin _].
    rewrite Forall_forall in Hf. auto.
  Qed.

  Lemma rets_ok_ext : forall k ys G G',
    (forall x t, SMap.get G x = Some t -> SMap.get G' x = Some t) ->
    rets_ok k ys G -> rets_ok k ys G'.
  Proof.
    intros k ys G G' Hext [Hys [Hr Hm]]. refine (conj Hys (conj (fun y t H => Hext _ _ (Hr y t H)) _)).
    intros rs c E. destruct (Hm rs c E) as [A B]. split; auto.
  Qed.

  Lemma out_catch : forall k k' o,
    out_ok k' o -> k_loop k' = false -> out_ok k (catch_ret o).
  Proof. intros k k' o H Hl _. destruct (H Hl). destruct o; simpl; split; congruence. Qed.

  Lemma fresh_params_ext : forall C G ps,
    Forall (fun p => fresh P C G (fst p)) ps ->
    forall x t, SMap.get G x = Some t -> SMap.get (tenv_of G ps) x = Some t.
  Proof.
    intros C G ps Hf x t Hx. rewrite tenv_of_notin; [exact Hx|]. intro Hin.
    apply in_map_iff in Hin as [[y ty] [Hy Hin]]. simpl in Hy. subst y.
    rewrite Forall_forall in Hf. destruct (Hf _ Hin) as [Hg _]. simpl in Hg. congruence.
  Qed.

  (** A origem de uma atribuição tem o tipo que o lugar avaliado aceita. *)
  Lemma assign_place : forall F rho sg n C u G lv t te kd mu l sg' v,
    frame_wf P F -> fr_contract F = C -> minv P F sg' ->
    lv_type C u G lv t kd mu -> assign_ok kd t te = true ->
    eval_p P n F rho sg lv = Ok (XOk l, sg') -> place_ok C (ms_heap sg') G l t ->
    val_ok C (ms_heap sg') v te -> src_place_ok l t te.
  Proof.
    intros F rho sg n C u G lv t te kd mu l sg' v Hwf HC Hi Hlv Ha Ep Hpo Hv. subst C.
    destruct l as [x|s ks|r i]; simpl.
    - apply eval_p_pvar in Ep. subst lv. inversion Hlv; subst.
      unfold assign_ok in Ha. now apply (reflect_iff _ _ (ty_eqb_spec _ _)) in Ha.
    - destruct kd.
      + destruct (lv_local _ _ _ _ _ _ _ Hlv eq_refl) as [x ->].
        destruct n; simpl in Ep; congruence.
      + exact Ha.
      + unfold assign_ok in Ha |- *. apply (reflect_iff _ _ (ty_eqb_spec _ _)) in Ha. subst te.
        destruct (lv_mem_kind _ _ _ _ _ _ Hlv) as [Hvt|Hm].
        * rewrite ty_eqb_refl. unfold copyable. now rewrite Hvt.
        * simpl in Hpo. pose proof (path_ty_wf P F s ks t Hwf Hpo) as Hw.
          destruct t; discriminate.
    - destruct kd.
      + destruct (lv_local _ _ _ _ _ _ _ Hlv eq_refl) as [x ->].
        destruct n; simpl in Ep; congruence.
      + unfold assign_ok in Ha. apply orb_true_iff in Ha as [Ha|Ha];
          apply andb_true_iff in Ha as [Heq _];
          apply (reflect_iff _ _ (ty_eqb_spec _ _)) in Heq; [exact Heq|].
        subst te. exfalso. destruct Hpo as [t1 [vs [_ [_ Hct]]]].
        pose proof (val_ok_mem_ok _ _ _ _ (proj2 Hi) Hv) as Hmo.
        apply mem_ok_inv in Hmo as (Hw & Hvt & _).
        destruct (comp_ty_kind _ _ _ Hct) as [Hk|Hk]; [congruence|].
        destruct t; discriminate.
      + unfold assign_ok in Ha. now apply (reflect_iff _ _ (ty_eqb_spec _ _)) in Ha.
  Qed.

  Ltac out_tac :=
    match goal with
    | H : forall o, o <> OBrk -> o <> OCont -> out_ok ?k o |- out_ok ?k _ =>
        apply H; discriminate
    end.

  Ltac env_hx :=
    match goal with
    | He : env_ok ?C ?h ?G ?rho |- env_ok ?C ?h' ?G ?rho =>
        apply (env_ok_hext C h h' G rho); [hx | exact He]
    end.

  Ltac fin0 :=
    refine (conj _ (conj _ (conj _ (conj _ _))));
    [ first [ assumption | env_hx | tauto | auto ]
    | first [ let H := fresh in intro H; discriminate H
            | intros _; first [assumption | env_hx | auto] ]
    | first [ out_tac | intro; congruence ]
    | first [ assumption | tauto ]
    | first [ assumption | hx ] ].

  (** Escritas em modo estático revertem sem dados (ADR 0018): os dois ramos. *)
  Ltac fin :=
    try (match goal with |- context [if fr_static ?F then _ else _] =>
           destruct (fr_static F); simpl end);
    fin0.

  (** Fecha os casos de revert de uma subexpressão: o heap ainda estende o
      inicial. *)
  Ltac rev_close :=
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    first [ split; [exact I | split; [assumption | hx]] | split; [assumption | hx] ].

  Lemma safety : forall n,
    safe_e n /\ safe_p n /\ safe_l n /\ safe_c n /\ safe_s n /\ safe_ss n /\
    safe_x n /\ safe_m n.
  Proof.
    induction n as [|n IH].
    { unfold safe_e, safe_p, safe_l, safe_c, safe_s, safe_ss, safe_x, safe_m.
      repeat split; intros; simpl; exact I. }
    destruct IH as (IHe & IHp & IHl & IHc & IHs & IHss & IHx & IHm).
    (* Avaliação de uma expressão-lugar a partir de [eval_p]. *)
    assert (Hplace : forall F rho sg u G e t mu h0,
      frame_wf P F -> has_type (fr_contract F) u G e t mu -> is_place e = true ->
      env_ok (fr_contract F) h0 G rho -> hext h0 (ms_heap sg) -> minv P F sg ->
      match (let! r := eval_p P n F rho sg e in
             match r with
             | (XOk l, sg') => opt! v := load F rho sg' l in Ok (XOk v, sg')
             | (XRev err, sg') => Ok (XRev err, sg')
             end) with
      | Ok (r, sg') =>
          res_ok (fr_contract F) (ms_heap sg') r t /\ minv P F sg' /\
          hext (ms_heap sg) (ms_heap sg')
      | OutOfFuel => True
      | Stuck => False
      end).
    { intros F rho sg u G e t mu h0 Hwf Ht Hp He Hx Hi.
      specialize (IHp F rho sg u G e t mu h0 Hwf Ht Hp He Hx Hi).
      destruct (eval_p P n F rho sg e) as [[[l|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
      destruct IHp as [Hpl [Hi1 Hx1]].
      destruct (load_ok P F rho sg1 G l t Hi1
                  (env_ok_hext _ h0 (ms_heap sg1) G rho (hext_trans _ _ _ Hx Hx1) He) Hpl)
        as [v [Hl Hv]].
      rewrite Hl. simpl. auto. }
    split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
    (* expressões *)
    - intros F rho sg u G e t mu h0 Hwf Ht He Hx Hi.
      destruct Ht as [t0 v Hw Hv|x t0 Hx0|s vd Hs|a
                     |op t0 tr e1 mu1 Hu Hw H1
                     |op t0 t2 tr e1 e2 mu1 mu2 Hb Hw Hw2 H1 H2
                     |t1 t2 e1 mu1 Hc Hw1 Hw2 H1
                     |m e1 e2 mu1 mu2 Hw Hl H1 H2
                     |e0 e1 e2 t0 mu0 mu1 mu2 Hw H0 H1 H2
                     |e1 e2 mu1 mu2 H1 H2|e1 e2 mu1 mu2 H1 H2|e1 e2 kt vt mu1 mu2 H1 H2
                     |e1 e2 t0 et mu1 mu2 Hel H1 H2|e1 i t0 ft mu1 Hft H1
                     |e1 t0 et mu1 Hel H1
                     |f args fd y t0 mu0 Hf Hx1 Hr Ha
                     |e1 t0 mu1 Hmo H1|s fs args mu1 Hmo Ha|et e1 mu1 Hmo H1
                     |e1 mu1 H1
                     |e0 d f ps rs m ev args t0 mu0 Ha Hps Hrs Hev Hrs1
                     |p ts args mu1 Hwk Ha]; simpl.
      + split; [now apply val_ok_vtype | split; [assumption | hx]].
      + apply (Hplace F rho sg u G (EVar x) t0 MPure h0); auto. now constructor.
      + apply (Hplace F rho sg u G (EState s) (vd_type vd) MView h0); auto. now constructor.
      + split; [apply val_ok_vtype; apply Hwf | split; [assumption | hx]].
      + (* T-Un *)
        specialize (IHe F rho sg u G e1 t0 mu1 h0 Hwf H1 He Hx Hi) as IH1.
        destruct (eval_e P n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH1 as [Hv1 [Hi1 Hx1]].
        apply val_ok_value_type in Hv1; [|now apply wf_vty_value].
        destruct (unop_safe op t0 tr (mode_of u) v1 Hu Hw Hv1) as [r [Hr Hrok]].
        rewrite Hr. simpl. split; [now apply res_vt_ok | split; [assumption | hx]].
      + (* T-Bin *)
        specialize (IHe F rho sg u G e1 t0 mu1 h0 Hwf H1 He Hx Hi) as IH1.
        destruct (eval_e P n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH1 as [Hv1 [Hi1 Hx1]].
        specialize (IHe F rho sg1 u G e2 t2 mu2 h0 Hwf H2 He ltac:(hx) Hi1) as IH2.
        destruct (eval_e P n F rho sg1 e2) as [[[v2|err] sg2]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH2 as [Hv2 [Hi2 Hx2]].
        apply val_ok_value_type in Hv1; [|now apply wf_vty_value].
        apply val_ok_value_type in Hv2; [|now apply wf_vty_value].
        destruct (binop_safe op t0 t2 tr (mode_of u) v1 v2 Hb Hw Hw2 Hv1 Hv2)
          as [r [Hr Hrok]].
        rewrite Hr. simpl. split; [now apply res_vt_ok | split; [assumption | hx]].
      + (* T-Conv *)
        specialize (IHe F rho sg u G e1 t1 mu1 h0 Hwf H1 He Hx Hi) as IH1.
        destruct (eval_e P n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH1 as [Hv1 [Hi1 Hx1]].
        apply val_ok_value_type in Hv1; [|now apply wf_vty_value].
        destruct (conv_safe t1 t2 v1 Hc Hw1 Hw2 Hv1) as [r [Hr Hrok]].
        rewrite Hr. simpl. split; [now apply res_vt_ok | split; [assumption | hx]].
      + (* T-IdxB *)
        specialize (IHe F rho sg u G e1 (TBytes m) mu1 h0 Hwf H1 He Hx Hi) as IH1.
        destruct (eval_e P n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH1 as [Hv1 [Hi1 Hx1]]. simpl in Hv1.
        destruct v1 as [|z| | |]; try discriminate. simpl.
        specialize (IHe F rho sg1 u G e2 (TUint 256) mu2 h0 Hwf H2 He ltac:(hx) Hi1) as IH2.
        destruct (eval_e P n F rho sg1 e2) as [[[v2|err] sg2]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH2 as [Hv2 [Hi2 Hx2]]. simpl in Hv2.
        destruct v2 as [|i| | |]; try discriminate. simpl.
        split; [apply res_vt_ok, byte_at_vt | split; [assumption | hx]].
      + (* T-Cond *)
        specialize (IHe F rho sg u G e0 TBool mu0 h0 Hwf H0 He Hx Hi) as IH0.
        destruct (eval_e P n F rho sg e0) as [[[v0|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH0 as [Hv0 [Hi1 Hx1]]. simpl in Hv0. apply vtype_bool in Hv0 as [[|] ->].
        * specialize (IHe F rho sg1 u G e1 t0 mu1 h0 Hwf H1 He ltac:(hx) Hi1) as IH2.
          destruct (eval_e P n F rho sg1 e1) as [[r sg2]| |]; auto.
          destruct IH2 as [Hv2 [Hi2 Hx2]]. split; [exact Hv2 | split; [assumption | hx]].
        * specialize (IHe F rho sg1 u G e2 t0 mu2 h0 Hwf H2 He ltac:(hx) Hi1) as IH2.
          destruct (eval_e P n F rho sg1 e2) as [[r sg2]| |]; auto.
          destruct IH2 as [Hv2 [Hi2 Hx2]]. split; [exact Hv2 | split; [assumption | hx]].
      + specialize (IHe F rho sg u G e1 TBool mu1 h0 Hwf H1 He Hx Hi) as IH1.
        destruct (eval_e P n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH1 as [Hv1 [Hi1 Hx1]]. simpl in Hv1.
        apply vtype_bool in Hv1 as [[|] ->]; simpl.
        * specialize (IHe F rho sg1 u G e2 TBool mu2 h0 Hwf H2 He ltac:(hx) Hi1) as IH2.
          destruct (eval_e P n F rho sg1 e2) as [[[v2|err] sg2]| |]; simpl in *; try tauto; try solve [rev_close].
          destruct IH2 as [Hv2 [Hi2 Hx2]]. simpl in Hv2. apply vtype_bool in Hv2 as [b ->].
          simpl. split; [reflexivity | split; [assumption | hx]].
        * simpl. split; [reflexivity | split; [assumption | hx]].
      + specialize (IHe F rho sg u G e1 TBool mu1 h0 Hwf H1 He Hx Hi) as IH1.
        destruct (eval_e P n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH1 as [Hv1 [Hi1 Hx1]]. simpl in Hv1.
        apply vtype_bool in Hv1 as [[|] ->]; simpl.
        * simpl. split; [reflexivity | split; [assumption | hx]].
        * specialize (IHe F rho sg1 u G e2 TBool mu2 h0 Hwf H2 He ltac:(hx) Hi1) as IH2.
          destruct (eval_e P n F rho sg1 e2) as [[[v2|err] sg2]| |]; simpl in *; try tauto; try solve [rev_close].
          destruct IH2 as [Hv2 [Hi2 Hx2]]. simpl in Hv2. apply vtype_bool in Hv2 as [b ->].
          simpl. split; [reflexivity | split; [assumption | hx]].
      + apply (Hplace F rho sg u G (EIndex e1 e2) vt (mut_join (mut_join mu1 mu2) MView) h0);
          auto. econstructor; eauto.
      + apply (Hplace F rho sg u G (EArrIdx e1 e2) et
                 (mut_join (mut_join mu1 mu2) (loc_mut t0)) h0); auto.
        eapply T_ArrIdx; eauto.
      + apply (Hplace F rho sg u G (EField e1 i) ft (mut_join mu1 (loc_mut t0)) h0); auto.
        eapply T_Field; eauto.
      + (* T-Length *)
        specialize (IHe F rho sg u G e1 t0 mu1 h0 Hwf H1 He Hx Hi) as IH1.
        destruct (eval_e P n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH1 as [Hv1 [Hi1 Hx1]].
        destruct (is_mem t0) eqn:Hmem.
        * destruct t0 as [| | | | | | | | | | | | |t1]; try discriminate.
          destruct (val_ok_mem_obj _ _ v1 t1 (proj2 Hi1) Hv1) as [r [vs [-> [Hg Ho]]]].
          simpl. unfold h_length. rewrite Hg. simpl.
          split; [exact (obj_len_ok _ _ _ _ _ Ho Hel) | split; [assumption | hx]].
        * assert (Hnv : is_value_type t0 = false)
            by (destruct t0; simpl in Hel; try discriminate; reflexivity).
          apply val_ok_ref in Hv1 as [s [ks [-> Hp]]]; auto. simpl.
          destruct (read_storage_ok P F (ms_st sg1) s ks t0 (proj1 (proj1 Hi1)) Hp)
            as [sv [Hrd Hsv]].
          rewrite Hrd. simpl.
          destruct (sv_length_ok sv t0 et Hsv Hel) as [len [Hl Hlen]]. rewrite Hl. simpl.
          split; [exact Hlen | split; [assumption | hx]].
      + (* T-Call *)
        specialize (IHl F rho sg u G args _ mu0 h0 Hwf Ha He Hx Hi) as IHa.
        destruct (eval_l P n F rho sg args) as [[[vs|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IHa as [Hvs [Hi1 Hx1']].
        specialize (IHc F sg1 f vs fd Hwf Hf Hvs Hi1) as IHf.
        destruct (call P n F sg1 f vs) as [[[rets|err] sg2]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IHf as [Hrets [Hi2 Hx2]]. rewrite Hr in Hrets. simpl in Hrets.
        inversion Hrets as [|v t' vs' ts' Hv Hnil]; subst. inversion Hnil; subst. simpl.
        split; [exact Hv|]. split; [exact Hi2 | hx].
      + (* T-ToMem: cópia de storage para memória *)
        specialize (IHe F rho sg u G e1 t0 mu1 h0 Hwf H1 He Hx Hi) as IH1.
        destruct (eval_e P n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH1 as [Hv1 [Hi1 Hx1]].
        apply mem_ok_inv in Hmo as (Hw & Hvt & Hmp).
        assert (Hmem : is_mem t0 = false) by (destruct t0; auto; discriminate).
        apply val_ok_ref in Hv1 as [s [ks [-> Hp]]]; auto. simpl.
        destruct (read_storage_ok P F (ms_st sg1) s ks t0 (proj1 (proj1 Hi1)) Hp)
          as [sv [Hrd Hsv]].
        rewrite Hrd. simpl.
        destruct (afford n (sv_cost t0 sv)); [|exact I].
        destruct (alloc_sv_ok t0 _ (ms_heap sg1) sv Hsv Hmp (proj2 Hi1))
          as [v [h' [Ha [Hh' [Hp' Hv]]]]].
        rewrite Ha. simpl. rewrite mem_of_ref in Hv by exact Hvt.
        split; [exact Hv|]. split; [split; [exact (proj1 Hi1) | exact Hh'] | hx].
      + (* T-Struct *)
        specialize (IHl F rho sg u G args _ mu1 h0 Hwf Ha He Hx Hi) as IHa.
        destruct (eval_l P n F rho sg args) as [[[vs|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IHa as [Hvs [Hi1 Hx1]].
        destruct (h_alloc (HObj (TStruct s fs) vs) (ms_heap sg1)) as [r h'] eqn:Ha'.
        assert (Hobj : obj_ok (fr_contract F) (ms_heap sg1) (TStruct s fs) vs).
        { split; [exact Hmo|]. simpl. now apply Forall2_map_r. }
        destruct (h_alloc_ok _ _ _ vs r h' (proj2 Hi1) Hobj Ha') as [Hh' [Hp' Hg']].
        simpl. split; [eauto|]. split; [split; [exact (proj1 Hi1) | exact Hh'] | hx].
      + (* T-New *)
        specialize (IHe F rho sg u G e1 (TUint 256) mu1 h0 Hwf H1 He Hx Hi) as IH1.
        destruct (eval_e P n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH1 as [Hv1 [Hi1 Hx1]]. simpl in Hv1.
        destruct v1 as [|k| | |]; try discriminate. simpl.
        apply mem_ok_inv in Hmo as (Hw & _ & Hmp). simpl in Hw, Hmp.
        destruct (alloc_ok k) eqn:Hok; simpl.
        * destruct (afford n (new_cost et k)); [|exact I].
          destruct (alloc_new et k (ms_heap sg1)) as [v h'] eqn:Ha.
          destruct (alloc_new_ok et k _ (ms_heap sg1) v h' Hw Hmp Hok (proj2 Hi1) Ha)
            as [Hh' [Hp' Hv]].
          split; [exact Hv|]. split; [split; [exact (proj1 Hi1) | exact Hh'] | hx].
        * split; [exact I|]. split; [exact Hi1 | exact Hx1].
      + (* T-Bal *)
        specialize (IHe F rho sg u G e1 TAddress mu1 h0 Hwf H1 He Hx Hi) as IH1.
        destruct (eval_e P n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH1 as [Hv1 [Hi1 Hx1]]. simpl in Hv1.
        destruct v1 as [|a| | |]; try discriminate.
        split; [|split; [exact Hi1 | exact Hx1]].
        change (fits_uint 256 (balance_of (ms_st sg1) a) = true).
        exact (balance_fits _ (proj2 (proj2 (proj1 Hi1))) a).
      + (* T-Ext *)
        specialize (IHx F rho sg u G e0 d f ps rs m ev args mu0 h0 Hwf Ha Hrs He Hx Hi) as IH1.
        destruct (ext_c P n F rho sg e0 f ps rs m ev args) as [[[us|err|err] sg1]| |];
          simpl in *; try tauto.
        all: try (destruct IH1 as [Hi1 Hx1]; split; [exact I | split; [exact Hi1 | hx]]).
        all: destruct IH1 as [Hus [Hi1 Hx1]]; subst rs;
          inversion Hus as [|v t' vs' ts' Hv Hnil]; subst; inversion Hnil; subst; simpl;
          split; [exact Hv | split; [exact Hi1 | hx]].
      + (* T-Keccak *)
        specialize (IHl F rho sg u G args _ mu1 h0 Hwf Ha He Hx Hi) as IHa.
        destruct (eval_l P n F rho sg args) as [[[vs|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IHa as [Hvs [Hi1 Hx1]].
        split; [exact (keccak_abi_vt p ts vs) | split; [exact Hi1 | exact Hx1]].
    (* lugares *)
    - intros F rho sg u G e t mu h0 Hwf Ht Hp He Hx Hi.
      destruct e; try discriminate; simpl.
      + inversion Ht; subst. split; [assumption|]. split; [assumption | apply hext_refl].
      + inversion Ht; subst. split; [|split; [assumption | apply hext_refl]].
        unfold place_ok, path_ty.
        match goal with H : find_var _ _ = Some _ |- _ => rewrite H end. reflexivity.
      + inversion Ht; subst.
        match goal with
        | H3 : has_type _ _ _ e1 (TMapping ?kt _) ?m1,
          H4 : has_type _ _ _ e2 ?kt ?m2 |- _ =>
            rename H3 into Hty1; rename H4 into Hty2; rename m1 into mu1; rename m2 into mu2
        end.
        specialize (IHe F rho sg u G e1 _ mu1 h0 Hwf Hty1 He Hx Hi) as IH1.
        destruct (eval_e P n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH1 as [Hv1 [Hi1 Hx1]]. simpl in Hv1. destruct Hv1 as [s [ks [-> Hpt]]].
        assert (Hwm : wf_ty (TMapping kt t) = true) by (eapply path_ty_wf; eauto).
        apply wf_map_inv in Hwm as (Hkv & _ & _).
        specialize (IHe F rho sg1 u G e2 kt mu2 h0 Hwf Hty2 He ltac:(hx) Hi1) as IH2.
        destruct (eval_e P n F rho sg1 e2) as [[[v2|err] sg2]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH2 as [Hv2 [Hi2 Hx2]]. apply val_ok_value_type in Hv2; auto.
        destruct (key_of_value_type kt v2 Hv2) as [z Hz]. rewrite Hz. simpl.
        split; [|split; [assumption | hx]]. unfold path_ty in Hpt |- *.
        destruct (find_var (c_vars (fr_contract F)) s); [|discriminate].
        rewrite path_ty_from_app, Hpt. reflexivity.
      + (* L-IdxS e L-IdxM *)
        inversion Ht; subst.
        match goal with
        | Hel : elem_ty ?t1 = Some t, H3 : has_type _ _ _ e1 ?t1 ?m1,
          H4 : has_type _ _ _ e2 (TUint 256) ?m2 |- _ =>
            rename Hel into Hel'; rename H3 into Hty1; rename H4 into Hty2;
            rename m1 into mu1; rename m2 into mu2; rename t1 into ta
        end.
        specialize (IHe F rho sg u G e1 _ mu1 h0 Hwf Hty1 He Hx Hi) as IH1.
        destruct (eval_e P n F rho sg e1) as [[[v1|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH1 as [Hv1 [Hi1 Hx1]].
        destruct (is_mem ta) eqn:Hmem.
        * (* memória *)
          destruct ta as [| | | | | | | | | | | | |t1]; try discriminate.
          destruct (val_ok_mem_obj _ _ v1 t1 (proj2 Hi1) Hv1) as [r [vs [-> [Hg Ho]]]].
          simpl.
          specialize (IHe F rho sg1 u G e2 (TUint 256) mu2 h0 Hwf Hty2 He ltac:(hx) Hi1) as IH2.
          destruct (eval_e P n F rho sg1 e2) as [[[v2|err] sg2]| |]; simpl in *; try tauto; try solve [rev_close].
          destruct IH2 as [Hv2 [Hi2 Hx2]]. simpl in Hv2.
             destruct v2 as [|i| | |]; try discriminate. simpl.
             destruct (Hx2 r t1 vs Hg) as [vs2 Hg2].
             unfold h_length. rewrite Hg2. simpl.
             destruct ((0 <=? i) && (i <? Z.of_nat (length vs2))) eqn:Hb;
               [|split; [assumption | hx]].
             apply andb_true_iff in Hb as [Hb1 Hb2]. rewrite Z.leb_le in Hb1.
             rewrite Z.ltb_lt in Hb2.
             split; [|split; [assumption | hx]].
             exists t1, vs2. split; [exact Hg2|]. split; [lia|].
             destruct t1; simpl in Hel'; try discriminate; injection Hel' as <-; reflexivity.
        * assert (Hnv : is_value_type ta = false)
            by (destruct ta; simpl in Hel'; try discriminate; reflexivity).
          apply val_ok_ref in Hv1 as [s [ks [-> Hpt]]]; auto. simpl.
          specialize (IHe F rho sg1 u G e2 (TUint 256) mu2 h0 Hwf Hty2 He ltac:(hx) Hi1) as IH2.
          destruct (eval_e P n F rho sg1 e2) as [[[v2|err] sg2]| |]; simpl in *; try tauto; try solve [rev_close].
          destruct IH2 as [Hv2 [Hi2 Hx2]]. simpl in Hv2.
             destruct v2 as [|i| | |]; try discriminate. simpl.
             destruct (read_storage_ok P F (ms_st sg2) s ks ta (proj1 (proj1 Hi2)) Hpt)
               as [sv [Hrd Hsv]].
             rewrite Hrd. simpl.
             destruct (sv_length_ok sv ta t Hsv Hel') as [len [Hl _]]. rewrite Hl. simpl.
             destruct ((0 <=? i) && (i <? len)); [|split; [assumption | hx]].
             split; [|split; [assumption | hx]]. unfold place_ok, path_ty in Hpt |- *.
             destruct (find_var (c_vars (fr_contract F)) s); [|discriminate].
             rewrite path_ty_from_app, Hpt. destruct ta; simpl in Hel'; try discriminate;
               injection Hel' as <-; reflexivity.
      + (* L-CampoS e L-CampoM *)
        inversion Ht; subst.
        match goal with
        | Hn : field_ty ?t1 _ = Some t, H3 : has_type _ _ _ e ?t1 ?m1 |- _ =>
            rename Hn into Hn'; rename H3 into Hty1; rename m1 into mu1; rename t1 into ta
        end.
        specialize (IHe F rho sg u G e _ mu1 h0 Hwf Hty1 He Hx Hi) as IH1.
        destruct (eval_e P n F rho sg e) as [[[v1|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH1 as [Hv1 [Hi1 Hx1]].
        destruct (is_mem ta) eqn:Hmem.
        * destruct ta as [| | | | | | | | | | | | |t1]; try discriminate.
          destruct (val_ok_mem_obj _ _ v1 t1 (proj2 Hi1) Hv1) as [r [vs [-> [Hg [Hmo Ho]]]]].
          simpl. split; [|split; assumption].
          destruct t1 as [| | | | | | | | | |s0 fs| | | ]; simpl in Hn'; try discriminate.
          destruct (nth_error fs i) as [ft|] eqn:Ef; simpl in Hn'; [|discriminate].
          injection Hn' as <-. exists (TStruct s0 fs), vs. split; [exact Hg|].
          pose proof (Forall2_length Ho) as Hlen.
          assert (Hi' : (i < length fs)%nat) by (apply nth_error_Some; congruence).
          split; [lia|]. simpl. rewrite Nat2Z.id, Ef. reflexivity.
        * assert (Hnv : is_value_type ta = false)
            by (destruct ta; simpl in Hn'; try discriminate; reflexivity).
          apply val_ok_ref in Hv1 as [sv0 [ks [-> Hpt]]]; auto. simpl.
          split; [|split; assumption]. unfold place_ok, path_ty in Hpt |- *.
          destruct (find_var (c_vars (fr_contract F)) sv0); [|discriminate].
          rewrite path_ty_from_app, Hpt.
          destruct ta; simpl in Hn'; try discriminate. exact Hn'.
    (* listas *)
    - intros F rho sg u G es ts mu h0 Hwf Ha He Hx Hi.
      destruct Ha as [|e es t ts mu1 mu2 H1 H2]; simpl.
      + auto.
      + specialize (IHe F rho sg u G e t mu1 h0 Hwf H1 He Hx Hi) as IH1.
        destruct (eval_e P n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH1 as [Hv [Hi1 Hx1]].
        specialize (IHl F rho sg1 u G es ts mu2 h0 Hwf H2 He ltac:(hx) Hi1) as IH2.
        destruct (eval_l P n F rho sg1 es) as [[[vs|err] sg2]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH2 as [Hvs [Hi2 Hx2]]. split; [|split; [assumption | hx]].
        constructor; [eapply val_ok_hext; eauto | exact Hvs].
    (* chamadas internas *)
    - intros F sg f vs fd Hwf Hf Hvs Hi. simpl. rewrite Hf.
      destruct (frame_fun_wt F f fd Hwf Hf) as [Hn [Hpt [Hrt [Hval [G' [mu [Hb Hm]]]]]]].
      destruct (afford n (rets_cost (fd_rets fd))); [|exact I].
      assert (Hrt' : Forall (fun p => decl0_ok (snd p) = true) (fd_rets fd)).
      { rewrite Forall_forall in Hrt |- *. intros p Hp. eapply ret_ty_decl0. apply Hrt, Hp. }
      destruct (init_locals_ok P (fr_contract F) (fd_params fd) (fd_rets fd) vs (ms_heap sg)
                  Hn Hrt' Hvs (proj2 Hi)) as [rho0 [h1 [Hinit [He0 [Hh1 Hp1]]]]].
      rewrite Hinit.
      assert (Hrets : rets_ok (mkK (fd_rets fd) false false false None) (map fst (fd_rets fd))
                        (tenv_of SMap.empty (fd_params fd ++ fd_rets fd))).
      { split; [intros _; reflexivity|]. split; [|intros ? ? Hmd; discriminate Hmd].
        intros y t Hin. simpl in Hin.
        apply tenv_of_in.
        - destruct Hn as [Hn _]. exact Hn.
        - apply in_or_app. auto. }
      assert (Hi0 : minv P F (mkMS h1 (ms_st sg) (ms_log sg))) by (split; [exact (proj1 Hi) | exact Hh1]).
      specialize (IHs F (map fst (fd_rets fd)) rho0 (mkMS h1 (ms_st sg) (ms_log sg))
                    (mkK (fd_rets fd) false false false None) _
                    (SBlock (fd_body fd)) _ mu Hwf (W_Block _ _ _ _ _ _ _ Hb) He0 Hrets Hi0)
        as IHb.
      destruct (exec_s P n F (map fst (fd_rets fd)) rho0 (mkMS h1 (ms_st sg) (ms_log sg)) (SBlock (fd_body fd)))
        as [[[o rhof] sg']| |]; auto.
      destruct IHb as [Hef [_ [Hout [Hi' Hx']]]]. simpl in Hx'.
      assert (Hx'' : hext (ms_heap sg) (ms_heap sg'))
        by (eapply hext_trans; [apply hpres_hext; exact Hp1 | exact Hx']).
      destruct o; simpl; auto.
      + destruct (get_rets_ok _ _ (fd_rets fd) _ rhof Hef (proj1 (proj2 Hrets))) as [vals [Hg Hv]].
        rewrite Hg. simpl. auto.
      + destruct (Hout eq_refl); congruence.
      + destruct (Hout eq_refl); congruence.
      + destruct (get_rets_ok _ _ (fd_rets fd) _ rhof Hef (proj1 (proj2 Hrets))) as [vals [Hg Hv]].
        rewrite Hg. simpl. auto.
    (* comandos *)
    - intros F ys rho sg k G s G' mu Hwf Hs He Hr Hi.
      assert (Hnb : forall o, o <> OBrk -> o <> OCont -> out_ok k o) by (intros; split; auto).
      destruct Hs as [k G t x Hfr Hw|k G t x e mu0 Hfr Hw Ht Heff
                     |k G lv e t te kd mu1 mu2 Hlv Hvt Ht Heff Hsim
                     |k G f args xs fd mu0 Hf Hx Ha Hg Heff Hxl Hxn Hxf
                     |k G ss G1 mu0 Hss|k G ss G1 mu0 Hu Hss
                     |k G e s1 s2 mu0 G1 mu1 G2 mu2 Ht Heff Hd1 Hd2 H1 H2
                     |k G e s1 mu0 G1 mu1 Ht Heff Hd H1
                     |k G Hl|k G Hl|k G|k G y t e mu0 Hk Ht Heff
                     |k G e m mu1 mu2 Ht Ha Hg Heff|k G m mu0 Ha Heff|k G e mu0 Ht Heff
                     |k G lv t kd mu0 Hlv Hdk Hnm|k G lv et kd mu0 Hlv
                     |k G lv et te kd mu0 e mu' Hlv Hcp Ht Heff Hsim|k G lv et kd mu0 Hlv
                     |k G ev args ed mu0 Hf Ha Hg Heff Hix|k G er args ed mu0 Hf Ha Hg Heff
                     |k G e er args ed mu1 mu2 Ht Hf Ha Hg Heff
                     |k G ps args body mu1 G1 mu2 Hnd Hfr Hwl Ha Hg Heff Hb
                     |k G ss rs c G1 mu0 Hm Hl Hu Hss
                     |k G e0 d f ps rs m ev args xs mu0 Ha Hps Hrs Hev Heff Hxl Hxn Hxf
                     |k G kt ea ev mu0 G2 Ha Hg Heff Hlt
                     |k G e0 d f ps rs m ev args rets body cerr cpanic call mu0 G1 mu1 Ge mue Gp mup
                      Ga mua Ha Hps Hrs Hev Heff Hrl Hnd Hfr Hb Hpe Hce Hpf Hcp Hca Hcl
                     |k G op t0 m lv e tl te kd mu1 mu2 Hlv Hvt Ht Heff Hsim]; simpl.
      + (* S-Decl0 *)
        destruct Hfr as [Hx _].
        destruct (afford n (local_cost t)); [|exact I].
        destruct (local_zero t (ms_heap sg)) as [v h'] eqn:Hz.
        destruct (local_zero_ok t _ (ms_heap sg) v h' Hw (proj2 Hi) Hz) as [Hh' [Hp' Hv]].
        pose proof (env_ok_hext _ _ _ _ _ (hpres_hext _ _ Hp') He) as He'.
        destruct (env_ok_set_fresh _ _ G rho x t v Hx Hv He') as [He1 He2].
        assert (Hi' : minv P F (mkMS h' (ms_st sg) (ms_log sg))) by (split; [exact (proj1 Hi) | exact Hh']).
        assert (Hx' : hext (ms_heap sg) (ms_heap (mkMS h' (ms_st sg) (ms_log sg))))
          by (apply hpres_hext; exact Hp').
        fin.
      + (* S-Decl *)
        destruct Hfr as [Hx _].
        specialize (IHe F rho sg _ G e t mu0 (ms_heap sg) Hwf Ht He (hext_refl _) Hi) as IH1.
        destruct (eval_e P n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        * destruct IH1 as [Hv [Hi1 Hx1]].
          pose proof (env_ok_hext _ _ _ _ _ Hx1 He) as He'.
          destruct (env_ok_set_fresh _ _ G rho x t v Hx Hv He') as [He1 He2].
          fin.
        * destruct IH1 as [_ [Hi1 Hx1]]. fin.
      + (* S-Atr *)
        specialize (IHe F rho sg _ G e te mu2 (ms_heap sg) Hwf Ht He (hext_refl _) Hi) as IH1.
        destruct (eval_e P n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        * destruct IH1 as [Hv [Hi1 Hx1]].
          destruct (lv_has_type _ _ _ _ _ _ _ Hlv) as [Hpl [mu' Hlt]].
          specialize (IHp F rho sg1 _ G lv t mu' (ms_heap sg) Hwf Hlt Hpl He Hx1 Hi1) as IH2.
          destruct (eval_p P n F rho sg1 lv) as [[[l|err] sg2]| |] eqn:Ep; simpl in *; try tauto; try solve [rev_close].
          -- destruct IH2 as [Hpo [Hi2 Hx2]].
             pose proof (val_ok_hext _ _ _ _ _ Hx2 Hv) as Hv2.
             pose proof (assign_place F rho sg1 n _ _ G lv t te kd mu1 l sg2 v Hwf eq_refl Hi2
                           Hlv Hvt Ep Hpo Hv2) as Hcp.
             destruct (store_place_ok P F rho sg2 G l t te v Hwf Hi2
                         (env_ok_hext _ (ms_heap sg) (ms_heap sg2) G rho
                            (hext_trans _ _ _ Hx1 Hx2) He) Hpo Hv2 Hcp)
               as [rho' [sg3 [Hst [He' [Hi3 Hx3]]]]].
             rewrite Hst. destruct (static_block F l); fin.
          -- destruct IH2 as [Hi2 Hx2]. fin.
        * destruct IH1 as [_ [Hi1 Hx1]]. fin.
      + (* S-Call *)
        specialize (IHl F rho sg _ G args _ mu0 (ms_heap sg) Hwf Ha He (hext_refl _) Hi) as IHa.
        destruct (eval_l P n F rho sg args) as [[[vs|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        * destruct IHa as [Hvs [Hi1 Hx1]].
          specialize (IHc F sg1 f vs fd Hwf Hf Hvs Hi1) as IHf.
          destruct (call P n F sg1 f vs) as [[[rets|err] sg2]| |]; simpl in *; try tauto; try solve [rev_close].
          -- destruct IHf as [Hrv [Hi2 Hx2]].
             pose proof (env_ok_hext _ _ _ _ _ (hext_trans _ _ _ Hx1 Hx2) He) as He2.
             assert (Hfr' : forall x, In x (somes xs) -> SMap.get G x = None).
             { intros x Hin. rewrite Forall_forall in Hxf. apply (Hxf x Hin). }
             destruct (bind_opt_ok _ _ xs _ rets G rho Hrv Hxn Hfr'
                         ltac:(rewrite length_map; exact Hxl) He2) as [He3 Hext].
             refine (conj (env_ok_mono _ _ _ _ _ Hext He3) (conj (fun _ => He3)
                       (conj _ (conj Hi2 (hext_trans _ _ _ Hx1 Hx2))))); out_tac.
          -- destruct IHf as [Hi2 Hx2]. fin.
        * destruct IHa as [Hi1 Hx1]. fin.
      + specialize (IHss F ys rho sg k G ss G1 mu0 Hwf Hss He Hr Hi) as IHb.
        destruct (exec_ss P n F ys rho sg ss) as [[[o rho'] sg']| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IHb as [He' [_ [Ho [Hi' Hx']]]].
        pose proof (env_ok_restrict _ _ G rho rho' (env_ok_hext _ _ _ _ _ Hx' He) He').
        refine (conj _ (conj _ (conj Ho (conj Hi' Hx')))); auto.
      + assert (Hr' : rets_ok (set_unck k) ys G) by exact Hr.
        specialize (IHss F ys rho sg (set_unck k) G ss G1 mu0 Hwf Hss He Hr' Hi) as IHb.
        destruct (exec_ss P n F ys rho sg ss) as [[[o rho'] sg']| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IHb as [He' [_ [Ho [Hi' Hx']]]].
        pose proof (env_ok_restrict _ _ G rho rho' (env_ok_hext _ _ _ _ _ Hx' He) He').
        refine (conj _ (conj _ (conj Ho (conj Hi' Hx')))); auto.
      + specialize (IHe F rho sg _ G e TBool mu0 (ms_heap sg) Hwf Ht He (hext_refl _) Hi) as IH1.
        destruct (eval_e P n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        * destruct IH1 as [Hv [Hi1 Hx1]]. apply vtype_bool in Hv as [b ->]. simpl.
          pose proof (env_ok_hext _ _ _ _ _ Hx1 He) as He1.
          destruct b.
          -- specialize (IHs F ys rho sg1 k G s1 G1 mu1 Hwf H1 He1 Hr Hi1) as IHb.
             destruct (exec_s P n F ys rho sg1 s1) as [[[o rho'] sg']| |]; try tauto.
             destruct IHb as [Ha [_ [Hc [Hd Hx2]]]].
             refine (conj Ha (conj (fun _ => Ha) (conj Hc (conj Hd _)))). hx.
          -- specialize (IHs F ys rho sg1 k G s2 G2 mu2 Hwf H2 He1 Hr Hi1) as IHb.
             destruct (exec_s P n F ys rho sg1 s2) as [[[o rho'] sg']| |]; try tauto.
             destruct IHb as [Ha [_ [Hc [Hd Hx2]]]].
             refine (conj Ha (conj (fun _ => Ha) (conj Hc (conj Hd _)))). hx.
        * destruct IH1 as [_ [Hi1 Hx1]]. fin.
      + specialize (IHe F rho sg _ G e TBool mu0 (ms_heap sg) Hwf Ht He (hext_refl _) Hi) as IH1.
        destruct (eval_e P n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        * destruct IH1 as [Hv [Hi1 Hx1]]. apply vtype_bool in Hv as [b ->]. simpl.
          pose proof (env_ok_hext _ _ _ _ _ Hx1 He) as He1.
          destruct b.
          -- assert (Hr' : rets_ok (set_loop k) ys G) by exact Hr.
             specialize (IHs F ys rho sg1 (set_loop k) G s1 G1 mu1 Hwf H1 He1 Hr' Hi1) as IHb.
             destruct (exec_s P n F ys rho sg1 s1) as [[[o rho1] sg2]| |]; try tauto.
             destruct IHb as [He2 [_ [_ [Hi2 Hx2]]]].
             destruct (loop_exit o) as [o'|] eqn:Hlx.
             ++ refine (conj He2 (conj (fun _ => He2) (conj _ (conj Hi2 _)))); [|hx].
                intros _. destruct o; simpl in Hlx; try discriminate;
                  injection Hlx as <-; split; discriminate.
             ++ assert (Hw : wt_stmt P (fr_contract F) k G (SWhile e s1) G (mut_join mu0 mu1))
                  by (econstructor; eauto).
                specialize (IHs F ys rho1 sg2 k G (SWhile e s1) G _ Hwf Hw He2 Hr Hi2) as IHw.
                destruct (exec_s P n F ys rho1 sg2 (SWhile e s1)) as [[[o2 rho3] sg3]| |]; try tauto.
                destruct IHw as [Ha [Hb [Hc [Hd' Hx3]]]].
                refine (conj Ha (conj Hb (conj Hc (conj Hd' _)))). hx.
          -- fin.
        * destruct IH1 as [_ [Hi1 Hx1]]. fin.
      + fin.
      + fin.
      + fin.
      + specialize (IHe F rho sg _ G e t mu0 (ms_heap sg) Hwf Ht He (hext_refl _) Hi) as IH1.
        destruct (eval_e P n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        * destruct IH1 as [Hv [Hi1 Hx1]]. destruct Hr as [Hys [Hrin _]].
          rewrite Hk in Hys. simpl in Hys. rewrite (Hys ltac:(discriminate)). 
          assert (Hy : SMap.get G y = Some t) by (apply Hrin; rewrite Hk; simpl; auto).
          pose proof (env_ok_set_typed _ _ G rho y t v Hy Hv (env_ok_hext _ _ _ _ _ Hx1 He)).
          fin.
        * destruct IH1 as [_ [Hi1 Hx1]]. fin.
      + (* S-Req *)
        specialize (IHe F rho sg _ G e TBool mu1 (ms_heap sg) Hwf Ht He (hext_refl _) Hi) as IH1.
        destruct (eval_e P n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        * destruct IH1 as [Hv [Hi1 Hx1]]. apply vtype_bool in Hv as [b ->]. simpl.
          specialize (IHl F rho sg1 _ G (msg_args m) _ mu2 (ms_heap sg) Hwf Ha He Hx1 Hi1) as IHa.
          destruct (eval_l P n F rho sg1 (msg_args m)) as [[[vs|err] sg2]| |]; simpl in *; try tauto;
            try solve [rev_close].
          -- destruct IHa as [Hvs [Hi2 Hx2]].
             destruct (msg_data_ok _ _ m vs Hvs) as [err Hmd]. rewrite Hmd. simpl. destruct b; fin.
          -- destruct IHa as [Hi2 Hx2]. fin.
        * destruct IH1 as [_ [Hi1 Hx1]]. fin.
      + (* S-Rev *)
        specialize (IHl F rho sg _ G (msg_args m) _ mu0 (ms_heap sg) Hwf Ha He (hext_refl _) Hi) as IHa.
        destruct (eval_l P n F rho sg (msg_args m)) as [[[vs|err] sg1]| |]; simpl in *; try tauto;
          try solve [rev_close].
        * destruct IHa as [Hvs [Hi1 Hx1]].
          destruct (msg_data_ok _ _ m vs Hvs) as [err Hmd]. rewrite Hmd. simpl. fin.
        * destruct IHa as [Hi1 Hx1]. fin.
      + specialize (IHe F rho sg _ G e TBool mu0 (ms_heap sg) Hwf Ht He (hext_refl _) Hi) as IH1.
        destruct (eval_e P n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        * destruct IH1 as [Hv [Hi1 Hx1]]. apply vtype_bool in Hv as [[|] ->]; simpl;
            fin.
        * destruct IH1 as [_ [Hi1 Hx1]]. fin.
      + (* S-Del *)
        destruct (lv_has_type _ _ _ _ _ _ _ Hlv) as [Hpl [mu' Hlt]].
        specialize (IHp F rho sg _ G lv t mu' (ms_heap sg) Hwf Hlt Hpl He (hext_refl _) Hi) as IH1.
        destruct (eval_p P n F rho sg lv) as [[[l|err] sg1]| |] eqn:Ep; simpl in *; try tauto; try solve [rev_close].
        * destruct IH1 as [Hpo [Hi1 Hx1]].
          assert (Hvt : match l with
                        | PVar _ => is_value_type t = true \/ is_mem t = true
                        | _ => True end).
          { destruct l as [x0|s0 ks0|r0 i0]; try exact I.
            apply eval_p_pvar in Ep. subst lv. inversion Hlv; subst.
            simpl in Hdk. apply orb_true_iff in Hdk. exact Hdk. }
          destruct (static_block F l); [fin|].
          destruct (afford n (delete_cost rho sg1 l)); [|exact I].
          destruct (delete_ok P F rho sg1 G l t Hi1 (env_ok_hext _ _ _ _ _ Hx1 He) Hpo Hvt)
            as [rho' [sg2 [Hd [He' [Hi2 Hx2]]]]].
          rewrite Hd. fin.
        * destruct IH1 as [Hi1 Hx1]. fin.
      + (* S-Push sem valor *)
        destruct (lv_has_type _ _ _ _ _ _ _ Hlv) as [Hpl [mu' Hlt]].
        specialize (IHe F rho sg _ G lv _ mu' (ms_heap sg) Hwf Hlt He (hext_refl _) Hi) as IH1.
        destruct (eval_e P n F rho sg lv) as [[[v|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        * destruct IH1 as [Hv [Hi1 Hx1]]. simpl in Hv. destruct Hv as [s0 [ks [-> Hpt]]]. simpl.
          destruct (read_storage_ok P F (ms_st sg1) s0 ks _ (proj1 (proj1 Hi1)) Hpt)
            as [sv [Hrd Hsv]].
          rewrite Hrd. simpl.
          destruct (push_sv_ok et sv None Hsv I) as [r [Hpu Hr2]]. rewrite Hpu.
          destruct r as [sv'|]; [|fin].
          destruct (update_storage_ok P F (ms_st sg1) s0 ks _ (fun _ => Some sv') (proj1 Hi1) Hpt)
            as [st2 [Hu Hi2]]; [intros; eauto|].
          rewrite Hu. simpl.
          assert (Hi2' : minv P F (mkMS (ms_heap sg1) st2 (ms_log sg1))) by (split; [exact Hi2 | exact (proj2 Hi1)]).
          fin.
        * destruct IH1 as [_ [Hi1 Hx1]]. fin.
      + (* S-Push *)
        destruct (lv_has_type _ _ _ _ _ _ _ Hlv) as [Hpl [mu1 Hlt]].
        specialize (IHe F rho sg _ G lv _ mu1 (ms_heap sg) Hwf Hlt He (hext_refl _) Hi) as IH1.
        destruct (eval_e P n F rho sg lv) as [[[v|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        * destruct IH1 as [Hv [Hi1 Hx1]]. simpl in Hv. destruct Hv as [s0 [ks [-> Hpt]]]. simpl.
          specialize (IHe F rho sg1 _ G e te mu' (ms_heap sg) Hwf Ht He Hx1 Hi1) as IH2.
          destruct (eval_e P n F rho sg1 e) as [[[v2|err] sg2]| |]; simpl in *; try tauto; try solve [rev_close].
          -- destruct IH2 as [Hv2 [Hi2 Hx2]].
             assert (Hwe : wf_ty et = true).
             { pose proof (path_ty_wf P F s0 ks _ Hwf Hpt) as Hw. exact Hw. }
             assert (Hte : te = et \/ te = TMem et).
             { unfold assign_ok in Hcp. apply orb_true_iff in Hcp as [Hc|Hc];
                 apply andb_true_iff in Hc as [Heq _];
                 apply (reflect_iff _ _ (ty_eqb_spec _ _)) in Heq; auto. }
             destruct (src_sval_ok P F sg2 v2 et te Hi2 Hwe Hte Hv2) as [y [Hsrc Hy]].
             rewrite Hsrc. simpl.
             destruct (read_storage_ok P F (ms_st sg2) s0 ks _ (proj1 (proj1 Hi2)) Hpt)
               as [sv [Hrd Hsv]].
             rewrite Hrd. simpl.
             destruct (push_sv_ok et sv (Some y) Hsv Hy) as [r [Hpu Hr2]]. rewrite Hpu.
             destruct r as [sv'|]; [|fin].
             destruct (update_storage_ok P F (ms_st sg2) s0 ks _ (fun _ => Some sv') (proj1 Hi2) Hpt)
               as [st3 [Hu Hi3]]; [intros; eauto|].
             rewrite Hu. simpl.
             assert (Hi3' : minv P F (mkMS (ms_heap sg2) st3 (ms_log sg2)))
               by (split; [exact Hi3 | exact (proj2 Hi2)]).
             fin.
          -- destruct IH2 as [_ [Hi2 Hx2]]. fin.
        * destruct IH1 as [_ [Hi1 Hx1]]. fin.
      + (* S-Pop *)
        destruct (lv_has_type _ _ _ _ _ _ _ Hlv) as [Hpl [mu' Hlt]].
        specialize (IHe F rho sg _ G lv _ mu' (ms_heap sg) Hwf Hlt He (hext_refl _) Hi) as IH1.
        destruct (eval_e P n F rho sg lv) as [[[v|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        * destruct IH1 as [Hv [Hi1 Hx1]]. simpl in Hv. destruct Hv as [s0 [ks [-> Hpt]]]. simpl.
          destruct (read_storage_ok P F (ms_st sg1) s0 ks _ (proj1 (proj1 Hi1)) Hpt)
            as [sv [Hrd Hsv]].
          rewrite Hrd. simpl.
          destruct (pop_sv_ok et sv Hsv) as [r [Hpo Hr2]]. rewrite Hpo.
          destruct r as [sv'|]; [|fin].
          destruct (update_storage_ok P F (ms_st sg1) s0 ks _ (fun _ => Some sv') (proj1 Hi1) Hpt)
            as [st2 [Hu Hi2]]; [intros; eauto|].
          rewrite Hu. simpl.
          assert (Hi2' : minv P F (mkMS (ms_heap sg1) st2 (ms_log sg1))) by (split; [exact Hi2 | exact (proj2 Hi1)]).
          fin.
        * destruct IH1 as [_ [Hi1 Hx1]]. fin.
      + (* S-Emit: o log não tem invariante, e [prof] é total. *)
        specialize (IHl F rho sg _ G args _ mu0 (ms_heap sg) Hwf Ha He (hext_refl _) Hi) as IHa.
        destruct (eval_l P n F rho sg args) as [[[vs|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        * destruct IHa as [Hvs [Hi1 Hx1]]. rewrite Hf.
          destruct (fr_static F); simpl; [fin|].
          destruct (dfits _ _); [|exact I]. fin.
        * destruct IHa as [Hi1 Hx1]. fin.
      + (* S-Rev com erro customizado *)
        specialize (IHl F rho sg _ G args _ mu0 (ms_heap sg) Hwf Ha He (hext_refl _) Hi) as IHa.
        destruct (eval_l P n F rho sg args) as [[[vs|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        * destruct IHa as [Hvs [Hi1 Hx1]]. rewrite Hf.
          destruct (dfits _ _); [|exact I]. fin.
        * destruct IHa as [Hi1 Hx1]. fin.
      + (* S-Req com erro customizado *)
        specialize (IHe F rho sg _ G e TBool mu1 (ms_heap sg) Hwf Ht He (hext_refl _) Hi) as IH1.
        destruct (eval_e P n F rho sg e) as [[[v|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        * destruct IH1 as [Hv [Hi1 Hx1]]. apply vtype_bool in Hv as [b ->]. simpl.
          specialize (IHl F rho sg1 _ G args _ mu2 (ms_heap sg) Hwf Ha He Hx1 Hi1) as IHa.
          destruct (eval_l P n F rho sg1 args) as [[[vs|err] sg2]| |]; simpl in *; try tauto; try solve [rev_close].
          -- destruct IHa as [Hvs [Hi2 Hx2]]. destruct b; [fin|]. rewrite Hf.
             destruct (dfits _ _); [fin|exact I].
          -- destruct IHa as [Hi2 Hx2]. fin.
        * destruct IH1 as [_ [Hi1 Hx1]]. fin.
      + (* S-Mod *)
        specialize (IHl F rho sg _ G args _ mu1 (ms_heap sg) Hwf Ha He (hext_refl _) Hi) as IHa.
        destruct (eval_l P n F rho sg args) as [[[vs|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        * destruct IHa as [Hvs [Hi1 Hx1]].
          destruct (bind_params_spec (fr_contract F) (ms_heap sg1) ps vs rho Hvs Hnd)
            as [rho1 [Hbd [Hout Hin]]].
          rewrite Hbd.
          pose proof (fresh_params_ext _ G ps Hfr) as Hext.
          pose proof (env_ok_hext _ _ _ _ _ Hx1 He) as He1.
          assert (He2 : env_ok (fr_contract F) (ms_heap sg1) (tenv_of G ps) rho1).
          { intros x t Hx. apply tenv_of_inv in Hx as [Hx|Hx]; [eauto|].
            rewrite Hout; [eauto|]. intro Hxin.
            apply in_map_iff in Hxin as [[y ty] [Hy Hyin]].
            simpl in Hy. subst y. rewrite Forall_forall in Hfr.
            destruct (Hfr _ Hyin) as [Hg' _]. simpl in Hg'. congruence. }
          assert (Hr1 : rets_ok (kmod k) ys (tenv_of G ps)).
          { destruct Hr as [Hys [Hrin _]]. split; [intro Hne; exfalso; apply Hne; reflexivity|].
            split; [intros y t []|]. intros rs c Hk. unfold kmod in Hk. simpl in Hk.
            injection Hk as <- <-. split; [exact Hys|]. intros y t Hy. apply Hext, Hrin, Hy. }
          specialize (IHss F ys rho1 sg1 (kmod k) (tenv_of G ps) body G1 mu2 Hwf Hb He2 Hr1 Hi1)
            as IHb.
          destruct (exec_ss P n F ys rho1 sg1 body) as [[[o rho'] sg']| |]; simpl in *; try tauto.
          destruct IHb as [He' [_ [Ho [Hi' Hx']]]].
          pose proof (env_ok_restrict _ _ G rho rho'
                        (env_ok_hext _ _ _ _ _ Hx' He1) (env_ok_mono _ _ _ _ _ Hext He')) as Hr'.
          refine (conj Hr' (conj (fun _ => Hr') (conj (out_catch k (kmod k) o Ho eq_refl)
                                                   (conj Hi' _)))). hx.
        * destruct IHa as [Hi1 Hx1]. fin.
      + (* S-Placeholder *)
        assert (Hr1 : rets_ok (kplace rs c) ys G).
        { destruct Hr as [_ [_ Hmod]]. destruct (Hmod rs c Hm) as [Hys Hrin].
          refine (conj Hys (conj Hrin _)). intros ? ? Hn. discriminate Hn. }
        specialize (IHss F ys rho sg (kplace rs c) G ss G1 mu0 Hwf Hss He Hr1 Hi) as IHb.
        destruct (exec_ss P n F ys rho sg ss) as [[[o rho'] sg']| |]; simpl in *; try tauto.
        destruct IHb as [He' [_ [Ho [Hi' Hx']]]].
        pose proof (env_ok_restrict _ _ G rho rho' (env_ok_hext _ _ _ _ _ Hx' He) He') as Hr'.
        exact (conj Hr' (conj (fun _ => Hr') (conj (out_catch k (kplace rs c) o Ho eq_refl)
                                                (conj Hi' Hx')))).
      + (* S-Ext *)
        specialize (IHx F rho sg _ G e0 d f ps rs m ev args mu0 (ms_heap sg) Hwf Ha Hrs He
                      (hext_refl _) Hi) as IH1.
        destruct (ext_c P n F rho sg e0 f ps rs m ev args) as [[[us|err|err] sg1]| |];
          simpl in *; try tauto.
        * destruct IH1 as [Hus [Hi1 Hx1]].
          pose proof (env_ok_hext _ _ _ _ _ Hx1 He) as He1.
          assert (Hfr' : forall x, In x (somes xs) -> SMap.get G x = None).
          { intros x Hin. rewrite Forall_forall in Hxf. apply (Hxf x Hin). }
          destruct (bind_opt_ok _ _ xs rs us G rho Hus Hxn Hfr' Hxl He1) as [He2 Hext].
          refine (conj (env_ok_mono _ _ _ _ _ Hext He2) (conj (fun _ => He2)
                    (conj _ (conj Hi1 Hx1)))); out_tac.
        * destruct IH1 as [Hi1 Hx1]; fin.
        * destruct IH1 as [Hi1 Hx1]; fin.
      + (* S-Low *)
        specialize (IHl F rho sg _ G [ea; ev] _ mu0 (ms_heap sg) Hwf Ha He (hext_refl _) Hi) as IHa.
        destruct (eval_l P n F rho sg [ea; ev]) as [[[vs|err] sg1]| |]; simpl in *; try tauto.
        2: { destruct IHa as [Hi1 Hx1]. fin. }
        destruct IHa as [Hvs [Hi1 Hx1]].
        inversion Hvs as [|va ta vs1 ts1 Hva Hvs1]; subst.
        inversion Hvs1 as [|vv tv vs2 ts2 Hvv Hvs2]; subst. inversion Hvs2; subst.
        apply val_ok_value_type in Hva; [|reflexivity].
        apply val_ok_value_type in Hvv; [|reflexivity].
        destruct va as [|a| | |]; try discriminate. destruct vv as [|v| | |]; try discriminate.
        destruct (fr_static F && negb (v =? 0)); [fin|].
        destruct (frame_valid F Hwf) as [Hthis Hblk].
        specialize (IHm (mkMsg (fr_this F) a v EmptyString [] [] (fr_static F) (fr_block F) true)
                      (ms_st sg1) (ms_log sg1) (proj2 (proj1 Hi1)) Hthis Hva Hvv Hblk).
        destruct (msg_c P n _ (ms_st sg1) (ms_log sg1)) as [[[r st'] lg']| |] eqn:Em;
          try exact I; try exact IHm.
        pose proof (frame_ok_pres_nc P F (ms_st sg1) st' (proj1 (proj1 Hi1)) (proj1 IHm)
                      (msg_pres_nc _ _ _ _ _ _ _ _ Em)) as Hfo.
        assert (Hi2 : minv P F (mkMS (ms_heap sg1) st' lg'))
          by (split; [split; [exact Hfo | exact IHm] | exact (proj2 Hi1)]).
        pose proof (env_ok_hext _ _ _ _ _ Hx1 He) as He1.
        destruct r; simpl;
          [destruct (low_bind_ok P _ (ms_heap sg1) G rho kt G2 true Hlt He1) as [Hb1 [Hb2 _]]
          |destruct (low_bind_ok P _ (ms_heap sg1) G rho kt G2 false Hlt He1) as [Hb1 [Hb2 _]]];
          refine (conj Hb1 (conj (fun _ => Hb2) (conj _ (conj Hi2 Hx1)))); out_tac.
      + (* S-Try *)
        specialize (IHx F rho sg _ G e0 d f ps rs m ev args mu0 (ms_heap sg) Hwf Ha Hrs He
                      (hext_refl _) Hi) as IH1.
        destruct (ext_c P n F rho sg e0 f ps rs m ev args) as [[[us|err|err] sg1]| |];
          simpl in *; try tauto.
        * (* sucesso *)
          destruct IH1 as [Hus [Hi1 Hx1]].
          pose proof (env_ok_hext _ _ _ _ _ Hx1 He) as He1.
          assert (Hfr' : forall x, In x (somes rets) -> SMap.get G x = None).
          { intros x Hin. rewrite Forall_forall in Hfr. apply (Hfr x Hin). }
          destruct (bind_opt_ok _ _ rets rs us G rho Hus Hnd Hfr' Hrl He1) as [He2 Hext].
          specialize (IHss F ys (bind_opt rho rets us) sg1 k _ body G1 mu1 Hwf Hb He2
                        (rets_ok_ext k ys G _ Hext Hr) Hi1) as IHb.
          destruct (exec_ss P n F ys (bind_opt rho rets us) sg1 body) as [[[o rho'] sg']| |];
            simpl in *; try tauto.
          destruct IHb as [He' [_ [Ho [Hi' Hx']]]].
          pose proof (env_ok_restrict _ _ G rho rho'
                        (env_ok_hext _ _ _ _ _ Hx' He1) (env_ok_mono _ _ _ _ _ Hext He')) as Hr'.
          refine (conj Hr' (conj (fun _ => Hr') (conj _ (conj Hi' (hext_trans _ _ _ Hx1 Hx'))))).
          intro Hl. destruct (Ho Hl). split; assumption.
        * (* revert antes da chamada *)
          destruct IH1 as [Hi1 Hx1]. fin.
        * (* falha do chamado *)
          destruct IH1 as [Hi1 Hx1].
          pose proof (env_ok_hext _ _ _ _ _ Hx1 He) as He1.
          destruct (catch_sel cerr cpanic call rho err) as [[rho1 b]|] eqn:Hcs; [|fin].
          destruct (catch_sel_ok P _ k (ms_heap sg1) G rho cerr cpanic call err rho1 b Ge mue Gp mup
                      Ga mua He1 Hpe Hpf Hce Hcp Hca Hcs) as (G0 & Gb & mub & Hwb & He2 & Hext).
          specialize (IHss F ys rho1 sg1 k G0 b Gb mub Hwf Hwb He2
                        (rets_ok_ext k ys G G0 Hext Hr) Hi1) as IHb.
          destruct (exec_ss P n F ys rho1 sg1 b) as [[[o rho'] sg']| |]; simpl in *; try tauto.
          destruct IHb as [He' [_ [Ho [Hi' Hx']]]].
          pose proof (env_ok_restrict _ _ G rho rho'
                        (env_ok_hext _ _ _ _ _ Hx' He1) (env_ok_mono _ _ _ _ _ Hext He')) as Hr'.
          refine (conj Hr' (conj (fun _ => Hr') (conj _ (conj Hi' (hext_trans _ _ _ Hx1 Hx'))))).
          intro Hl. destruct (Ho Hl). split; assumption.
      + (* S-AtrOp (ADR 0027): [e] primeiro, depois o lugar, a leitura e a operação *)
        inversion Ht; subst.
        match goal with
        | Hb : binop_ty op t0 ?t2 = Some te, Hw : wf_vty t0 = true, Hw2 : wf_vty ?t2 = true,
          H1 : has_type _ _ _ lv t0 ?m1, H2 : has_type _ _ _ e ?t2 ?m2 |- _ =>
          rename Hb into Hbo, Hw into Hw0, Hw2 into Hw2', H1 into Hl1, H2 into He2
        end.
        specialize (IHe F rho sg _ G e _ _ (ms_heap sg) Hwf He2 He (hext_refl _) Hi) as IH1.
        destruct (eval_e P n F rho sg e) as [[[v2|err] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        * destruct IH1 as [Hv2 [Hi1 Hx1]].
          destruct (lv_has_type _ _ _ _ _ _ _ Hlv) as [Hpl [mu' Hlt]].
          pose proof (IHp F rho sg1 _ G lv tl mu' (ms_heap sg) Hwf Hlt Hpl He Hx1 Hi1) as IH2.
          pose proof (IHp F rho sg1 _ G lv t0 _ (ms_heap sg) Hwf Hl1 Hpl He Hx1 Hi1) as IH3.
          destruct (eval_p P n F rho sg1 lv) as [[[l|err] sg2]| |] eqn:Ep; simpl in *; try tauto; try solve [rev_close].
          -- destruct IH2 as [Hpo [Hi2 Hx2]]. destruct IH3 as [Hpo3 _].
             pose proof (env_ok_hext _ (ms_heap sg) (ms_heap sg2) G rho
                           (hext_trans _ _ _ Hx1 Hx2) He) as He2'.
             destruct (load_ok P F rho sg2 G l t0 Hi2 He2' Hpo3) as [v1 [Hld Hv1]].
             rewrite Hld. simpl.
             apply val_ok_value_type in Hv1; [|now apply wf_vty_value].
             apply val_ok_value_type in Hv2; [|now apply wf_vty_value].
             destruct (binop_safe op t0 _ te (mode_of (k_unck k)) v1 v2 Hbo Hw0 Hw2' Hv1 Hv2) as [r [Hbr Hrok]].
             rewrite Hbr. simpl.
             destruct r as [v|err].
             ++ assert (Hv : val_ok (fr_contract F) (ms_heap sg2) v te)
                  by (apply val_ok_vtype; now apply Hrok).
                pose proof (assign_place F rho sg1 n _ _ G lv tl te kd mu1 l sg2 v Hwf eq_refl Hi2
                              Hlv Hvt Ep Hpo Hv) as Hcp.
                destruct (store_place_ok P F rho sg2 G l tl te v Hwf Hi2 He2' Hpo Hv Hcp)
                  as [rho' [sg3 [Hst [He' [Hi3 Hx3]]]]].
                rewrite Hst. destruct (static_block F l); fin.
             ++ fin.
          -- destruct IH2 as [Hi2 Hx2]. fin.
        * destruct IH1 as [_ [Hi1 Hx1]]. fin.
    (* sequências *)
    - intros F ys rho sg k G ss G' mu Hwf Hss He Hr Hi.
      assert (Hnb : forall o, o <> OBrk -> o <> OCont -> out_ok k o) by (intros; split; auto).
      destruct Hss as [k G|k G s ss G1 mu1 G2 mu2 H1 H2]; simpl.
      + fin.
      + specialize (IHs F ys rho sg k G s G1 mu1 Hwf H1 He Hr Hi) as IH1.
        destruct (exec_s P n F ys rho sg s) as [[[o rho1] sg1]| |]; simpl in *; try tauto; try solve [rev_close].
        destruct IH1 as [He1 [He1' [Ho [Hi1 Hx1]]]].
        pose proof (proj1 (wt_ext P (fr_contract F)) _ _ _ _ _ H1) as Hext.
        destruct o.
        * specialize (He1' eq_refl).
          specialize (IHss F ys rho1 sg1 k G1 ss G2 mu2 Hwf H2 He1'
                        (rets_ok_ext k ys G G1 Hext Hr) Hi1) as IH2.
          destruct (exec_ss P n F ys rho1 sg1 ss) as [[[o2 rho2] sg2]| |]; try tauto.
          destruct IH2 as [He2 [He2' [Ho2 [Hi2 Hx2]]]].
          refine (conj _ (conj He2' (conj Ho2 (conj Hi2 _)))); [eapply env_ok_mono; eauto | hx].
        * refine (conj He1 (conj _ (conj Ho (conj Hi1 Hx1)))). intro Heq. discriminate Heq.
        * refine (conj He1 (conj _ (conj Ho (conj Hi1 Hx1)))). intro Heq. discriminate Heq.
        * refine (conj He1 (conj _ (conj Ho (conj Hi1 Hx1)))). intro Heq. discriminate Heq.
        * refine (conj He1 (conj _ (conj Ho (conj Hi1 Hx1)))). intro Heq. discriminate Heq.
    (* chamadas externas (E-Ext) *)
    - intros F rho sg u G e0 d f ps rs m ev args mu h0 Hwf Ha Hrs He Hx Hi. simpl.
      specialize (IHl F rho sg u G _ _ mu h0 Hwf Ha He Hx Hi) as IHa.
      destruct (eval_l P n F rho sg (e0 :: value_expr ev :: args)) as [[[vs|err] sg1]| |];
        try exact I; try exact IHa.
      destruct IHa as [Hvs [Hi1 Hx1]].
      inversion Hvs as [|va ta vs1 ts1 Hva Hvs1]; subst.
      inversion Hvs1 as [|vv tv vs2 ts2 Hvv Hvs2]; subst.
      apply val_ok_value_type in Hva; [|reflexivity].
      apply val_ok_value_type in Hvv; [|reflexivity].
      destruct va as [|a| | |]; try discriminate. destruct vv as [|v| | |]; try discriminate.
      destruct (fr_static F && negb (v =? 0)); [split; [exact Hi1 | exact Hx1]|].
      destruct (has_code (ms_st sg1) a) eqn:Hc; simpl; [|split; [exact Hi1 | exact Hx1]].
      destruct (dfits _ _); [|exact I].
      destruct (frame_valid F Hwf) as [Hthis Hblk].
      specialize (IHm (mkMsg (fr_this F) a v f ps (prof_args (ms_heap sg1) ps vs2)
                         (fr_static F || is_static m) (fr_block F) false) (ms_st sg1) (ms_log sg1)
                      (proj2 (proj1 Hi1)) Hthis Hva Hvv Hblk).
      destruct (msg_c P n _ (ms_st sg1) (ms_log sg1)) as [[[r st'] lg']| |] eqn:Em;
        try exact I; try exact IHm.
      pose proof (frame_ok_pres_nc P F (ms_st sg1) st' (proj1 (proj1 Hi1)) (proj1 IHm)
                    (msg_pres_nc _ _ _ _ _ _ _ _ Em)) as Hfo.
      assert (Hinv : inv P F st') by (split; [exact Hfo | exact IHm]).
      destruct r as [[ts ds2]|err].
      + destruct (trad_l rs ts ds2) as [ds'|] eqn:Et;
          [|split; [split; [exact Hinv | exact (proj2 Hi1)] | exact Hx1]].
        destruct (afford n (dsizes ds')); [|exact I].
        destruct (alloc_rets rs ds' (ms_heap sg1)) as [us h2] eqn:Eal.
        assert (Hok : dvals_ok (map (fun t => (EmptyString, t)) rs) ds' = true).
        { eapply trad_l_ok; [exact Et|]. rewrite map_map. apply map_id. }
        destruct (alloc_rets_ok _ rs ds' (ms_heap sg1) us h2 Hrs Hok (proj2 Hi1) Eal)
          as [Hh2 [Hp2 Hus]].
        simpl. split; [exact Hus|]. split; [split; [exact Hinv | exact Hh2]|].
        eapply hext_trans; [exact Hx1 | apply hpres_hext; exact Hp2].
      + simpl. split; [split; [exact Hinv | exact (proj2 Hi1)] | exact Hx1].
    (* chamadas de mensagem (M1–M5) *)
    - intros msg0 st lg [Hso Hbo] Hfrom Hto Hv Hb. simpl.
      destruct (value_ok st (m_from msg0) (m_to msg0) (m_value msg0)) eqn:Hval; simpl;
        [|split; auto].
      pose proof (transfer_ok P st _ _ _ (conj Hso Hbo) Hval) as Htr.
      destruct (has_code st (m_to msg0)) eqn:Hc; simpl; [|exact Htr].
      unfold has_code in Hc.
      destruct (ZMap.get st (m_to msg0)) as [acc|] eqn:Ha; [|discriminate].
      destruct (acc_code acc) as [cn|] eqn:Hcode; [|discriminate]. simpl.
      destruct (Hso _ acc cn Ha Hcode) as [C [HC Hst]]. rewrite HC.
      pose proof (contract_wt_s _ _ HC) as HwC.
      set (F' := mkFrame (m_to msg0) C (m_from msg0) (m_value msg0) (m_static msg0) (m_block msg0)).
      pose proof (frame_wf_tx P (m_to msg0) C (m_from msg0) (m_value msg0) (m_static msg0)
                    (m_block msg0) HwC Hto Hfrom Hv Hb) as Hwf'.
      fold F' in Hwf'.
      assert (Hfo : frame_ok P F' st).
      { exists acc. simpl. repeat split; auto. intros cn' Hcn.
        rewrite Hcode in Hcn. injection Hcn as <-. exact HC. }
      destruct (entry_of C msg0) as [[fd|vd]|] eqn:Hd.
      + apply entry_of_sig in Hd.
        destruct (dispatch_sig_fun _ _ _ _ Hd) as [Hf Hext].
        destruct (payable_ok (m_value msg0) (is_payable (fd_mut fd))); simpl; [|split; auto].
        destruct (trad_l (map snd (fd_params fd)) (m_tys msg0) (m_args msg0)) as [ds|] eqn:Ht;
          [|split; auto].
        destruct (afford n (dsizes ds)); [|exact I].
        destruct (alloc_args (fd_params fd) ds empty_heap) as [vs h0] eqn:Ea.
        assert (Hpd : Forall (fun p => decl0_ok (snd p) = true) (fd_params fd)).
        { destruct HwC as [_ [_ [_ [Hfs _]]]]. rewrite Forall_forall in Hfs.
          apply find_fun_in in Hf as Hf'. destruct Hf' as [Hin _].
          destruct (Hfs fd Hin) as [_ [Hp _]].
          eapply Forall_impl; [|exact Hp]. intros p Hq. unfold param_ty_ok in Hq.
          rewrite Hext in Hq. exact Hq. }
        destruct (alloc_args_ok C _ _ _ _ _ Hpd (trad_l_ok _ _ _ _ _ Ht eq_refl)
                    (heap_ok_empty C) Ea) as [Hh0 [_ Hargs']].
        assert (Hi0 : minv P F' (mkMS h0 (transfer st (m_from msg0) (m_to msg0) (m_value msg0)) lg)).
        { split; [split; [apply (transfer_frame P); exact Hfo | exact Htr] | exact Hh0]. }
        specialize (IHc F' (mkMS h0 (transfer st (m_from msg0) (m_to msg0) (m_value msg0)) lg)
                      (m_fun msg0) vs fd Hwf' Hf Hargs' Hi0).
        fold F'.
        destruct (call P n F' _ (m_fun msg0) vs) as [[[rets|err] sg']| |]; try exact I;
          try exact IHc.
        * destruct (dfits _ _); [|exact I].
          destruct IHc as [_ [[[_ Hw'] _] _]]. exact Hw'.
        * split; auto.
      + apply entry_of_sig in Hd.
        destruct (dispatch_sig_getter _ _ _ _ Hd) as [Hvd Hvis].
        destruct (m_value msg0 =? 0); simpl; [|split; auto].
        destruct (trad_l (fst (getter_sig (vd_type vd))) (m_tys msg0) (m_args msg0)) as [ds|];
          [|split; auto].
        assert (Hp : path_ty C (vd_name vd) [] = Some (vd_type vd)).
        { apply find_var_in in Hvd as Hvd'. destruct Hvd' as [_ Hname].
          unfold path_ty. rewrite Hname, Hvd. reflexivity. }
        destruct (read_storage_ok P F' st (vd_name vd) [] (vd_type vd) Hfo Hp)
          as [sv [Hr Hsv]].
        simpl in Hr. rewrite Hr.
        assert (Hgo : getter_ok vd = true).
        { destruct HwC as [_ [_ [Hvs _]]]. rewrite Forall_forall in Hvs.
          apply find_var_in in Hvd as [Hin _]. destruct (Hvs vd Hin) as [_ [_ [Hgo _]]].
          exact Hgo. }
        unfold getter_ok in Hgo. rewrite Hvis in Hgo. cbv zeta in Hgo.
        apply andb_true_iff in Hgo as [_ Hgo].
        destruct (getter_read_ok (vd_type vd) sv ds Hsv Hgo) as [r Hgr]. rewrite Hgr.
        destruct r as [ds'|err]; [destruct (dfits _ _)|]; try split; auto.
      + (* M5 e M6: receive ou fallback *)
        destruct (alt_entry C (m_empty msg0)) as [fd|] eqn:Halt; [|split; auto].
        destruct (payable_ok (m_value msg0) (is_payable (fd_mut fd))); simpl; [|split; auto].
        assert (Hfw : alt_ok P C (Some fd) true \/ alt_ok P C (Some fd) false).
        { destruct HwC as [_ [_ [_ [_ [_ [_ [_ [Har Haf]]]]]]]].
          unfold alt_entry in Halt. destruct (m_empty msg0).
          - destruct (c_receive C) as [fr|] eqn:Er.
            + injection Halt as <-. left. exact Har.
            + right. rewrite <- Halt. exact Haf.
          - right. rewrite <- Halt. exact Haf. }
        assert (Hwfd : wt_fun P C fd /\ fd_params fd = [] /\ fd_rets fd = [])
          by (destruct Hfw as [[A [B [D _]]]|[A [B [D _]]]]; auto).
        destruct Hwfd as [[_ [_ [_ [_ [G' [mu' [Hbd _]]]]]]] [Hp Hr]].
        rewrite Hp, Hr in Hbd. simpl in Hbd.
        assert (Hi0 : minv P F' (mkMS empty_heap (transfer st (m_from msg0) (m_to msg0) (m_value msg0)) lg)).
        { split; [split; [apply (transfer_frame P); exact Hfo | exact Htr] | apply heap_ok_empty]. }
        assert (He0 : env_ok C empty_heap SMap.empty SMap.empty)
          by (intros x t Hx; rewrite SMap.get_empty in Hx; discriminate).
        assert (Hr0 : rets_ok (mkK [] false false false None) [] SMap.empty)
          by (split; [intros _; reflexivity | split; [intros y t [] | intros ? ? Hm; discriminate Hm]]).
        specialize (IHs F' [] SMap.empty
                      (mkMS empty_heap (transfer st (m_from msg0) (m_to msg0) (m_value msg0)) lg)
                      (mkK [] false false false None) SMap.empty (SBlock (fd_body fd)) SMap.empty mu'
                      Hwf' (W_Block _ _ _ _ _ _ _ Hbd) He0 Hr0 Hi0).
        fold F'.
        destruct (exec_s P n F' [] SMap.empty _ (SBlock (fd_body fd))) as [[[o rho'] sg']| |];
          try exact I; try exact IHs.
        destruct IHs as [_ [_ [Ho [[[_ Hw'] _] _]]]].
        destruct o;
          [ exact Hw'
          | destruct (Ho eq_refl) as [A _]; exfalso; apply A; reflexivity
          | destruct (Ho eq_refl) as [_ A]; exfalso; apply A; reflexivity
          | exact Hw'
          | split; auto ].
  Qed.
End Safety.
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


  Lemma inits_safe : forall fuel F vds sg,
    frame_wf P F -> (forall vd, In vd vds -> In vd (c_vars (fr_contract F))) ->
    minv P F sg ->
    match exec_inits_i P fuel F sg vds with
    | Ok (XOk _, sg') => minv P F sg'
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
    destruct Hvd as [Hw [_ [_ [_ Hie]]]]. rewrite Hinit in Hie.
    destruct Hie as [Hvt [[mu Hty] _]].
    assert (He0 : env_ok (fr_contract F) (ms_heap sg) SMap.empty SMap.empty)
      by (intros x t Hx; rewrite SMap.get_empty in Hx; discriminate).
    pose proof (proj1 (safety P HP fuel) F SMap.empty sg false SMap.empty e (vd_type vd) mu
                  (ms_heap sg) Hwf Hty He0 (hext_refl _) Hi) as Hs.
    destruct (eval_e P fuel F SMap.empty sg e) as [[[v|err] sg1]| |]; auto.
    destruct Hs as [Hv [Hi1 _]]. simpl in Hv. apply val_ok_value_type in Hv; auto.
    assert (Hpt : path_ty (fr_contract F) (vd_name vd) [] = Some (vd_type vd)).
    { unfold path_ty. rewrite find_var_nodup; auto.
      - apply vars_nodup. apply Hwf.
      - apply Hin. simpl. auto. }
    destruct (write_storage_ok P F (ms_st sg1) (vd_name vd) [] (vd_type vd) v (proj1 Hi1)
                Hpt Hvt Hv) as [st2 [Hws Hi2]].
    rewrite Hws. apply IH; auto. split; [exact Hi2 | exact (proj2 Hi1)].
  Qed.

  Lemma ctor_params_decl0 : forall C, wt_contract P C ->
    Forall (fun p => decl0_ok (snd p) = true) (ctor_params C).
  Proof.
    intros C [_ [_ [_ [_ [_ [_ [Hk _]]]]]]]. unfold ctor_params.
    destruct (c_ctor C) as [cd|]; [|constructor]. destruct Hk as [[_ Hp] _]. exact Hp.
  Qed.

  Lemma ctor_safe : forall fuel F sg args,
    frame_wf P F -> minv P F sg ->
    Forall2 (fun v t => val_ok (fr_contract F) (ms_heap sg) v t) args
      (map snd (ctor_params (fr_contract F))) ->
    match exec_ctor_i P fuel F sg (c_ctor (fr_contract F)) args with
    | Ok (XOk _, sg') => minv P F sg'
    | Ok (XRev _, _) | OutOfFuel => True
    | Stuck => False
    end.
  Proof.
    intros fuel F sg args Hwf Hi Ha. unfold ctor_params in Ha.
    destruct (c_ctor (fr_contract F)) as [cd|] eqn:Hc; simpl.
    - assert (Hcd : wt_ctor P (fr_contract F) cd).
      { destruct Hwf as [[_ [_ [_ [_ [_ [_ [Hk _]]]]]]] _]. rewrite Hc in Hk. exact Hk. }
      destruct Hcd as [[[Hn _] Hpw] [_ [G' [mu Hb]]]].
      pose proof Ha as Ha'.
      destruct (bind_params_spec (fr_contract F) (ms_heap sg) (cd_params cd) args SMap.empty
                  Ha' Hn) as [rho0 [Hbind [_ Hin]]].
      rewrite Hbind.
      assert (He0 : env_ok (fr_contract F) (ms_heap sg) (tenv_of SMap.empty (cd_params cd)) rho0).
      { intros x t Hx. apply tenv_of_inv in Hx as [Hx|Hx]; eauto.
        rewrite SMap.get_empty in Hx. discriminate. }
      assert (Hr : rets_ok (mkK [] false false true None) [] (tenv_of SMap.empty (cd_params cd)))
        by (split; [reflexivity | split; [intros y t [] | intros ? ? Hm; discriminate Hm]]).
      pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (safety P HP fuel))))) F [] rho0 sg
                    (mkK [] false false true None) _ (SBlock (cd_body cd)) _ mu Hwf
                    (W_Block _ _ _ _ _ _ _ Hb) He0 Hr Hi) as Hs.
      destruct (exec_s P fuel F [] rho0 sg (SBlock (cd_body cd))) as [[[o rho'] sg']| |];
        auto.
      destruct Hs as [_ [_ [Ho [Hi' _]]]].
      destruct o; auto; destruct (Ho eq_refl); congruence.
    - destruct args; [exact Hi | inversion Ha].
  Qed.

  (** T3 para transações: a partir de um estado bem formado, o interpretador
      nunca fica preso, e o estado final é bem formado. *)
  Lemma msg_safe_tx : forall fuel m st lg,
    wf_state P st -> valid_addr (m_from m) = true -> valid_addr (m_to m) = true ->
    fits_uint 256 (m_value m) = true -> valid_block (m_block m) = true ->
    match msg_c P fuel m st lg with
    | Ok (_, st', _) => wf_state P st'
    | OutOfFuel => True
    | Stuck => False
    end.
  Proof. intro fuel. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (safety P HP fuel)))))))). Qed.

  (** Uma transação que passa pela chamada de mensagem ([fallback], dados
      vazios). *)
  Ltac msg_branch Hso Hbo Hfrom Hto Hvv Hb :=
    match goal with
    | |- context [msg_c P ?fu ?m ?st ?lg] =>
        generalize (msg_safe_tx fu m st lg (conj Hso Hbo) Hfrom Hto Hvv Hb); simpl;
        destruct (msg_c P fu m st lg) as [[[[[ts ds]|err] st'] lg']| |]; auto;
        intro; split; auto
    end.

  Theorem interp_tx_safe : forall fuel sg t,
    wf_state P sg ->
    match interp_tx fuel P sg t with
    | Ok (_, sg') => wf_state P sg'
    | OutOfFuel => True
    | Stuck => False
    end.
  Proof.
    intros fuel sg t Hws. destruct Hws as [Hso Hbo].
    destruct t as [from to f args v b|from a c args v b|from to v b]; simpl.
    - destruct (call_valid sg from to v b) eqn:Hv; simpl; [|split; auto].
      assert (Hval : value_ok sg from to v = true).
      { unfold call_valid in Hv. now repeat rewrite andb_true_iff in Hv. }
      pose proof (transfer_ok P sg from to v (conj Hso Hbo) Hval) as Htr.
      destruct (has_code sg to) eqn:Hc; simpl; [|exact Htr].
      unfold has_code in Hc.
      destruct (ZMap.get sg to) as [acc|] eqn:Ha; [|discriminate].
      destruct (acc_code acc) as [cn|] eqn:Hcode; [|discriminate].
      destruct (Hso to acc cn Ha Hcode) as [C [HC Hst]]. rewrite HC.
      unfold call_valid, tx_valid_common, value_ok in Hv. repeat rewrite andb_true_iff in Hv.
      destruct Hv as [[[[Hfrom Hb] _] Hto] [[Hvv _] _]].
      pose proof (contract_wt _ _ HC) as HwC.
      pose proof (frame_wf_tx P to C from v false b HwC Hto Hfrom Hvv Hb) as Hwf.
      assert (Hfo : frame_ok P (mkFrame to C from v false b) sg).
      { exists acc. simpl. repeat split; auto. intros cn' Hcn.
        rewrite Hcode in Hcn. injection Hcn as <-. exact HC. }
      assert (Hi : inv P (mkFrame to C from v false b) (transfer sg from to v)).
      { split; [now apply (transfer_frame P) | exact Htr]. }
      unfold dispatch.
      destruct (find_fun (c_funs C) f) as [fd|] eqn:Hf.
      + destruct (is_external (fd_vis fd)) eqn:Hext; [|msg_branch Hso Hbo Hfrom Hto Hvv Hb].
        destruct (payable_ok v (is_payable (fd_mut fd))); simpl; [|split; auto].
        destruct (dvals_ok (fd_params fd) args) eqn:Hargs; [|split; auto].
        destruct (afford fuel (dsizes args)); simpl; auto.
        destruct (alloc_args (fd_params fd) args empty_heap) as [vs h0] eqn:Ea.
        assert (Hpd : Forall (fun p => decl0_ok (snd p) = true) (fd_params fd)).
        { destruct HwC as [_ [_ [_ [Hfs _]]]]. rewrite Forall_forall in Hfs.
          apply find_fun_in in Hf as Hf'. destruct Hf' as [Hin _].
          destruct (Hfs fd Hin) as [_ [Hp _]].
          eapply Forall_impl; [|exact Hp]. intros p Hq. unfold param_ty_ok in Hq.
          rewrite Hext in Hq. exact Hq. }
        destruct (alloc_args_ok C _ _ _ _ _ Hpd Hargs (heap_ok_empty C) Ea)
          as [Hh0 [_ Hargs']].
        assert (Hi0 : minv P (mkFrame to C from v false b) (mkMS h0 (transfer sg from to v) []))
          by (split; [exact Hi | exact Hh0]).
        pose proof (proj1 (proj2 (proj2 (proj2 (safety P HP fuel)))) (mkFrame to C from v false b)
                      (mkMS h0 (transfer sg from to v) []) f vs fd Hwf Hf Hargs' Hi0) as Hs.
        destruct (call P fuel (mkFrame to C from v false b) (mkMS h0 (transfer sg from to v) []) f vs)
          as [[[rets|err] sg']| |]; try split; auto.
        destruct (dfits _ _); auto.
        destruct Hs as [_ [[[_ Hso'] _] _]]. exact Hso'.
      + destruct (find_var (c_vars C) f) as [vd|] eqn:Hvd; [|msg_branch Hso Hbo Hfrom Hto Hvv Hb].
        destruct (vd_vis vd) eqn:Hvis; try (msg_branch Hso Hbo Hfrom Hto Hvv Hb).
        destruct (v =? 0) eqn:Hv0; simpl; [|split; auto].
        assert (Hi' : inv P (mkFrame to C from v false b) sg) by (split; [exact Hfo | split; auto]).
        assert (Hp : path_ty C (vd_name vd) [] = Some (vd_type vd)).
        { apply find_var_in in Hvd as Hvd'. destruct Hvd' as [_ Hname].
          unfold path_ty. rewrite Hname, Hvd. reflexivity. }
        destruct (read_storage_ok P (mkFrame to C from v false b) sg (vd_name vd) [] (vd_type vd)
                    (proj1 Hi') Hp) as [sv [Hr Hsv]].
        simpl in Hr. rewrite Hr.
        assert (Hgo : getter_ok vd = true).
        { destruct HwC as [_ [_ [Hvs _]]]. rewrite Forall_forall in Hvs.
          apply find_var_in in Hvd as [Hin _]. destruct (Hvs vd Hin) as [_ [_ [Hgo _]]].
          exact Hgo. }
        unfold getter_ok in Hgo. rewrite Hvis in Hgo. cbv zeta in Hgo.
        apply andb_true_iff in Hgo as [_ Hgo].
        destruct (getter_read_ok (vd_type vd) sv args Hsv Hgo) as [r Hgr]. rewrite Hgr.
        destruct r as [ds|err]; [destruct (dfits _ _)|]; try split; auto.
    - destruct (deploy_valid sg from a v b) eqn:Hv; simpl; [|split; auto].
      destruct (find_contract P c) as [C|] eqn:HC; [|split; auto].
      destruct (payable_ok v (ctor_payable C)); simpl; [|split; auto].
      destruct (dvals_ok (ctor_params C) args) eqn:Hargs; simpl; [|split; auto].
      destruct (afford fuel (dsizes args)); simpl; auto.
      unfold deploy_valid, tx_valid_common in Hv. repeat rewrite andb_true_iff in Hv.
      destruct Hv as [[[[[Hfrom Hb] _] Ha] Hnc] Hval].
      assert (Hvv : fits_uint 256 v = true).
      { unfold value_ok in Hval. now repeat rewrite andb_true_iff in Hval. }
      pose proof (transfer_ok P sg from a v (conj Hso Hbo) Hval) as [Hso1 Hbo1].
      pose proof (contract_wt _ _ HC) as HwC.
      pose proof (frame_wf_tx P a C from v false b HwC Ha Hfrom Hvv Hb) as Hwf.
      set (sg0 := new_account (transfer sg from a v) a C).
      assert (Hi0 : minv P (mkFrame a C from v false b) (mkMS empty_heap sg0 [])).
      { split; [split; [|split]|apply heap_ok_empty].
        - eexists. cbn [fr_this fr_contract ms_st].
          unfold sg0, new_account. rewrite ZMap.get_set_eq. repeat split; auto.
          + now apply default_storage_ok.
          + intros cn Hcn. discriminate.
        - intros a' acc cn Ha' Hcn. cbn [ms_st] in Ha'. unfold sg0, new_account in Ha'.
          rewrite ZMap.get_set in Ha'.
          destruct (Z.eqb_spec a' a); [injection Ha' as <-; discriminate | eauto].
        - intros a' acc Ha'. cbn [ms_st] in Ha'. unfold sg0, new_account in Ha'.
          rewrite ZMap.get_set in Ha'.
          destruct (Z.eqb_spec a' a); [injection Ha' as <-; apply balance_fits; exact Hbo1 | eauto]. }
      pose proof (inits_safe fuel (mkFrame a C from v false b) (c_vars C) (mkMS empty_heap sg0 []) Hwf
                    (fun vd H => H) Hi0) as Hin.
      fold sg0. destruct (exec_inits_i P fuel (mkFrame a C from v false b) (mkMS empty_heap sg0 []) (c_vars C))
        as [[[u|err] sg1]| |]; try split; auto.
      destruct (alloc_args (ctor_params C) args (ms_heap sg1)) as [vs h1] eqn:Ea.
      destruct (alloc_args_ok C _ _ _ _ _ (ctor_params_decl0 C HwC) Hargs (proj2 Hin) Ea)
        as [Hh1 [_ Hargs']].
      assert (Hin1 : minv P (mkFrame a C from v false b) (mkMS h1 (ms_st sg1) (ms_log sg1)))
        by (split; [exact (proj1 Hin) | exact Hh1]).
      pose proof (ctor_safe fuel (mkFrame a C from v false b) (mkMS h1 (ms_st sg1) (ms_log sg1)) vs Hwf Hin1 Hargs')
        as Hct.
      simpl in Hct.
      destruct (exec_ctor_i P fuel (mkFrame a C from v false b) (mkMS h1 (ms_st sg1) (ms_log sg1)) (c_ctor C) vs)
        as [[[u'|err] sg2]| |]; [| split; auto | auto | auto].
      destruct Hct as [[[acc [Ha2 [Hst2 _]]] [Hso2 Hbo2]] _]. simpl in Ha2.
      unfold set_code. rewrite Ha2. split.
      + intros a' acc' cn Ha' Hcn. rewrite ZMap.get_set in Ha'.
        destruct (Z.eqb_spec a' a).
        * injection Ha' as <-. simpl in Hcn. injection Hcn as <-. eauto.
        * eauto.
      + intros a' acc' Ha'. rewrite ZMap.get_set in Ha'.
        destruct (Z.eqb_spec a' a); [injection Ha' as <-; simpl; eauto | eauto].
    - destruct (call_valid sg from to v b) eqn:Hv; simpl; [|split; auto].
      unfold call_valid, tx_valid_common, value_ok in Hv. repeat rewrite andb_true_iff in Hv.
      destruct Hv as [[[[Hfrom Hb] _] Hto] [[Hvv _] _]].
      msg_branch Hso Hbo Hfrom Hto Hvv Hb.
  Qed.
End TxSafety.
