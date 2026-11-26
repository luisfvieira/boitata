(** * Locality — uma execução só escreve no storage da conta em execução

    Lema auxiliar de T3 para as chamadas externas (ADR 0018). Um quadro só
    escreve no storage da própria conta ([fr_this]); os quadros chamados
    executam em contas com código. Assim, uma chamada externa preserva o
    storage de toda conta sem código, em particular o de um contrato em
    construção que faz uma chamada externa no construtor
    [Calls: test_constructorCalls]. Nenhuma execução cria ou muda código:
    só a implantação, no fim da transação, grava o código da conta nova.

    O enunciado é sobre o interpretador e não depende de tipagem. *)

From Stdlib Require Import ZArith String List Bool.
From SolPbt Require Import Maps Syntax Values State Interp.
Import ListNotations.
Local Open Scope Z_scope.

(** [pres a sg sg']: toda conta de [sg] continua existindo em [sg'] com o
    mesmo código, e toda conta sem código, exceto [a], com o mesmo storage. *)
Definition pres (a : Z) (sg sg' : state) : Prop :=
  forall b acc, ZMap.get sg b = Some acc ->
    exists acc', ZMap.get sg' b = Some acc' /\ acc_code acc' = acc_code acc /\
      (b <> a -> acc_code acc = None -> acc_store acc' = acc_store acc).

(** A versão sem exceção: o efeito de uma chamada de mensagem, vista do
    chamador. *)
Definition pres_nc (sg sg' : state) : Prop :=
  forall b acc, ZMap.get sg b = Some acc ->
    exists acc', ZMap.get sg' b = Some acc' /\ acc_code acc' = acc_code acc /\
      (acc_code acc = None -> acc_store acc' = acc_store acc).

Lemma pres_refl : forall a sg, pres a sg sg.
Proof. intros a sg b acc H. exists acc. auto. Qed.

Lemma pres_trans : forall a s1 s2 s3, pres a s1 s2 -> pres a s2 s3 -> pres a s1 s3.
Proof.
  intros a s1 s2 s3 H12 H23 b acc Hb.
  destruct (H12 b acc Hb) as [acc2 [Hb2 [Hc2 Hs2]]].
  destruct (H23 b acc2 Hb2) as [acc3 [Hb3 [Hc3 Hs3]]].
  exists acc3. split; [exact Hb3|]. split; [congruence|].
  intros Hne Hn. rewrite Hs3, Hs2; congruence.
Qed.

Lemma pres_nc_refl : forall sg, pres_nc sg sg.
Proof. intros sg b acc H. exists acc. auto. Qed.

Lemma pres_nc_trans : forall s1 s2 s3, pres_nc s1 s2 -> pres_nc s2 s3 -> pres_nc s1 s3.
Proof.
  intros s1 s2 s3 H12 H23 b acc Hb.
  destruct (H12 b acc Hb) as [acc2 [Hb2 [Hc2 Hs2]]].
  destruct (H23 b acc2 Hb2) as [acc3 [Hb3 [Hc3 Hs3]]].
  exists acc3. split; [exact Hb3|]. split; [congruence|].
  intros Hn. rewrite Hs3, Hs2; congruence.
Qed.

Lemma pres_nc_pres : forall a sg sg', pres_nc sg sg' -> pres a sg sg'.
Proof.
  intros a sg sg' H b acc Hb. destruct (H b acc Hb) as [acc' [Hb' [Hc Hs]]].
  exists acc'. auto.
Qed.

(** Os quadros chamados executam numa conta com código: vista de fora, a
    execução deles preserva o storage de toda conta sem código. *)
Lemma pres_callee : forall to sg sg', has_code sg to = true -> pres to sg sg' -> pres_nc sg sg'.
Proof.
  intros to sg sg' Hc H b acc Hb. destruct (H b acc Hb) as [acc' [Hb' [Hc' Hs]]].
  exists acc'. split; [exact Hb'|]. split; [exact Hc'|]. intros Hn. apply Hs; auto.
  intro E. subst b. unfold has_code in Hc. rewrite Hb, Hn in Hc. discriminate.
Qed.

Lemma pres_has_code : forall a sg sg' b,
  pres a sg sg' -> has_code sg b = true -> has_code sg' b = true.
Proof.
  intros a sg sg' b H Hc. unfold has_code in *.
  destruct (ZMap.get sg b) as [acc|] eqn:Hb; [|discriminate].
  destruct (H b acc Hb) as [acc' [Hb' [Hc' _]]]. now rewrite Hb', Hc'.
Qed.

Lemma update_storage_pres : forall sg a s ks f sg',
  update_storage sg a s ks f = Some sg' -> pres a sg sg'.
Proof.
  intros sg a s ks f sg' H b acc Hb. unfold update_storage in H.
  destruct (ZMap.get sg a) as [acc0|] eqn:Ha; [|discriminate].
  destruct (SMap.get (acc_store acc0) s); [|discriminate].
  destruct (update_sv _ ks f); [|discriminate]. injection H as <-.
  rewrite ZMap.get_set. destruct (Z.eqb_spec b a).
  - subst b. rewrite Ha in Hb. injection Hb as <-. eexists. split; [reflexivity|].
    split; [reflexivity|]. intros Hne. congruence.
  - exists acc. auto.
Qed.

Lemma write_storage_pres : forall sg a s ks v sg',
  write_storage sg a s ks v = Some sg' -> pres a sg sg'.
Proof. intros. eapply update_storage_pres; eauto. Qed.

Lemma set_balance_pres_nc : forall sg a n, pres_nc sg (set_balance sg a n).
Proof.
  intros sg a n b acc Hb. unfold set_balance.
  destruct (Z.eqb_spec b a).
  - subst b. rewrite Hb, ZMap.get_set_eq. eexists. auto.
  - destruct (ZMap.get sg a); rewrite ZMap.get_set_neq by auto; exists acc; auto.
Qed.

Lemma transfer_pres_nc : forall sg from to v, pres_nc sg (transfer sg from to v).
Proof.
  intros. unfold transfer. eapply pres_nc_trans; apply set_balance_pres_nc.
Qed.

Lemma transfer_has_code : forall sg from to v b,
  has_code sg b = true -> has_code (transfer sg from to v) b = true.
Proof.
  intros. eapply pres_has_code; [|eassumption]. apply pres_nc_pres with (a := 0).
  apply transfer_pres_nc.
Qed.

Lemma store_pres : forall F rho ms l v rho' ms',
  store F rho ms l v = Some (rho', ms') -> pres (fr_this F) (ms_st ms) (ms_st ms').
Proof.
  intros F rho ms l v rho' ms' H. destruct l as [x|s ks|r i]; simpl in H.
  - injection H as <- <-. apply pres_refl.
  - destruct (src_sval F ms v); [|discriminate].
    destruct (update_storage _ _ _ _ _) eqn:E; [|discriminate]. injection H as <- <-.
    simpl. eapply update_storage_pres; eauto.
  - destruct (h_write _ _ _ _); [|discriminate]. injection H as <- <-. apply pres_refl.
Qed.

Lemma delete_pres : forall F rho ms l rho' ms',
  delete F rho ms l = Some (rho', ms') -> pres (fr_this F) (ms_st ms) (ms_st ms').
Proof.
  intros F rho ms l rho' ms' H. destruct l as [x|s ks|r i]; simpl in H.
  - destruct (SMap.get rho x); [|discriminate].
    destruct (cleared _ _) as [[v' h']|]; [|discriminate]. injection H as <- <-.
    apply pres_refl.
  - destruct (update_storage _ _ _ _ _) eqn:E; [|discriminate]. injection H as <- <-.
    simpl. eapply update_storage_pres; eauto.
  - destruct (h_comp _ _ _); [|discriminate].
    destruct (cleared _ _) as [[v' h1]|]; [|discriminate].
    destruct (h_write _ _ _ _); [|discriminate]. injection H as <- <-. apply pres_refl.
Qed.

(** Desmonta os [match] de uma hipótese [interp ... = Ok _] (como em
    [Soundness.v]). *)
Ltac crush H :=
  repeat (simpl in H;
    match type of H with
    | context [match negb ?x with _ => _ end] => destruct x eqn:?; try discriminate H
    | context [match ?x with _ => _ end] =>
        tryif is_var x then (destruct x; try discriminate H)
        else (destruct x eqn:?; try discriminate H)
    end).

Ltac use_loc IHe IHp IHl IHc IHs IHss IHx IHm :=
  repeat match goal with
  | H : eval_e _ _ _ _ _ _ = Ok _ |- _ => apply IHe in H
  | H : eval_p _ _ _ _ _ _ = Ok _ |- _ => apply IHp in H
  | H : eval_l _ _ _ _ _ _ = Ok _ |- _ => apply IHl in H
  | H : call _ _ _ _ _ _ = Ok _ |- _ => apply IHc in H
  | H : exec_s _ _ _ _ _ _ _ = Ok _ |- _ => apply IHs in H
  | H : exec_ss _ _ _ _ _ _ _ = Ok _ |- _ => apply IHss in H
  | H : ext_c _ _ _ _ _ _ _ _ _ _ _ _ = Ok _ |- _ => apply IHx in H
  | H : msg_c _ _ _ _ _ = Ok _ |- _ => apply IHm in H
  | H : store _ _ _ _ _ = Some _ |- _ => apply store_pres in H
  | H : delete _ _ _ _ = Some _ |- _ => apply delete_pres in H
  | H : update_storage _ _ _ _ _ = Some _ |- _ => apply update_storage_pres in H
  | H : write_storage _ _ _ _ _ = Some _ |- _ => apply write_storage_pres in H
  | H : pres_nc ?s1 ?s2 |- pres ?a _ _ => apply (pres_nc_pres a) in H
  end.

Ltac chain :=
  simpl in *;
  repeat match goal with
  | H : pres ?a ?s1 ?s2 |- pres ?a ?s1 ?s3 => apply (pres_trans a s1 s2 s3 H); clear H
  end;
  apply pres_refl.

Lemma locality : forall P n,
  (forall F rho sg e r sg', eval_e P n F rho sg e = Ok (r, sg') ->
     pres (fr_this F) (ms_st sg) (ms_st sg')) /\
  (forall F rho sg e r sg', eval_p P n F rho sg e = Ok (r, sg') ->
     pres (fr_this F) (ms_st sg) (ms_st sg')) /\
  (forall F rho sg es r sg', eval_l P n F rho sg es = Ok (r, sg') ->
     pres (fr_this F) (ms_st sg) (ms_st sg')) /\
  (forall F sg f vs r sg', call P n F sg f vs = Ok (r, sg') ->
     pres (fr_this F) (ms_st sg) (ms_st sg')) /\
  (forall F ys rho sg s o rho' sg', exec_s P n F ys rho sg s = Ok (o, rho', sg') ->
     pres (fr_this F) (ms_st sg) (ms_st sg')) /\
  (forall F ys rho sg ss o rho' sg', exec_ss P n F ys rho sg ss = Ok (o, rho', sg') ->
     pres (fr_this F) (ms_st sg) (ms_st sg')) /\
  (forall F rho sg e0 f ps rs m ev args r sg',
     ext_c P n F rho sg e0 f ps rs m ev args = Ok (r, sg') ->
     pres (fr_this F) (ms_st sg) (ms_st sg')) /\
  (forall m st lg r st' lg', msg_c P n m st lg = Ok (r, st', lg') -> pres_nc st st').
Proof.
  intro P. induction n as [|n IH]; [repeat split; intros; discriminate|].
  destruct IH as (IHe & IHp & IHl & IHc & IHs & IHss & IHx & IHm).
  repeat split; intros.
  - destruct e; crush H; inversion H; subst; use_loc IHe IHp IHl IHc IHs IHss IHx IHm; chain.
  - destruct e; crush H; inversion H; subst; use_loc IHe IHp IHl IHc IHs IHss IHx IHm; chain.
  - destruct es; crush H; inversion H; subst; use_loc IHe IHp IHl IHc IHs IHss IHx IHm; chain.
  - crush H; inversion H; subst; use_loc IHe IHp IHl IHc IHs IHss IHx IHm; chain.
  - destruct s; try destruct init; crush H; inversion H; subst;
      use_loc IHe IHp IHl IHc IHs IHss IHx IHm; chain.
  - destruct ss; crush H; inversion H; subst; use_loc IHe IHp IHl IHc IHs IHss IHx IHm; chain.
  - crush H; inversion H; subst; use_loc IHe IHp IHl IHc IHs IHss IHx IHm; chain.
  - crush H; inversion H; subst; try apply pres_nc_refl; try apply transfer_pres_nc.
    (* M3, M5 e M6: o chamado executa na conta [m_to m], que tem código. *)
    all: match goal with
         | Hc : call _ _ _ _ _ _ = Ok _ |- _ => apply IHc in Hc; simpl in Hc
         | Hc : exec_s _ _ _ _ _ _ _ = Ok _ |- _ => apply IHs in Hc; simpl in Hc
         end;
      eapply pres_nc_trans; [apply transfer_pres_nc|];
      eapply pres_callee; [|eassumption]; now apply transfer_has_code.
Qed.

Corollary msg_pres_nc : forall P n m st lg r st' lg',
  msg_c P n m st lg = Ok (r, st', lg') -> pres_nc st st'.
Proof. intros P n. apply (locality P n). Qed.
