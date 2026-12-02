(* etna-rocq-bst union_6. S = union(t1, t2) (= union_ t1 t2 fuel); Sb = RE.bst.gen.Sb_union_6,
   Sf = RE.bst.gen.Sf; valid x = isBST t1 ∧ isBST t2; P = UnionValid ∧ UnionPost (every k) ∧
   UnionModel (the direct properties, as in the Lean proof); b = Pred.member.
   Fuel: the workload's union runs union_ with `Axiom fuel`; the claims assume size t1 < fuel
   (Lean: size t1 < FUEL = 10000). The `_f` lemmas hold for every explicit fuel f > size t1. *)
From Coq Require Import List Arith Lia Bool.
From QuickChick Require Import QuickChick.
From RE.bst.gen Require Import Base.
From RE.bst.gen Require Sf SpecSf Sb_union_6 SpecSb_union_6.
From RE.bst Require Import BstLib BstSf BstUnion.
From RE.bst.union_6 Require Import Pred.
Module Sb := Sb_union_6.
Module SpecSb := SpecSb_union_6.

Definition valid (x : Input) : Prop := SpecSf.isBST x.(t1) && SpecSf.isBST x.(t2) = true.

Definition P_sb (x : Input) : Prop :=
  SpecSb.prop_UnionValid x.(t1) x.(t2) <> Some false /\
  (forall k, SpecSb.prop_UnionPost x.(t1) x.(t2) k <> Some false) /\
  SpecSb.prop_UnionModel x.(t1) x.(t2) <> Some false.
Definition P_sf (x : Input) : Prop :=
  SpecSf.prop_UnionValid x.(t1) x.(t2) <> Some false /\
  (forall k, SpecSf.prop_UnionPost x.(t1) x.(t2) k <> Some false) /\
  SpecSf.prop_UnionModel x.(t1) x.(t2) <> Some false.

(* P on either side is PU of that side's output (conversion: the Spec copies are textual). *)
Lemma P_sb_PU x : P_sb x <-> PU x.(t1) x.(t2) (Sb.union x.(t1) x.(t2)). Proof. reflexivity. Qed.
Lemma P_sf_PU x : P_sf x <-> PU x.(t1) x.(t2) (Sf.union x.(t1) x.(t2)). Proof. reflexivity. Qed.
Lemma sb_UV t1 t2 : SpecSb.prop_UnionValid t1 t2 = UV t1 t2 (Sb.union t1 t2). Proof. reflexivity. Qed.

Lemma valid_B x : valid x -> Bst x.(t1) /\ Bst x.(t2).
Proof. unfold valid. rewrite andb_true_iff, !isBST_Bst. tauto. Qed.

Notation U := Sb.union_.
Notation UF := Sf.union_.

Lemma all_gt_iff t0 k0 : all_gt t0 k0 = true <-> ForallT (fun x => k0 < x) t0.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [tauto|].
  rewrite !andb_true_iff, Nat.ltb_lt, IHl, IHr. tauto.
Qed.

Lemma all_lt_iff t0 k0 : all_lt t0 k0 = true <-> ForallT (fun x => x < k0) t0.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [tauto|].
  rewrite !andb_true_iff, Nat.ltb_lt, IHl, IHr. tauto.
Qed.

Lemma U_0 a b : U a b 0 = E. Proof. destruct a; reflexivity. Qed.

Lemma U_ForallT P a b f : ForallT P a -> ForallT P b -> ForallT P (U a b f).
Proof.
  revert a b. induction f as [|f IH]; intros a b Ha Hb; [rewrite U_0; exact I|].
  destruct a as [|l1 k1 v1 r1]; [exact Hb|]. destruct b as [|l2 k2 v2 r2]; [exact Ha|].
  simpl in *. intuition.
Qed.

Lemma U_ForallT_inv P a : forall b f, size a < f -> ForallT P (U a b f) -> ForallT P a /\ ForallT P b.
Proof.
  induction a as [|l1 _ k1 v1 r1 IH]; intros b f Hf H; destruct f as [|f]; simpl in Hf; try lia.
  - split; [exact I|exact H].
  - destruct b as [|l2 k2 v2 r2]; [split; [exact H|exact I]|].
    simpl in H. destruct H as (H1 & H2 & H3 & H4 & H5).
    destruct (IH l2 f ltac:(lia) H4). simpl. tauto.
Qed.

Lemma U_FT_iff P a b f : size a < f -> (ForallT P (U a b f) <-> ForallT P a /\ ForallT P b).
Proof. intros Hf. split; [apply U_ForallT_inv; auto|intros []; apply U_ForallT; auto]. Qed.

(* Sb's output is a BST exactly when the predicate's `buggy_union_ok` holds. *)
Lemma U_bst a : forall b f, Bst a -> Bst b -> size a < f -> (Bst (U a b f) <-> buggy_union_ok a b = true).
Proof.
  induction a as [|l1 _ k1 v1 r1 IH]; intros b f Ba Bb Hf; destruct f as [|f]; simpl in Hf; try lia.
  - simpl. split; auto.
  - destruct b as [|l2 k2 v2 r2]; [simpl; split; auto|].
    change (U (T l1 k1 v1 r1) (T l2 k2 v2 r2) (S f)) with (T l1 k1 v1 (T (U r1 l2 f) k2 v2 r2)).
    change (buggy_union_ok (T l1 k1 v1 r1) (T l2 k2 v2 r2))
      with (all_gt (T l2 k2 v2 r2) k1 && all_lt r1 k2 && buggy_union_ok r1 l2).
    rewrite !andb_true_iff, all_gt_iff, all_lt_iff.
    destruct Ba as (Hl1 & Hr1 & Bl1 & Br1). destruct Bb as (Hl2 & Hr2 & Bl2 & Br2).
    rewrite <- (IH l2 f Br1 Bl2 ltac:(lia)).
    simpl. rewrite !U_FT_iff by lia. intuition.
Qed.

Lemma U_find a : forall b f, Bst a -> Bst b -> size a < f -> buggy_union_ok a b = true ->
  forall k0, Sf.find k0 (U a b f) = usem a b k0.
Proof.
  unfold usem.
  induction a as [|l1 _ k1 v1 r1 IH]; intros b f Ba Bb Hf Hok k0; destruct f as [|f]; simpl in Hf; try lia.
  - reflexivity.
  - destruct b as [|l2 k2 v2 r2].
    { change (U (T l1 k1 v1 r1) E (S f)) with (T l1 k1 v1 r1). destruct (Sf.find k0 (T l1 k1 v1 r1)); reflexivity. }
    change (U (T l1 k1 v1 r1) (T l2 k2 v2 r2) (S f)) with (T l1 k1 v1 (T (U r1 l2 f) k2 v2 r2)).
    change (buggy_union_ok (T l1 k1 v1 r1) (T l2 k2 v2 r2))
      with (all_gt (T l2 k2 v2 r2) k1 && all_lt r1 k2 && buggy_union_ok r1 l2) in Hok.
    rewrite !andb_true_iff, all_gt_iff, all_lt_iff in Hok. destruct Hok as [[Hgt Hlt] Hok].
    pose proof Ba as Ba'. pose proof Bb as Bb'.
    destruct Ba as (Hl1 & Hr1 & Bl1 & Br1). destruct Bb as (Hl2 & Hr2 & Bl2 & Br2).
    specialize (IH l2 f Br1 Bl2 ltac:(lia) Hok k0).
    destruct Hgt as (Hk12 & Hgl2 & Hgr2).
    assert (N_l2 : k0 <= k1 -> Sf.find k0 l2 = None).
    { intros. apply find_notin. intros Hin. rewrite ForallT_In in Hgl2. specialize (Hgl2 _ Hin). lia. }
    assert (N_r2 : k0 <= k1 -> Sf.find k0 r2 = None).
    { intros. apply find_notin. intros Hin. rewrite ForallT_In in Hgr2. specialize (Hgr2 _ Hin). lia. }
    assert (Nr1 : k2 <= k0 -> Sf.find k0 r1 = None).
    { intros. apply find_notin. intros Hin. rewrite ForallT_In in Hlt. specialize (Hlt _ Hin). lia. }
    simpl.
    destruct (Nat.ltb_spec k0 k1).
    + destruct (Nat.ltb_spec k0 k2); [|lia]. rewrite N_l2 by lia. destruct (Sf.find k0 l1); reflexivity.
    + destruct (Nat.ltb_spec k1 k0); [|reflexivity].
      destruct (Nat.ltb_spec k0 k2); [exact IH|].
      rewrite Nr1 by lia. destruct (Nat.ltb_spec k2 k0); reflexivity.
Qed.

(* ---- BUG SOUNDNESS: valid ∧ b ⇒ UnionValid fails on Sb. ---- *)
Theorem bug_soundness_f x f : valid x -> member x = true -> size x.(t1) < f ->
  ~ Bst (U x.(t1) x.(t2) f).
Proof.
  intros Hv Hm Hf. destruct (valid_B x Hv) as [B1 B2].
  rewrite U_bst by auto. unfold member in Hm. rewrite negb_true_iff in Hm. congruence.
Qed.

Theorem bug_soundness x : valid x -> member x = true -> size x.(t1) < fuel ->
  SpecSb.prop_UnionValid x.(t1) x.(t2) = Some false.
Proof.
  intros Hv Hm Hf. destruct (valid_B x Hv) as [B1 B2].
  rewrite sb_UV, UV_false by auto. apply bug_soundness_f; auto.
Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> size x.(t1) < fuel -> ~ P_sb x.
Proof. intros Hv Hm Hf [HV _]. exact (HV (bug_soundness x Hv Hm Hf)). Qed.

(* ---- FIX SOUNDNESS, refined: ¬b ⇒ α(Sb) = α(Sf), α = (toList, isBST). Plain Sb = Sf fails
   (see `collateral`), so this is the claim; P factors through α (BstUnion.P_factors). ---- *)
Theorem refined_fix_soundness_f x f : valid x -> member x = false -> size x.(t1) < f ->
  alpha (U x.(t1) x.(t2) f) = alpha (UF x.(t1) x.(t2) f).
Proof.
  intros Hv Hm Hf. destruct (valid_B x Hv) as [B1 B2].
  unfold member in Hm. rewrite negb_false_iff in Hm.
  destruct (sf_union_sem _ _ f B1 B2 Hf) as [BF FF].
  apply (alpha_of_sem _ _ x.(t1) x.(t2)); auto.
  - apply U_bst; auto.
  - apply U_find; auto.
Qed.

Theorem refined_fix_soundness x : valid x -> member x = false -> size x.(t1) < fuel ->
  alpha (Sb.union x.(t1) x.(t2)) = alpha (Sf.union x.(t1) x.(t2)).
Proof. apply refined_fix_soundness_f. Qed.

Theorem fix_soundness_P x : valid x -> member x = false -> size x.(t1) < fuel -> (P_sb x <-> P_sf x).
Proof.
  intros Hv Hm Hf. destruct (valid_B x Hv) as [B1 B2].
  rewrite P_sb_PU, P_sf_PU. apply P_factors; auto. apply refined_fix_soundness; auto.
Qed.

(* ---- FIX CORRECTNESS: valid ∧ b ⇒ P on Sf. ---- *)
Theorem fix_correctness x : valid x -> member x = true -> size x.(t1) < fuel ->
  SpecSf.prop_UnionValid x.(t1) x.(t2) = Some true /\
  (forall k, SpecSf.prop_UnionPost x.(t1) x.(t2) k = Some true) /\
  SpecSf.prop_UnionModel x.(t1) x.(t2) = Some true.
Proof.
  intros Hv _ Hf. destruct (valid_B x Hv) as [B1 B2].
  repeat split; [apply sf_union_valid|intros; apply sf_union_post|apply sf_union_model]; auto.
Qed.

Theorem fix_correctness_P x : valid x -> member x = true -> size x.(t1) < fuel -> P_sf x.
Proof.
  intros Hv Hm Hf. destruct (fix_correctness x Hv Hm Hf) as (H1 & H2 & H3).
  repeat split; [rewrite H1| intros k; rewrite H2 |rewrite H3]; discriminate.
Qed.

(* ---- EXACT FOOTPRINT: r = Agree (the Lean r). ---- *)
Definition Agree (a b : Tree) : Prop :=
  match a, b with
  | E, _ => True
  | T _ _ _ _, E => True
  | T _ k1 _ r1, T _ _ _ _ => r1 = E /\ ForallT (fun j => k1 < j) b
  end.

Lemma below_gt k0 t0 : ForallT (fun j => k0 < j) t0 -> Sf.below k0 t0 = E.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [reflexivity|]. intros (H1 & H2 & H3).
  destruct (Nat.leb_spec k0 k'); [auto|lia].
Qed.

Lemma above_gt_id k0 t0 : ForallT (fun j => k0 < j) t0 -> Sf.above k0 t0 = t0.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [reflexivity|]. intros (H1 & H2 & H3).
  destruct (Nat.leb_spec k' k0); [lia|]. now rewrite IHl.
Qed.

Lemma UF_E_r a f : 0 < f -> UF a E f = a.
Proof. destruct f; [lia|]. destruct a; reflexivity. Qed.

Lemma agree_iff_f a b f : Bst a -> Bst b -> size a < f -> (U a b f = UF a b f <-> Agree a b).
Proof.
  intros Ba Bb Hf. destruct f as [|f]; [lia|].
  destruct a as [|l1 k1 v1 r1]; [simpl; tauto|]. destruct b as [|l2 k2 v2 r2]; [simpl; tauto|].
  simpl in Hf.
  change (U (T l1 k1 v1 r1) (T l2 k2 v2 r2) (S f)) with (T l1 k1 v1 (T (U r1 l2 f) k2 v2 r2)).
  change (UF (T l1 k1 v1 r1) (T l2 k2 v2 r2) (S f))
    with (T (UF l1 (Sf.below k1 (T l2 k2 v2 r2)) f) k1 v1 (UF r1 (Sf.above k1 (T l2 k2 v2 r2)) f)).
  simpl Agree. split.
  - intros Heq.
    assert (HB : Bst (T l1 k1 v1 (T (U r1 l2 f) k2 v2 r2))).
    { rewrite Heq. apply (union_correct (T l1 k1 v1 r1) (T l2 k2 v2 r2) (S f)); simpl; auto; lia. }
    change (T l1 k1 v1 (T (U r1 l2 f) k2 v2 r2)) with (U (T l1 k1 v1 r1) (T l2 k2 v2 r2) (S f)) in HB.
    rewrite U_bst in HB by (simpl; auto; lia).
    change (buggy_union_ok (T l1 k1 v1 r1) (T l2 k2 v2 r2))
      with (all_gt (T l2 k2 v2 r2) k1 && all_lt r1 k2 && buggy_union_ok r1 l2) in HB.
    rewrite !andb_true_iff, all_gt_iff, all_lt_iff in HB. destruct HB as [[Hgt Hlt] _].
    split; [|exact Hgt].
    rewrite (above_gt_id _ _ Hgt) in Heq. injection Heq as _ Hr.
    destruct r1 as [|rl kr vr rr]; [reflexivity|].
    destruct f as [|f]; [simpl in Hf; lia|].
    simpl in Hr. injection Hr as _ Hk _ _. simpl in Hlt. lia.
  - intros [-> Hgt]. change (ForallT (fun j => k1 < j) (T l2 k2 v2 r2)) in Hgt.
    rewrite (below_gt _ _ Hgt), (above_gt_id _ _ Hgt).
    rewrite UF_E_r by lia. destruct f as [|f]; [lia|]. reflexivity.
Qed.

Theorem footprint_iff x : valid x -> size x.(t1) < fuel ->
  (Sb.union x.(t1) x.(t2) = Sf.union x.(t1) x.(t2) <-> Agree x.(t1) x.(t2)).
Proof. intros Hv Hf. destruct (valid_B x Hv). apply agree_iff_f; auto. Qed.

Theorem footprint_sound x : valid x -> size x.(t1) < fuel -> Agree x.(t1) x.(t2) ->
  Sb.union x.(t1) x.(t2) = Sf.union x.(t1) x.(t2).
Proof. intros Hv Hf. apply footprint_iff; auto. Qed.

Theorem footprint_exact x : valid x -> size x.(t1) < fuel -> ~ Agree x.(t1) x.(t2) ->
  Sb.union x.(t1) x.(t2) <> Sf.union x.(t1) x.(t2).
Proof. intros Hv Hf Hr Heq. apply Hr, footprint_iff; auto. Qed.

(* b ⊆ F (every member changes), and F ∖ b ≠ ∅ (collateral change, invisible to P). *)
Theorem member_changes x : valid x -> size x.(t1) < fuel -> member x = true ->
  Sb.union x.(t1) x.(t2) <> Sf.union x.(t1) x.(t2).
Proof.
  intros Hv Hf Hm Heq. apply (bug_soundness_P x Hv Hm Hf).
  rewrite P_sb_PU, Heq, <- P_sf_PU. apply fix_correctness_P; auto.
Qed.

Definition collateral_x : Input := {| t1 := T E 0 0 (T E 1 0 E); t2 := T E 2 0 E |}.

Theorem collateral : valid collateral_x /\ member collateral_x = false /\
  forall f, size collateral_x.(t1) < f -> U collateral_x.(t1) collateral_x.(t2) f <> UF collateral_x.(t1) collateral_x.(t2) f.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. intros f Hf.
  rewrite agree_iff_f by (simpl; auto; lia). simpl. intros [H _]. discriminate.
Qed.
