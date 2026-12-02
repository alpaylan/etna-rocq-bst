(* etna-rocq-bst delete_5. S = delete(k, t); Sb = RE.bst.gen.Sb_delete_5, Sf = RE.bst.gen.Sf;
   valid x = isBST t; P = DeletePost (every k2) ∧ DeleteModel (the direct properties, as in the
   Lean proof); b = Pred.member. *)
From Coq Require Import List Arith Lia Bool.
From QuickChick Require Import QuickChick.
From RE.bst.gen Require Import Base.
From RE.bst.gen Require Sf SpecSf Sb_delete_5 SpecSb_delete_5.
From RE.bst Require Import BstLib BstSf.
From RE.bst.delete_5 Require Import Pred.
Module Sb := Sb_delete_5.
Module SpecSb := SpecSb_delete_5.

Definition valid (x : Input) : Prop := SpecSf.isBST x.(t) = true.

Definition P_sb (x : Input) : Prop :=
  (forall k2, SpecSb.prop_DeletePost x.(t) x.(k) k2 <> Some false) /\
  SpecSb.prop_DeleteModel x.(t) x.(k) <> Some false.
Definition P_sf (x : Input) : Prop :=
  (forall k2, SpecSf.prop_DeletePost x.(t) x.(k) k2 <> Some false) /\
  SpecSf.prop_DeleteModel x.(t) x.(k) <> Some false.

Lemma impBB_sb b c : SpecSb.impliesBB b c = if b then Some c else None.
Proof. destruct b; reflexivity. Qed.

Lemma post_false t0 k0 k2 : SpecSf.isBST t0 = true ->
  Sf.find k2 (Sb.delete k0 t0) <> (if k0 =? k2 then None else Sf.find k2 t0) ->
  SpecSb.prop_DeletePost t0 k0 k2 = Some false.
Proof.
  intros Hv Hne. unfold SpecSb.prop_DeletePost, SpecSb.implies. rewrite impBB_sb.
  change (SpecSb.isBST t0) with (SpecSf.isBST t0). rewrite Hv. f_equal.
  apply dec_false. change Sb.find with Sf.find. exact Hne.
Qed.

Lemma contains_InT t0 k0 : contains t0 k0 = true <-> InT k0 t0.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [split; [discriminate|tauto]|].
  rewrite !orb_true_iff, IHl, IHr, Nat.eqb_eq. intuition.
Qed.

Lemma sb_delete_notin k0 t0 : ~ InT k0 t0 -> Sb.delete k0 t0 = t0.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [reflexivity|]. intros H.
  destruct (Nat.ltb_spec k' k0); [rewrite IHl by tauto; reflexivity|].
  destruct (Nat.ltb_spec k0 k'); [rewrite IHr by tauto; reflexivity|].
  exfalso; apply H; left; lia.
Qed.

Lemma sf_delete_notin k0 t0 : ~ InT k0 t0 -> Sf.delete k0 t0 = t0.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [reflexivity|]. intros H.
  destruct (Nat.ltb_spec k0 k'); [rewrite IHl by tauto; reflexivity|].
  destruct (Nat.ltb_spec k' k0); [rewrite IHr by tauto; reflexivity|].
  exfalso; apply H; left; lia.
Qed.

(* On b the buggy delete leaves t unchanged. *)
Lemma member_unchanged x : valid x -> member x = true -> Sb.delete x.(k) x.(t) = x.(t) /\ InT x.(k) x.(t).
Proof.
  intros Hv Hm. unfold valid in Hv. rewrite isBST_Bst in Hv.
  unfold member in Hm. apply andb_true_iff in Hm as [Hc Hroot]. apply contains_InT in Hc.
  split; [|exact Hc].
  destruct x as [k0 [|l k' v' r]]; simpl in *; [contradiction|].
  rewrite negb_true_iff, Nat.eqb_neq in Hroot.
  destruct Hv as (Hl & Hr & Bl & Br). rewrite ForallT_In in Hl, Hr.
  destruct Hc as [->|[Hc|Hc]]; [congruence| |].
  - specialize (Hl _ Hc). destruct (Nat.ltb_spec k' k0); [lia|].
    destruct (Nat.ltb_spec k0 k'); [|lia]. rewrite sb_delete_notin; [reflexivity|].
    intros Hin. specialize (Hr _ Hin). lia.
  - specialize (Hr _ Hc). destruct (Nat.ltb_spec k' k0); [|lia].
    rewrite sb_delete_notin; [reflexivity|]. intros Hin. specialize (Hl _ Hin). lia.
Qed.

(* BUG SOUNDNESS: valid ∧ b ⇒ DeletePost fails on Sb at k2 = k. *)
Theorem bug_soundness x : valid x -> member x = true ->
  SpecSb.prop_DeletePost x.(t) x.(k) x.(k) = Some false.
Proof.
  intros Hv Hm. destruct (member_unchanged x Hv Hm) as [Hu Hin].
  pose proof Hv as B. unfold valid in B. rewrite isBST_Bst in B.
  apply post_false; [exact Hv|]. rewrite Hu, Nat.eqb_refl.
  destruct (find_InT_some _ _ B Hin) as [w ->]. discriminate.
Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> ~ P_sb x.
Proof. intros Hv Hm [HP _]. exact (HP _ (bug_soundness x Hv Hm)). Qed.

(* FIX SOUNDNESS: ¬b ⇒ Sb = Sf (validity not needed). *)
Theorem fix_soundness x : member x = false -> Sb.delete x.(k) x.(t) = Sf.delete x.(k) x.(t).
Proof.
  destruct x as [k0 t0]. unfold member; simpl. intros H.
  destruct (contains t0 k0) eqn:Hc.
  - destruct t0 as [|l k' v' r]; simpl in H; [discriminate|].
    rewrite negb_false_iff, Nat.eqb_eq in H. subst. simpl. rewrite Nat.ltb_irrefl. reflexivity.
  - assert (Hn : ~ InT k0 t0) by (rewrite <- contains_InT; congruence).
    rewrite sb_delete_notin, sf_delete_notin by exact Hn. reflexivity.
Qed.

(* FIX CORRECTNESS: valid ∧ b ⇒ P on Sf (in fact on every valid input). *)
Theorem fix_correctness x : valid x -> member x = true ->
  (forall k2, SpecSf.prop_DeletePost x.(t) x.(k) k2 = Some true) /\
  SpecSf.prop_DeleteModel x.(t) x.(k) = Some true.
Proof.
  intros Hv _. unfold valid in Hv. rewrite isBST_Bst in Hv.
  split; [intros k2; apply sf_delete_post|apply sf_delete_model]; auto.
Qed.

Theorem fix_correctness_P x : valid x -> member x = true -> P_sf x.
Proof.
  intros Hv Hm. destruct (fix_correctness x Hv Hm) as [H1 H2].
  split; [intros k2; rewrite H1|rewrite H2]; discriminate.
Qed.

(* EXACT FOOTPRINT, r = ¬b. *)
Lemma prop_congr t0 k0 k2 :
  Sb.delete k0 t0 = Sf.delete k0 t0 -> SpecSb.prop_DeletePost t0 k0 k2 = SpecSf.prop_DeletePost t0 k0 k2.
Proof.
  intros H. unfold SpecSb.prop_DeletePost, SpecSf.prop_DeletePost. rewrite H. reflexivity.
Qed.

Theorem footprint_sound x : valid x -> member x = false -> Sb.delete x.(k) x.(t) = Sf.delete x.(k) x.(t).
Proof. intros _. apply fix_soundness. Qed.

Theorem footprint_exact x : valid x -> member x = true -> Sb.delete x.(k) x.(t) <> Sf.delete x.(k) x.(t).
Proof.
  intros Hv Hm Heq. pose proof (bug_soundness x Hv Hm) as Hb.
  rewrite prop_congr in Hb by exact Heq.
  rewrite (proj1 (fix_correctness x Hv Hm) x.(k)) in Hb. discriminate.
Qed.
