(* etna-rocq-bst delete_4. S = delete(k, t); Sb = RE.bst.gen.Sb_delete_4, Sf = RE.bst.gen.Sf;
   valid x = isBST t; P = DeletePost (every k2) ∧ DeleteModel (the direct properties, as in the
   Lean proof); b = Pred.member. *)
From Coq Require Import List Arith Lia Bool.
From QuickChick Require Import QuickChick.
From RE.bst.gen Require Import Base.
From RE.bst.gen Require Sf SpecSf Sb_delete_4 SpecSb_delete_4.
From RE.bst Require Import BstLib BstSf.
From RE.bst.delete_4 Require Import Pred.
Module Sb := Sb_delete_4.
Module SpecSb := SpecSb_delete_4.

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

Lemma sb_delete_InT k0 t0 x0 : InT x0 (Sb.delete k0 t0) -> InT x0 t0.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [tauto|]. intros H.
  destruct (k0 <? k'); [right; left; auto|]. destruct (k' <? k0); [right; right; auto|].
  assert (Hj := join_ForallT (fun y => InT y l \/ InT y r) l r).
  rewrite !ForallT_In in Hj. change Sb.join with Sf.join in H.
  destruct (Hj (fun y Hy => or_introl Hy) (fun y Hy => or_intror Hy) x0 H); auto.
Qed.

(* BUG SOUNDNESS: valid ∧ b ⇒ DeletePost fails on Sb at the root key. *)
Theorem bug_soundness x : valid x -> member x = true ->
  exists k2, InT k2 x.(t) /\ SpecSb.prop_DeletePost x.(t) x.(k) k2 = Some false.
Proof.
  intros Hv Hm. pose proof Hv as B. unfold valid in B. rewrite isBST_Bst in B.
  destruct x as [k0 [|l k' v' r]]; unfold member in Hm; simpl in *; [discriminate|].
  rewrite negb_true_iff, Nat.eqb_neq in Hm. destruct B as (Hl & Hr & Bl & Br).
  exists k'. split; [auto|]. apply post_false; [exact Hv|]. simpl.
  destruct (Nat.eqb_spec k0 k'); [congruence|]. rewrite Nat.ltb_irrefl.
  rewrite find_notin; [discriminate|]. rewrite ForallT_In in Hl, Hr.
  destruct (Nat.ltb_spec k0 k') as [Hlt|Hge].
  - intros Hin. apply sb_delete_InT in Hin. specialize (Hl _ Hin). lia.
  - destruct (Nat.ltb_spec k' k0) as [Hlt'|Hge']; [|lia].
    intros Hin. apply sb_delete_InT in Hin. specialize (Hr _ Hin). lia.
Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> ~ P_sb x.
Proof.
  intros Hv Hm [HP _]. destruct (bug_soundness x Hv Hm) as [k2 [_ H]]. exact (HP k2 H).
Qed.

(* FIX SOUNDNESS: ¬b ⇒ Sb = Sf (validity not needed). *)
Theorem fix_soundness x : member x = false -> Sb.delete x.(k) x.(t) = Sf.delete x.(k) x.(t).
Proof.
  destruct x as [k0 [|l k' v' r]]; unfold member; simpl; [reflexivity|].
  rewrite negb_false_iff, Nat.eqb_eq. intros ->. rewrite Nat.ltb_irrefl. reflexivity.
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
  destruct Hb as [k2 [_ Hb]].
  rewrite prop_congr in Hb by exact Heq.
  rewrite (proj1 (fix_correctness x Hv Hm) k2) in Hb. discriminate.
Qed.
