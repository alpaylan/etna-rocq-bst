(* etna-rocq-bst insert_2. S = insert(k, v, t); Sb = RE.bst.gen.Sb_insert_2, Sf = RE.bst.gen.Sf;
   valid x = isBST t; P = InsertPost (every k2) ∧ InsertModel; b = Pred.member (= hits). *)
From Coq Require Import List Arith Lia Bool.
From QuickChick Require Import QuickChick.
From RE.bst.gen Require Import Base.
From RE.bst.gen Require Sf SpecSf Sb_insert_2 SpecSb_insert_2.
From RE.bst Require Import BstLib BstSf.
From RE.bst.insert_2 Require Import Pred.
Module Sb := Sb_insert_2.
Module SpecSb := SpecSb_insert_2.

Definition valid (x : Input) : Prop := SpecSf.isBST x.(t) = true.

Definition P_sb (x : Input) : Prop :=
  (forall k2, SpecSb.prop_InsertPost x.(t) x.(k) k2 x.(v) <> Some false) /\
  SpecSb.prop_InsertModel x.(t) x.(k) x.(v) <> Some false.
Definition P_sf (x : Input) : Prop :=
  (forall k2, SpecSf.prop_InsertPost x.(t) x.(k) k2 x.(v) <> Some false) /\
  SpecSf.prop_InsertModel x.(t) x.(k) x.(v) <> Some false.

Lemma impBB_sb b c : SpecSb.impliesBB b c = if b then Some c else None.
Proof. destruct b; reflexivity. Qed.

Lemma finds_with_find k0 v0 t0 : finds_with k0 v0 t0 = true <-> Sf.find k0 t0 = Some v0.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [split; discriminate|].
  destruct (k0 <? k'); auto. destruct (k' <? k0); auto.
  rewrite Nat.eqb_eq. split; [intros ->|injection 1]; auto.
Qed.

Lemma finds_with_insert k0 v0 t0 : finds_with k0 v0 t0 = true -> Sf.insert k0 v0 t0 = t0.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [discriminate|].
  destruct (k0 <? k'); [intros H; now rewrite IHl|].
  destruct (k' <? k0); [intros H; now rewrite IHr|].
  rewrite Nat.eqb_eq. intros ->. reflexivity.
Qed.

(* BUG SOUNDNESS: valid ∧ b ⇒ an InsertPost instance fails on Sb, at k or a key of t. *)
Lemma bug_gen k0 v0 t0 : Bst t0 -> hits k0 v0 t0 = true ->
  exists k2, (k2 = k0 \/ InT k2 t0) /\
    Sf.find k2 (Sb.insert k0 v0 t0) <> (if k0 =? k2 then Some v0 else Sf.find k2 t0).
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [discriminate|].
  intros (Hl & Hr & Bl & Br) H.
  destruct (Nat.ltb_spec k0 k').
  - destruct (IHl Bl H) as [k2 [Hk2 Hne]]. exists k2. split; [tauto|].
    assert (k2 < k') by (destruct Hk2 as [->|Hk2]; [lia|rewrite ForallT_In in Hl; apply Hl, Hk2]).
    simpl. destruct (Nat.ltb_spec k2 k'); [|lia]. exact Hne.
  - destruct (Nat.ltb_spec k' k0); [|discriminate].
    destruct (Nat.eqb_spec v' v0) as [->|Hv]; simpl in H.
    + (* the right subtree misses (k0, v0): InsertPost at k2 = k0 *)
      exists k0. split; [auto|]. rewrite Nat.eqb_refl. simpl.
      destruct (Nat.ltb_spec k0 k'); [lia|]. destruct (Nat.ltb_spec k' k0); [|lia].
      intros Hf. apply finds_with_find in Hf. rewrite Hf in H. discriminate.
    + (* the node k' gets value v0: InsertPost at k2 = k' *)
      exists k'. split; [simpl; auto|]. destruct (Nat.eqb_spec k0 k'); [lia|]. simpl.
      rewrite Nat.ltb_irrefl. congruence.
Qed.

Theorem bug_soundness x : valid x -> member x = true ->
  exists k2, (k2 = x.(k) \/ InT k2 x.(t)) /\ SpecSb.prop_InsertPost x.(t) x.(k) k2 x.(v) = Some false.
Proof.
  intros Hv Hm. pose proof Hv as B. unfold valid in B. rewrite isBST_Bst in B.
  destruct (bug_gen _ _ _ B Hm) as [k2 [Hk2 Hne]]. exists k2. split; auto.
  unfold SpecSb.prop_InsertPost, SpecSb.implies. rewrite impBB_sb.
  change (SpecSb.isBST x.(t)) with (SpecSf.isBST x.(t)). rewrite Hv. f_equal.
  apply dec_false. change Sb.find with Sf.find. exact Hne.
Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> ~ P_sb x.
Proof.
  intros Hv Hm [HP _]. destruct (bug_soundness x Hv Hm) as [k2 [_ H]]. exact (HP k2 H).
Qed.

(* FIX SOUNDNESS: ¬b ⇒ Sb = Sf (validity not needed). *)
Lemma fix_gen k0 v0 t0 : hits k0 v0 t0 = false -> Sb.insert k0 v0 t0 = Sf.insert k0 v0 t0.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [reflexivity|].
  destruct (k0 <? k'); [intros H; now rewrite IHl|].
  destruct (Nat.ltb_spec k' k0); [|reflexivity].
  rewrite orb_false_iff, !negb_false_iff, Nat.eqb_eq. intros [-> Hf].
  rewrite finds_with_insert by exact Hf. reflexivity.
Qed.

Theorem fix_soundness x : member x = false -> Sb.insert x.(k) x.(v) x.(t) = Sf.insert x.(k) x.(v) x.(t).
Proof. apply fix_gen. Qed.

Theorem fix_correctness x : valid x -> member x = true ->
  (forall k2, SpecSf.prop_InsertPost x.(t) x.(k) k2 x.(v) = Some true) /\
  SpecSf.prop_InsertModel x.(t) x.(k) x.(v) = Some true.
Proof.
  intros Hv _. unfold valid in Hv. rewrite isBST_Bst in Hv.
  split; [intros k2; apply sf_insert_post|apply sf_insert_model]; auto.
Qed.

Theorem fix_correctness_P x : valid x -> member x = true -> P_sf x.
Proof.
  intros Hv Hm. destruct (fix_correctness x Hv Hm) as [H1 H2].
  split; [intros k2; rewrite H1|rewrite H2]; discriminate.
Qed.

(* EXACT FOOTPRINT, r = ¬b. *)
Lemma prop_congr t0 k0 k2 v0 :
  Sb.insert k0 v0 t0 = Sf.insert k0 v0 t0 ->
  SpecSb.prop_InsertPost t0 k0 k2 v0 = SpecSf.prop_InsertPost t0 k0 k2 v0.
Proof.
  intros H. unfold SpecSb.prop_InsertPost, SpecSf.prop_InsertPost. rewrite H. reflexivity.
Qed.

Theorem footprint_sound x : valid x -> member x = false ->
  Sb.insert x.(k) x.(v) x.(t) = Sf.insert x.(k) x.(v) x.(t).
Proof. intros _. apply fix_soundness. Qed.

Theorem footprint_exact x : valid x -> member x = true ->
  Sb.insert x.(k) x.(v) x.(t) <> Sf.insert x.(k) x.(v) x.(t).
Proof.
  intros Hv Hm Heq. destruct (bug_soundness x Hv Hm) as [k2 [_ Hb]].
  rewrite prop_congr in Hb by exact Heq.
  rewrite (proj1 (fix_correctness x Hv Hm) k2) in Hb. discriminate.
Qed.
