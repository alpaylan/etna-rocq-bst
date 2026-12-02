(* etna-rocq-bst insert_3. S = insert(k, v, t); Sb = RE.bst.gen.Sb_insert_3, Sf = RE.bst.gen.Sf;
   valid x = isBST t; P = InsertPost (every k2) ∧ InsertModel; b = Pred.member. *)
From Coq Require Import List Arith Lia Bool.
From QuickChick Require Import QuickChick.
From RE.bst.gen Require Import Base.
From RE.bst.gen Require Sf SpecSf Sb_insert_3 SpecSb_insert_3.
From RE.bst Require Import BstLib BstSf.
From RE.bst.insert_3 Require Import Pred.
Module Sb := Sb_insert_3.
Module SpecSb := SpecSb_insert_3.

Definition valid (x : Input) : Prop := SpecSf.isBST x.(t) = true.

Definition P_sb (x : Input) : Prop :=
  (forall k2, SpecSb.prop_InsertPost x.(t) x.(k) k2 x.(v) <> Some false) /\
  SpecSb.prop_InsertModel x.(t) x.(k) x.(v) <> Some false.
Definition P_sf (x : Input) : Prop :=
  (forall k2, SpecSf.prop_InsertPost x.(t) x.(k) k2 x.(v) <> Some false) /\
  SpecSf.prop_InsertModel x.(t) x.(k) x.(v) <> Some false.

Lemma impBB_sb b c : SpecSb.impliesBB b c = if b then Some c else None.
Proof. destruct b; reflexivity. Qed.

(* On b, the buggy insert returns t unchanged, and t binds k to another value. *)
Lemma member_gen k0 v0 t0 : stored_with_other_value k0 v0 t0 = true ->
  Sb.insert k0 v0 t0 = t0 /\ exists w, Sf.find k0 t0 = Some w /\ w <> v0.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [discriminate|].
  destruct (k0 <? k'); [intros H; destruct (IHl H) as [-> ?]; auto|].
  destruct (k' <? k0); [intros H; destruct (IHr H) as [-> ?]; auto|].
  rewrite negb_true_iff, Nat.eqb_neq. intros H. split; [reflexivity|eauto].
Qed.

(* BUG SOUNDNESS: valid ∧ b ⇒ InsertPost fails on Sb at k2 = k. *)
Theorem bug_soundness x : valid x -> member x = true ->
  SpecSb.prop_InsertPost x.(t) x.(k) x.(k) x.(v) = Some false.
Proof.
  intros Hv Hm. destruct (member_gen _ _ _ Hm) as [Hi [w [Hw Hne]]].
  unfold SpecSb.prop_InsertPost, SpecSb.implies. rewrite impBB_sb.
  change (SpecSb.isBST x.(t)) with (SpecSf.isBST x.(t)). rewrite Hv. f_equal.
  apply dec_false. change Sb.find with Sf.find. rewrite Hi, Nat.eqb_refl, Hw. congruence.
Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> ~ P_sb x.
Proof. intros Hv Hm [HP _]. exact (HP _ (bug_soundness x Hv Hm)). Qed.

(* FIX SOUNDNESS: ¬b ⇒ Sb = Sf (validity not needed). *)
Theorem fix_soundness x : member x = false -> Sb.insert x.(k) x.(v) x.(t) = Sf.insert x.(k) x.(v) x.(t).
Proof.
  destruct x as [k0 v0 t0]. unfold member; simpl.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [reflexivity|].
  destruct (k0 <? k'); [intros H; now rewrite IHl|].
  destruct (k' <? k0); [intros H; now rewrite IHr|].
  rewrite negb_false_iff, Nat.eqb_eq. intros ->. reflexivity.
Qed.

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
  intros Hv Hm Heq. pose proof (bug_soundness x Hv Hm) as Hb.
  rewrite prop_congr in Hb by exact Heq.
  rewrite (proj1 (fix_correctness x Hv Hm) x.(k)) in Hb. discriminate.
Qed.
