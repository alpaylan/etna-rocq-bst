(* etna-rocq-bst insert_1. S = insert(k, v, t); Sb = RE.bst.gen.Sb_insert_1, Sf = RE.bst.gen.Sf;
   valid x = isBST t; P = InsertPost (every k2) ∧ InsertModel (the direct properties, as in the
   Lean proof); b = Pred.member. *)
From Coq Require Import List Arith Lia Bool.
From QuickChick Require Import QuickChick.
From RE.bst.gen Require Import Base.
From RE.bst.gen Require Sf SpecSf Sb_insert_1 SpecSb_insert_1.
From RE.bst Require Import BstLib BstSf.
From RE.bst.insert_1 Require Import Pred.
Module Sb := Sb_insert_1.
Module SpecSb := SpecSb_insert_1.

Definition valid (x : Input) : Prop := SpecSf.isBST x.(t) = true.

Definition P_sb (x : Input) : Prop :=
  (forall k2, SpecSb.prop_InsertPost x.(t) x.(k) k2 x.(v) <> Some false) /\
  SpecSb.prop_InsertModel x.(t) x.(k) x.(v) <> Some false.
Definition P_sf (x : Input) : Prop :=
  (forall k2, SpecSf.prop_InsertPost x.(t) x.(k) k2 x.(v) <> Some false) /\
  SpecSf.prop_InsertModel x.(t) x.(k) x.(v) <> Some false.

Lemma impBB_sb b c : SpecSb.impliesBB b c = if b then Some c else None.
Proof. destruct b; reflexivity. Qed.

(* A key of t other than k, when b holds. *)
Lemma member_key x : valid x -> member x = true -> exists k2, InT k2 x.(t) /\ k2 <> x.(k).
Proof.
  unfold valid. rewrite isBST_Bst.
  destruct x as [k v [|l k' v' r]]; unfold member; simpl; [discriminate|].
  intros (Hl & Hr & _) H. destruct (Nat.eqb_spec k' k); [|exists k'; auto].
  subst. destruct l as [|ll kl vl lr].
  - destruct r as [|rl kr vr rr]; simpl in H; [discriminate|].
    exists kr. simpl in Hr. split; [simpl; auto|lia].
  - exists kl. simpl in Hl. split; [simpl; auto|lia].
Qed.

Lemma sb_insert k v t0 : Sb.insert k v t0 = T E k v E.
Proof. destruct k, t0; reflexivity. Qed.

(* BUG SOUNDNESS: valid ∧ b ⇒ an InsertPost instance fails on Sb, at a key k2 of t. *)
Theorem bug_soundness x : valid x -> member x = true ->
  exists k2, InT k2 x.(t) /\ SpecSb.prop_InsertPost x.(t) x.(k) k2 x.(v) = Some false.
Proof.
  intros Hv Hm. destruct (member_key x Hv Hm) as [k2 [Hin Hne]].
  exists k2. split; auto.
  pose proof Hv as B. unfold valid in B. rewrite isBST_Bst in B.
  destruct (find_InT_some k2 _ B Hin) as [w Hw].
  unfold SpecSb.prop_InsertPost, SpecSb.implies. rewrite impBB_sb.
  change (SpecSb.isBST x.(t)) with (SpecSf.isBST x.(t)). rewrite Hv. f_equal.
  apply dec_false. rewrite sb_insert.
  change Sb.find with Sf.find. rewrite Hw.
  destruct (Nat.eqb_spec x.(k) k2); [lia|]. simpl.
  destruct (Nat.ltb_spec k2 x.(k)); [discriminate|].
  destruct (Nat.ltb_spec x.(k) k2); [discriminate|lia].
Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> ~ P_sb x.
Proof.
  intros Hv Hm [HP _]. destruct (bug_soundness x Hv Hm) as [k2 [_ H]]. exact (HP k2 H).
Qed.

(* FIX SOUNDNESS: ¬b ⇒ Sb = Sf (validity not needed). *)
Theorem fix_soundness x : member x = false -> Sb.insert x.(k) x.(v) x.(t) = Sf.insert x.(k) x.(v) x.(t).
Proof.
  rewrite sb_insert.
  destruct x as [k v [|l k' v' r]]; unfold member; simpl; [reflexivity|].
  destruct (Nat.eqb_spec k' k); [|discriminate].
  destruct l, r; simpl; try discriminate. intros _. subst.
  rewrite Nat.ltb_irrefl. reflexivity.
Qed.

(* FIX CORRECTNESS: valid ∧ b ⇒ P on Sf (in fact on every valid input). *)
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
