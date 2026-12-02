(* FIX CORRECTNESS, mutant-independent part: the correct code Sf satisfies every direct property
   used as P (InsertPost, InsertModel, DeletePost, DeleteModel, UnionValid, UnionPost,
   UnionModel) on every valid input. The per-mutant files restrict this to valid ∧ b. *)
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.bst.gen Require Import Base.
From RE.bst.gen Require Sf SpecSf.
From RE.bst Require Import BstLib.

Lemma impBB b c : SpecSf.impliesBB b c = if b then Some c else None.
Proof. destruct b; reflexivity. Qed.
Lemma impBO b c : SpecSf.impliesBO b c = if b then c else None.
Proof. destruct b; reflexivity. Qed.

Ltac sf_unfold :=
  unfold SpecSf.implies; rewrite ?impBB, ?impBO.

Lemma sf_insert_post t k k2 v : Bst t -> SpecSf.prop_InsertPost t k k2 v = Some true.
Proof.
  intros B. unfold SpecSf.prop_InsertPost. sf_unfold.
  rewrite (proj2 (isBST_Bst t) B). f_equal. apply dec_true. apply insert_find.
Qed.

Lemma sf_insert_model t k v : Bst t -> SpecSf.prop_InsertModel t k v = Some true.
Proof.
  intros B. unfold SpecSf.prop_InsertModel. sf_unfold.
  rewrite (proj2 (isBST_Bst t) B). f_equal. apply dec_true. apply insert_toList, B.
Qed.

Lemma sf_delete_post t k k2 : Bst t -> SpecSf.prop_DeletePost t k k2 = Some true.
Proof.
  intros B. unfold SpecSf.prop_DeletePost. sf_unfold.
  rewrite (proj2 (isBST_Bst t) B). f_equal. apply dec_true. apply delete_find, B.
Qed.

Lemma sf_delete_model t k : Bst t -> SpecSf.prop_DeleteModel t k = Some true.
Proof.
  intros B. unfold SpecSf.prop_DeleteModel. sf_unfold.
  rewrite (proj2 (isBST_Bst t) B). f_equal. apply dec_true. apply delete_toList, B.
Qed.

(* The union properties, for the fuelled recursion with any fuel f > size t1 ... *)
Lemma sf_union_props_f t1 t2 f : Bst t1 -> Bst t2 -> size t1 < f ->
  Bst (Sf.union_ t1 t2 f) /\
  (forall k, Sf.find k (Sf.union_ t1 t2 f) = match Sf.find k t1 with Some v => Some v | None => Sf.find k t2 end) /\
  toList (Sf.union_ t1 t2 f) = SpecSf.L_sort (SpecSf.L_unionBy (fun x y => x) (toList t1) (toList t2)).
Proof.
  intros B1 B2 Hf. destruct (union_correct t1 t2 f B1 B2 Hf) as [BU FU].
  repeat split; auto. apply union_toList; auto.
Qed.

(* ... and for the workload's `union` (fuel = the workload's `Axiom fuel`). *)
Lemma sf_union_valid t1 t2 : Bst t1 -> Bst t2 -> size t1 < fuel ->
  SpecSf.prop_UnionValid t1 t2 = Some true.
Proof.
  intros B1 B2 Hf. destruct (sf_union_props_f t1 t2 fuel B1 B2 Hf) as (BU & _ & _).
  unfold SpecSf.prop_UnionValid. sf_unfold.
  rewrite (proj2 (isBST_Bst t1) B1), (proj2 (isBST_Bst t2) B2). cbn [andb].
  unfold Sf.union. rewrite (proj2 (isBST_Bst _) BU). reflexivity.
Qed.

Lemma sf_union_post t1 t2 k : Bst t1 -> Bst t2 -> size t1 < fuel ->
  SpecSf.prop_UnionPost t1 t2 k = Some true.
Proof.
  intros B1 B2 Hf. destruct (sf_union_props_f t1 t2 fuel B1 B2 Hf) as (_ & FU & _).
  unfold SpecSf.prop_UnionPost. sf_unfold.
  rewrite (proj2 (isBST_Bst t1) B1). f_equal. unfold Sf.union. rewrite FU.
  destruct (Sf.find k t1); [apply dec_true; reflexivity|].
  destruct (Sf.find k t2); apply dec_true; reflexivity.
Qed.

Lemma sf_union_model t1 t2 : Bst t1 -> Bst t2 -> size t1 < fuel ->
  SpecSf.prop_UnionModel t1 t2 = Some true.
Proof.
  intros B1 B2 Hf. destruct (sf_union_props_f t1 t2 fuel B1 B2 Hf) as (_ & _ & TU).
  unfold SpecSf.prop_UnionModel. sf_unfold.
  rewrite (proj2 (isBST_Bst t1) B1), (proj2 (isBST_Bst t2) B2). cbn [andb].
  f_equal. apply dec_true. unfold Sf.union. exact TU.
Qed.
