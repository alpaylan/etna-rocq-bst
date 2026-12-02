(* Shared part of the three union mutants: P as a function of the output u, the projection α,
   and the FACTORING LEMMA (on valid inputs, P depends on u only through α u). *)
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.bst.gen Require Import Base.
From RE.bst.gen Require Sf SpecSf.
From RE.bst Require Import BstLib BstSf.

Lemma some_eq (a b : bool) : Some a = Some b -> a = b.
Proof. congruence. Qed.

(* The three direct union properties of Spec.v, with `union t1 t2` replaced by an arbitrary
   output u. SpecSf.prop_UnionX t1 t2 = UX t1 t2 (Sf.union t1 t2) holds by conversion
   (`sf_UV` etc. below), and likewise for every Sb. *)
Definition UV (t1 t2 u : Tree) : option bool :=
  SpecSf.implies (SpecSf.isBST t1 && SpecSf.isBST t2) (SpecSf.isBST u).
Definition UP (t1 t2 u : Tree) (k : nat) : option bool :=
  SpecSf.implies (SpecSf.isBST t1)
    (let lhs := Sf.find k u in
     match Sf.find k t1 with
     | Some rhs => (lhs = Some rhs)?
     | None => match Sf.find k t2 with
               | Some rhs => (lhs = Some rhs)?
               | None => (lhs = None)?
               end
     end).
Definition UM (t1 t2 u : Tree) : option bool :=
  SpecSf.implies (SpecSf.isBST t1 && SpecSf.isBST t2)
    ((SpecSf.toList u = SpecSf.L_sort (SpecSf.L_unionBy (fun x y => x) (SpecSf.toList t1) (SpecSf.toList t2)))?).

Lemma sf_UV t1 t2 : SpecSf.prop_UnionValid t1 t2 = UV t1 t2 (Sf.union t1 t2). Proof. reflexivity. Qed.
Lemma sf_UP t1 t2 k : SpecSf.prop_UnionPost t1 t2 k = UP t1 t2 (Sf.union t1 t2) k. Proof. reflexivity. Qed.
Lemma sf_UM t1 t2 : SpecSf.prop_UnionModel t1 t2 = UM t1 t2 (Sf.union t1 t2). Proof. reflexivity. Qed.

(* P as a function of the output. *)
Definition PU (t1 t2 u : Tree) : Prop :=
  UV t1 t2 u <> Some false /\ (forall k, UP t1 t2 u k <> Some false) /\ UM t1 t2 u <> Some false.

Definition usem (t1 t2 : Tree) (k : nat) : option nat :=
  match Sf.find k t1 with Some v => Some v | None => Sf.find k t2 end.

Lemma UV_false t1 t2 u : Bst t1 -> Bst t2 -> (UV t1 t2 u = Some false <-> ~ Bst u).
Proof.
  intros B1 B2. unfold UV, SpecSf.implies. rewrite impBB.
  rewrite (proj2 (isBST_Bst t1) B1), (proj2 (isBST_Bst t2) B2). cbn [andb].
  rewrite <- isBST_false. split; [injection 1; auto|intros ->; reflexivity].
Qed.

Lemma UP_false t1 t2 u k : Bst t1 -> (UP t1 t2 u k = Some false <-> Sf.find k u <> usem t1 t2 k).
Proof.
  intros B1. unfold UP, SpecSf.implies, usem. rewrite impBB.
  rewrite (proj2 (isBST_Bst t1) B1). cbv zeta.
  destruct (Sf.find k t1) as [w|]; [|destruct (Sf.find k t2) as [w|]];
    (split; [intros H; apply some_eq in H; apply dec_false in H; exact H
            |intros H; f_equal; apply dec_false; exact H]).
Qed.

Lemma UM_false t1 t2 u : Bst t1 -> Bst t2 ->
  (UM t1 t2 u = Some false <->
   SpecSf.toList u <> SpecSf.L_sort (SpecSf.L_unionBy (fun x y => x) (SpecSf.toList t1) (SpecSf.toList t2))).
Proof.
  intros B1 B2. unfold UM, SpecSf.implies. rewrite impBB.
  rewrite (proj2 (isBST_Bst t1) B1), (proj2 (isBST_Bst t2) B2). cbn [andb].
  split; [intros H; apply some_eq in H; apply dec_false in H; exact H
         |intros H; f_equal; apply dec_false; exact H].
Qed.

Lemma some_false_dec (o : option bool) : o = Some false \/ o <> Some false.
Proof. destruct o as [[|]|]; [right|left|right]; congruence. Qed.

Lemma opt_dec (a b : option nat) : {a = b} + {a <> b}.
Proof. decide equality. apply Nat.eq_dec. Qed.

(* On valid inputs, PU is: u is a BST with the lookups of the union (prefer t1). *)
Lemma PU_iff t1 t2 u : Bst t1 -> Bst t2 -> (PU t1 t2 u <-> Bst u /\ forall k, Sf.find k u = usem t1 t2 k).
Proof.
  intros B1 B2. unfold PU. rewrite UV_false by auto. split.
  - intros (HV & HP & _). split.
    + destruct (SpecSf.isBST u) eqn:Hb; [apply isBST_Bst; exact Hb|].
      rewrite isBST_false in Hb. tauto.
    + intros k. specialize (HP k). rewrite UP_false in HP by auto.
      destruct (opt_dec (Sf.find k u) (usem t1 t2 k)); tauto.
  - intros [Bu Fu]. repeat split.
    + tauto.
    + intros k. rewrite UP_false by auto. rewrite Fu. tauto.
    + rewrite UM_false by auto. intros H; apply H. clear H.
      apply sorted_ext; [apply toList_sorted, Bu|apply L_sort_sorted|].
      intros k. rewrite <- find_lookup by exact Bu. rewrite L_sort_find, L_unionBy_find, Fu.
      unfold usem. rewrite !find_lookup by auto. reflexivity.
Qed.

(* The projection used by the refined fix-soundness claims (the Lean α): in-order bindings and
   BST-ness of the output. *)
Definition alpha (u : Tree) : list (nat * nat) * bool := (SpecSf.toList u, SpecSf.isBST u).

(* FACTORING LEMMA: on valid inputs, P reads the output only through α. *)
Theorem P_factors t1 t2 u u' : Bst t1 -> Bst t2 -> alpha u = alpha u' -> (PU t1 t2 u <-> PU t1 t2 u').
Proof.
  intros B1 B2 Ha. unfold alpha in Ha. injection Ha as Hl Hb.
  rewrite !PU_iff by auto.
  assert (HB : Bst u <-> Bst u') by (rewrite <- !isBST_Bst, Hb; tauto).
  split; intros [Bu Fu]; split; try tauto; intros k; rewrite <- Fu.
  - rewrite !find_lookup by tauto. now rewrite Hl.
  - rewrite !find_lookup by tauto. now rewrite Hl.
Qed.

(* A union output that is a BST with the union's lookups has the same α as Sf's. *)
Lemma alpha_of_sem u u' t1 t2 : Bst t1 -> Bst t2 ->
  Bst u -> (forall k, Sf.find k u = usem t1 t2 k) ->
  Bst u' -> (forall k, Sf.find k u' = usem t1 t2 k) -> alpha u = alpha u'.
Proof.
  intros B1 B2 Bu Fu Bu' Fu'. unfold alpha.
  rewrite (proj2 (isBST_Bst u) Bu), (proj2 (isBST_Bst u') Bu'). f_equal.
  apply sorted_ext; [apply toList_sorted, Bu|apply toList_sorted, Bu'|].
  intros k. rewrite <- !find_lookup by auto. now rewrite Fu, Fu'.
Qed.

Lemma sf_union_sem t1 t2 f : Bst t1 -> Bst t2 -> size t1 < f ->
  Bst (Sf.union_ t1 t2 f) /\ forall k, Sf.find k (Sf.union_ t1 t2 f) = usem t1 t2 k.
Proof. intros. apply union_correct; auto. Qed.
