(* Shared BST facts: list models of the Spec.v helpers, and the correct code (Sf) against them.
   Everything here is about the generated modules RE.bst.gen.{Base,Sf,SpecSf}. *)
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.bst.gen Require Import Base.
From RE.bst.gen Require Sf SpecSf.

Local Open Scope nat_scope.

(* ------------------------------------------------------------------------- *)
(* QuickChick's [P ?] and the Implies instances of Spec.v                      *)

Lemma dec_true {P : Prop} {H : Dec P} :
  (match @dec P H with left _ => true | right _ => false end) = true <-> P.
Proof. destruct H as [[h|h]]; simpl; split; intros; try easy. Qed.

Lemma dec_false {P : Prop} {H : Dec P} :
  (match @dec P H with left _ => true | right _ => false end) = false <-> ~ P.
Proof. destruct H as [[h|h]]; simpl; split; intros; try easy; exfalso; auto. Qed.

(* ------------------------------------------------------------------------- *)
(* Trees: keys and the BST invariant as Props                                 *)

Fixpoint ForallT (P : nat -> Prop) (t : Tree) : Prop :=
  match t with
  | E => True
  | T l k _ r => P k /\ ForallT P l /\ ForallT P r
  end.

Fixpoint Bst (t : Tree) : Prop :=
  match t with
  | E => True
  | T l k _ r => ForallT (fun x => x < k) l /\ ForallT (fun x => k < x) r /\ Bst l /\ Bst r
  end.

Fixpoint InT (x : nat) (t : Tree) : Prop :=
  match t with
  | E => False
  | T l k _ r => x = k \/ InT x l \/ InT x r
  end.

Lemma ForallT_In P t : ForallT P t <-> (forall x, InT x t -> P x).
Proof.
  induction t as [|l IHl k v r IHr]; simpl; [tauto|].
  rewrite IHl, IHr; split.
  - intros (?&?&?) x [->|[?|?]]; auto.
  - intros H; repeat split; auto.
Qed.

Lemma ForallT_impl (P Q : nat -> Prop) t :
  (forall x, P x -> Q x) -> ForallT P t -> ForallT Q t.
Proof. intros H. rewrite !ForallT_In. firstorder. Qed.

Lemma all_app {A} (f : A -> bool) a b : SpecSf.all f (a ++ b) = SpecSf.all f a && SpecSf.all f b.
Proof. induction a; simpl; [auto|]. rewrite IHa. now rewrite andb_assoc. Qed.

Lemma all_keys f t : SpecSf.all f (SpecSf.keys t) = true <-> ForallT (fun x => f x = true) t.
Proof.
  induction t as [|l IHl k v r IHr]; simpl; [tauto|].
  rewrite all_app, !andb_true_iff, IHl, IHr. tauto.
Qed.

Lemma isBST_Bst t : SpecSf.isBST t = true <-> Bst t.
Proof.
  induction t as [|l IHl k v r IHr]; simpl; [tauto|].
  rewrite !andb_true_iff, IHl, IHr, !all_keys.
  assert (A : ForallT (fun x => SpecSf.Nat_gtb k x = true) l <-> ForallT (fun x => x < k) l).
  { split; apply ForallT_impl; unfold SpecSf.Nat_gtb; intros x; rewrite negb_true_iff, Nat.leb_gt; auto. }
  assert (B : ForallT (fun x => (k <? x) = true) r <-> ForallT (fun x => k < x) r).
  { split; apply ForallT_impl; intros x; rewrite Nat.ltb_lt; auto. }
  rewrite A, B. tauto.
Qed.

Lemma isBST_false t : SpecSf.isBST t = false <-> ~ Bst t.
Proof. rewrite <- isBST_Bst. destruct (SpecSf.isBST t); intuition congruence. Qed.

(* ------------------------------------------------------------------------- *)
(* Association lists: L_find, L_insert, deleteKey, sorted, L_sort, L_unionBy  *)

Notation L_find := SpecSf.L_find.
Notation L_insert := SpecSf.L_insert.
Notation deleteKey := SpecSf.deleteKey.
Notation sorted := SpecSf.sorted.

Lemma L_find_nil k : L_find k [] = None.
Proof. reflexivity. Qed.

Lemma L_find_cons k k0 v0 l : L_find k ((k0, v0) :: l) = if k0 =? k then Some v0 else L_find k l.
Proof. unfold L_find; simpl. destruct (k0 =? k); reflexivity. Qed.

Lemma L_find_app k a b :
  L_find k (a ++ b) = match L_find k a with Some v => Some v | None => L_find k b end.
Proof.
  induction a as [|[k0 v0] a IH]; simpl; [reflexivity|].
  rewrite !L_find_cons. destruct (k0 =? k); auto.
Qed.

Lemma L_find_none k l : (forall p, In p l -> fst p <> k) -> L_find k l = None.
Proof.
  induction l as [|[k0 v0] l IH]; intros H; [reflexivity|].
  rewrite L_find_cons. destruct (Nat.eqb_spec k0 k).
  - exfalso. apply (H (k0, v0)); simpl; auto.
  - apply IH. intros p Hp. apply H. simpl; auto.
Qed.

Lemma L_find_some_In k v l : L_find k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k0 v0] l IH]; [discriminate|].
  rewrite L_find_cons. destruct (Nat.eqb_spec k0 k) as [->|]; intros H.
  - injection H as ->. now left.
  - right. auto.
Qed.

Lemma L_insert_find k k0 v0 l :
  L_find k (L_insert (k0, v0) l) = if k0 =? k then Some v0 else L_find k l.
Proof.
  induction l as [|[k1 v1] xs IH]; simpl.
  - rewrite L_find_cons. reflexivity.
  - destruct (Nat.eqb_spec k0 k1) as [->|Hne].
    + rewrite !L_find_cons. destruct (k1 =? k); reflexivity.
    + destruct (k0 <? k1).
      * rewrite !L_find_cons. reflexivity.
      * rewrite !L_find_cons, IH.
        destruct (Nat.eqb_spec k0 k), (Nat.eqb_spec k1 k); subst; auto; congruence.
Qed.

Lemma deleteKey_find k k0 l :
  L_find k (deleteKey k0 l) = if k0 =? k then None else L_find k l.
Proof.
  unfold deleteKey. induction l as [|[k1 v1] xs IH]; simpl.
  - destruct (k0 =? k); reflexivity.
  - destruct (Nat.eqb_spec k1 k0) as [->|]; simpl.
    + rewrite IH, L_find_cons. destruct (k0 =? k); reflexivity.
    + rewrite !L_find_cons, IH.
      destruct (Nat.eqb_spec k0 k), (Nat.eqb_spec k1 k); subst; auto; congruence.
Qed.

Lemma deleteKey_In k p l : In p (deleteKey k l) <-> In p l /\ fst p <> k.
Proof.
  unfold deleteKey. rewrite filter_In, negb_true_iff, Nat.eqb_neq. tauto.
Qed.

Lemma deleteKey_id k l : (forall p, In p l -> fst p <> k) -> deleteKey k l = l.
Proof.
  unfold deleteKey. induction l as [|[k1 v1] xs IH]; intros H; simpl; [reflexivity|].
  destruct (Nat.eqb_spec k1 k).
  - exfalso. apply (H (k1, v1)); simpl; auto.
  - simpl. f_equal. apply IH. intros; apply H; simpl; auto.
Qed.

Lemma deleteKey_app k a b : deleteKey k (a ++ b) = deleteKey k a ++ deleteKey k b.
Proof. apply filter_app. Qed.

Lemma deleteKey_cons k p l :
  deleteKey k (p :: l) = if fst p =? k then deleteKey k l else p :: deleteKey k l.
Proof. unfold deleteKey; simpl. destruct (fst p =? k); reflexivity. Qed.

(* sorted, as a Prop *)
Lemma sorted_cons p l :
  sorted (p :: l) = true <-> sorted l = true /\ (forall q, In q l -> fst p < fst q).
Proof.
  revert p. induction l as [|[k1 v1] l IH]; intros [k0 v0].
  - simpl. intuition.
  - change (sorted ((k0, v0) :: (k1, v1) :: l)) with ((k0 <? k1) && sorted ((k1, v1) :: l)).
    rewrite andb_true_iff, Nat.ltb_lt, IH. split.
    + intros (H01 & Hs & Hl). repeat split; auto.
      intros q [<-|Hq]; simpl; auto. specialize (Hl q Hq). simpl in *. lia.
    + intros ((Hs & Hl) & Hq). repeat split; auto.
      apply (Hq (k1, v1)). now left.
Qed.

Lemma sorted_app a b :
  sorted a = true -> sorted b = true ->
  (forall p q, In p a -> In q b -> fst p < fst q) -> sorted (a ++ b) = true.
Proof.
  induction a as [|p a IH]; intros Ha Hb H; simpl; auto.
  apply sorted_cons in Ha as [Ha Hp]. apply sorted_cons. split.
  - apply IH; auto. intros; apply H; simpl; auto.
  - intros q Hq. apply in_app_or in Hq as [Hq|Hq]; auto. apply H; simpl; auto.
Qed.

Lemma L_insert_In p kv l : In p (L_insert kv l) -> p = kv \/ In p l.
Proof.
  destruct kv as [k0 v0].
  induction l as [|[k1 v1] xs IH]; simpl.
  - intuition.
  - destruct (k0 =? k1); [simpl; intuition|].
    destruct (k0 <? k1); simpl; intuition.
Qed.

Lemma L_insert_sorted kv l : sorted l = true -> sorted (L_insert kv l) = true.
Proof.
  destruct kv as [k0 v0].
  induction l as [|[k1 v1] xs IH]; intros Hs; simpl; [reflexivity|].
  apply sorted_cons in Hs as [Hxs Hq].
  destruct (Nat.eqb_spec k0 k1) as [->|Hne].
  - apply sorted_cons. auto.
  - destruct (Nat.ltb_spec k0 k1).
    + apply sorted_cons. split.
      * apply sorted_cons. auto.
      * intros q [<-|Hq']; simpl; auto. specialize (Hq q Hq'). simpl in *; lia.
    + apply sorted_cons. split; auto.
      intros q Hq'. apply L_insert_In in Hq' as [->|Hq']; simpl; [lia|auto].
Qed.

Lemma deleteKey_sorted k l : sorted l = true -> sorted (deleteKey k l) = true.
Proof.
  induction l as [|p l IH]; intros Hs; [reflexivity|].
  apply sorted_cons in Hs as [Hl Hp]. rewrite deleteKey_cons.
  destruct (fst p =? k); auto.
  apply sorted_cons. split; auto. intros q Hq. apply deleteKey_In in Hq as [Hq _]. auto.
Qed.

Lemma L_sort_sorted l : sorted (SpecSf.L_sort l) = true.
Proof.
  induction l as [|[k v] l IH]; simpl; [reflexivity|]. now apply L_insert_sorted.
Qed.

Lemma L_sort_find k l : L_find k (SpecSf.L_sort l) = L_find k l.
Proof.
  induction l as [|[k0 v0] l IH]; simpl; [reflexivity|].
  rewrite L_insert_find, L_find_cons, IH. reflexivity.
Qed.

Lemma L_unionBy_find k l1 l2 :
  L_find k (SpecSf.L_unionBy (fun x y => x) l1 l2) =
  match L_find k l1 with Some v => Some v | None => L_find k l2 end.
Proof.
  revert l2. induction l1 as [|[k1 v1] l1 IH]; intros l2; simpl; [reflexivity|].
  replace (match L_find k1 l2 with Some _ => v1 | None => v1 end) with v1
    by (destruct (L_find k1 l2); reflexivity).
  rewrite L_insert_find, L_find_cons, IH, deleteKey_find.
  destruct (k1 =? k); reflexivity.
Qed.

(* Two strictly sorted association lists with the same lookups are equal. *)
Lemma sorted_ext l1 l2 :
  sorted l1 = true -> sorted l2 = true -> (forall k, L_find k l1 = L_find k l2) -> l1 = l2.
Proof.
  revert l2. induction l1 as [|[k1 v1] l1 IH]; intros [|[k2 v2] l2] H1 H2 H.
  - reflexivity.
  - specialize (H k2). rewrite L_find_cons, Nat.eqb_refl in H. discriminate.
  - specialize (H k1). rewrite L_find_cons, Nat.eqb_refl in H. discriminate.
  - apply sorted_cons in H1 as [H1 Hq1]. apply sorted_cons in H2 as [H2 Hq2].
    assert (Hnone1 : forall k, k <= k1 -> L_find k l1 = None).
    { intros k Hk. apply L_find_none. intros q Hq. specialize (Hq1 q Hq). simpl in *; lia. }
    assert (Hnone2 : forall k, k <= k2 -> L_find k l2 = None).
    { intros k Hk. apply L_find_none. intros q Hq. specialize (Hq2 q Hq). simpl in *; lia. }
    destruct (lt_eq_lt_dec k1 k2) as [[Hlt|<-]|Hlt].
    + specialize (H k1). rewrite !L_find_cons, Nat.eqb_refl in H.
      destruct (Nat.eqb_spec k2 k1); [lia|]. rewrite Hnone2 in H by lia. discriminate.
    + pose proof (H k1) as Hk. rewrite !L_find_cons, Nat.eqb_refl in Hk. injection Hk as ->.
      f_equal. apply IH; auto. intros k. destruct (Nat.eqb_spec k1 k) as [<-|Hne].
      * rewrite Hnone1, Hnone2; auto.
      * specialize (H k). rewrite !L_find_cons in H. destruct (Nat.eqb_spec k1 k); [lia|auto].
    + specialize (H k2). rewrite !L_find_cons, Nat.eqb_refl in H.
      destruct (Nat.eqb_spec k1 k2); [lia|]. rewrite Hnone1 in H by lia. discriminate.
Qed.

(* ------------------------------------------------------------------------- *)
(* toList and find on BSTs                                                    *)

Notation toList := SpecSf.toList.

Lemma toList_In p t : In p (toList t) -> InT (fst p) t.
Proof.
  induction t as [|l IHl k v r IHr]; simpl; [tauto|].
  intros H. apply in_app_or in H as [H|[<-|H]]; simpl; auto.
Qed.

Lemma InT_toList x t : InT x t -> exists v, In (x, v) (toList t).
Proof.
  induction t as [|l IHl k v r IHr]; simpl; [tauto|].
  intros [->|[H|H]].
  - exists v. apply in_or_app. simpl; auto.
  - destruct (IHl H) as [w Hw]. exists w. apply in_or_app. auto.
  - destruct (IHr H) as [w Hw]. exists w. apply in_or_app. simpl; auto.
Qed.

Lemma ForallT_toList P t p : ForallT P t -> In p (toList t) -> P (fst p).
Proof. rewrite ForallT_In. intros H Hp. apply H, toList_In, Hp. Qed.

Lemma toList_sorted t : Bst t -> sorted (toList t) = true.
Proof.
  induction t as [|l IHl k v r IHr]; simpl; [reflexivity|].
  intros (Hl & Hr & Bl & Br).
  apply sorted_app; auto.
  - apply sorted_cons. split; auto. intros q Hq. apply (ForallT_toList _ _ _ Hr Hq).
  - intros p q Hp [<-|Hq]; simpl.
    + apply (ForallT_toList _ _ _ Hl Hp).
    + pose proof (ForallT_toList _ _ _ Hl Hp). pose proof (ForallT_toList _ _ _ Hr Hq).
      simpl in *; lia.
Qed.

Lemma find_lookup k t : Bst t -> Sf.find k t = L_find k (toList t).
Proof.
  induction t as [|l IHl k' v r IHr]; simpl; [reflexivity|].
  intros (Hl & Hr & Bl & Br).
  rewrite L_find_app, L_find_cons.
  assert (Nl : k' <= k -> L_find k (toList l) = None).
  { intros. apply L_find_none. intros p Hp. pose proof (ForallT_toList _ _ _ Hl Hp). simpl in *; lia. }
  assert (Nr : k <= k' -> L_find k (toList r) = None).
  { intros. apply L_find_none. intros p Hp. pose proof (ForallT_toList _ _ _ Hr Hp). simpl in *; lia. }
  destruct (Nat.ltb_spec k k').
  - rewrite IHl by auto. destruct (Nat.eqb_spec k' k); [lia|]. rewrite Nr by lia.
    destruct (L_find k (toList l)); reflexivity.
  - rewrite Nl by lia. destruct (Nat.ltb_spec k' k).
    + destruct (Nat.eqb_spec k' k); [lia|]. auto.
    + destruct (Nat.eqb_spec k' k); [reflexivity|lia].
Qed.

Lemma L_find_In k w l : In (k, w) l -> exists w', L_find k l = Some w'.
Proof.
  induction l as [|[k0 v0] l IH]; [intros []|].
  intros [H|H]; rewrite L_find_cons.
  - injection H as -> ->. rewrite Nat.eqb_refl. eauto.
  - destruct (k0 =? k); eauto.
Qed.

Lemma find_InT_some k t : Bst t -> InT k t -> exists w, Sf.find k t = Some w.
Proof.
  intros B H. destruct (InT_toList _ _ H) as [w Hw]. rewrite find_lookup by exact B.
  eapply L_find_In; eauto.
Qed.

Lemma find_InT k t v : Bst t -> Sf.find k t = Some v -> InT k t.
Proof.
  intros B H. rewrite find_lookup in H by auto. apply L_find_some_In, toList_In in H. exact H.
Qed.


Lemma find_notin k t : (~ InT k t) -> Sf.find k t = None.
Proof.
  induction t as [|l IHl k' v r IHr]; simpl; intros H; [reflexivity|].
  destruct (Nat.ltb_spec k k'); [apply IHl; tauto|].
  destruct (Nat.ltb_spec k' k); [apply IHr; tauto|].
  exfalso. apply H. left. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* Sf.insert                                                                  *)

Lemma insert_ForallT P k v t : P k -> ForallT P t -> ForallT P (Sf.insert k v t).
Proof.
  induction t as [|l IHl k' v' r IHr]; simpl; [tauto|].
  intros Hk (H1 & H2 & H3).
  destruct (k <? k'); [simpl; tauto|]. destruct (k' <? k); simpl; tauto.
Qed.

Lemma insert_Bst k v t : Bst t -> Bst (Sf.insert k v t).
Proof.
  induction t as [|l IHl k' v' r IHr]; simpl; [tauto|].
  intros (Hl & Hr & Bl & Br).
  destruct (Nat.ltb_spec k k'); simpl.
  - repeat split; auto. apply insert_ForallT; auto.
  - destruct (Nat.ltb_spec k' k); simpl; repeat split; auto. apply insert_ForallT; auto.
Qed.

(* InsertPost's equation, no validity needed. *)
Lemma insert_find_same k v t : Sf.find k (Sf.insert k v t) = Some v.
Proof.
  induction t as [|l IHl k' v' r IHr]; simpl.
  - rewrite Nat.ltb_irrefl. reflexivity.
  - destruct (Nat.ltb_spec k k'); simpl.
    + destruct (Nat.ltb_spec k k'); [exact IHl|lia].
    + destruct (Nat.ltb_spec k' k); simpl.
      * destruct (Nat.ltb_spec k k'); [lia|]. destruct (Nat.ltb_spec k' k); [exact IHr|lia].
      * assert (k = k') by lia. subst. rewrite Nat.ltb_irrefl. reflexivity.
Qed.

Lemma insert_find_other k v k2 t : k <> k2 -> Sf.find k2 (Sf.insert k v t) = Sf.find k2 t.
Proof.
  intros Hne. induction t as [|l IHl k' v' r IHr]; simpl.
  - destruct (Nat.ltb_spec k2 k); [reflexivity|]. destruct (Nat.ltb_spec k k2); [reflexivity|lia].
  - destruct (Nat.ltb_spec k k'); simpl.
    + destruct (k2 <? k'); [exact IHl|reflexivity].
    + destruct (Nat.ltb_spec k' k); simpl.
      * destruct (k2 <? k'); [reflexivity|]. destruct (k' <? k2); [exact IHr|reflexivity].
      * assert (k = k') by lia. subst.
        destruct (Nat.ltb_spec k2 k'); [reflexivity|]. destruct (Nat.ltb_spec k' k2); [reflexivity|lia].
Qed.

Lemma insert_find k v k2 t :
  Sf.find k2 (Sf.insert k v t) = if k =? k2 then Some v else Sf.find k2 t.
Proof.
  destruct (Nat.eqb_spec k k2) as [<-|Hne]; [apply insert_find_same|apply insert_find_other; auto].
Qed.

Lemma insert_toList k v t :
  Bst t -> toList (Sf.insert k v t) = L_insert (k, v) (deleteKey k (toList t)).
Proof.
  intros B. apply sorted_ext.
  - apply toList_sorted, insert_Bst, B.
  - apply L_insert_sorted, deleteKey_sorted, toList_sorted, B.
  - intros k2. rewrite <- find_lookup by (apply insert_Bst, B).
    rewrite insert_find, L_insert_find, deleteKey_find.
    destruct (k =? k2); [reflexivity|]. apply find_lookup, B.
Qed.

(* ------------------------------------------------------------------------- *)
(* Sf.join and Sf.delete                                                      *)

Lemma join_toList l r : toList (Sf.join l r) = toList l ++ toList r.
Proof.
  revert r. induction l as [|l1 IHl k v r1 IHr]; intros r; [reflexivity|].
  destruct r as [|l2 k2 v2 r2]; simpl.
  - now rewrite app_nil_r.
  - rewrite IHr. simpl. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma join_ForallT P l r : ForallT P l -> ForallT P r -> ForallT P (Sf.join l r).
Proof.
  revert r. induction l as [|l1 IHl k v r1 IHr]; intros r Hl Hr; [exact Hr|].
  destruct r as [|l2 k2 v2 r2]; [exact Hl|]. simpl in *. intuition.
Qed.

Lemma join_Bst l r :
  Bst l -> Bst r -> (forall x y, InT x l -> InT y r -> x < y) -> Bst (Sf.join l r).
Proof.
  revert r. induction l as [|l1 IHl k v r1 IHr]; intros r Bl Br H; [exact Br|].
  destruct r as [|l2 k2 v2 r2]; [exact Bl|].
  destruct Bl as (Hl1 & Hr1 & Bl1 & Br1). destruct Br as (Hl2 & Hr2 & Bl2 & Br2).
  assert (Hkk2 : k < k2) by (apply H; simpl; auto).
  assert (Hk_l2 : ForallT (fun x => k < x) l2) by (rewrite ForallT_In; intros y Hy; apply H; simpl; auto).
  assert (Hr1_k2 : ForallT (fun x => x < k2) r1) by (rewrite ForallT_In; intros x Hx; apply H; simpl; auto).
  simpl. repeat split; auto.
  - apply join_ForallT; auto.
  - eapply ForallT_impl; [|exact Hr2]. simpl; lia.
  - apply join_ForallT; auto.
  - apply IHr; auto. intros x y Hx Hy. apply H; simpl; auto.
Qed.

Lemma delete_ForallT P k t : ForallT P t -> ForallT P (Sf.delete k t).
Proof.
  induction t as [|l IHl k' v r IHr]; simpl; [tauto|]. intros (H1 & H2 & H3).
  destruct (k <? k'); [simpl; tauto|]. destruct (k' <? k); [simpl; tauto|].
  apply join_ForallT; auto.
Qed.

Lemma delete_Bst k t : Bst t -> Bst (Sf.delete k t).
Proof.
  induction t as [|l IHl k' v r IHr]; simpl; [tauto|]. intros (Hl & Hr & Bl & Br).
  destruct (k <? k'); [simpl; repeat split; auto; apply delete_ForallT; auto|].
  destruct (k' <? k); [simpl; repeat split; auto; apply delete_ForallT; auto|].
  apply join_Bst; auto. rewrite ForallT_In in Hl, Hr. intros x y Hx Hy.
  pose proof (Hl x Hx). pose proof (Hr y Hy). lia.
Qed.

Lemma delete_toList k t : Bst t -> toList (Sf.delete k t) = deleteKey k (toList t).
Proof.
  induction t as [|l IHl k' v r IHr]; simpl; [reflexivity|]. intros (Hl & Hr & Bl & Br).
  rewrite deleteKey_app, deleteKey_cons. simpl.
  assert (Il : forall p, In p (toList l) -> fst p < k') by (intros; eapply ForallT_toList; eauto).
  assert (Ir : forall p, In p (toList r) -> k' < fst p) by (intros p Hp; apply (ForallT_toList _ _ _ Hr Hp)).
  destruct (Nat.ltb_spec k k'); simpl.
  - rewrite IHl by auto. destruct (Nat.eqb_spec k' k); [lia|].
    rewrite (deleteKey_id k (toList r)); [reflexivity|]. intros p Hp. specialize (Ir p Hp). lia.
  - destruct (Nat.ltb_spec k' k); simpl.
    + rewrite IHr by auto. destruct (Nat.eqb_spec k' k); [lia|].
      rewrite (deleteKey_id k (toList l)); [reflexivity|]. intros p Hp. specialize (Il p Hp). lia.
    + assert (k = k') by lia. subst. rewrite Nat.eqb_refl, join_toList.
      rewrite !deleteKey_id; auto; intros p Hp; [specialize (Ir p Hp)|specialize (Il p Hp)]; lia.
Qed.

Lemma delete_find k k2 t :
  Bst t -> Sf.find k2 (Sf.delete k t) = if k =? k2 then None else Sf.find k2 t.
Proof.
  intros B. rewrite !find_lookup by (auto using delete_Bst).
  rewrite delete_toList, deleteKey_find by auto. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* below / above / union_                                                     *)

Lemma below_ForallT P k t : ForallT P t -> ForallT P (Sf.below k t).
Proof.
  induction t as [|l IHl k' v r IHr]; simpl; [tauto|]. intros (H1 & H2 & H3).
  destruct (k <=? k'); simpl; tauto.
Qed.

Lemma above_ForallT P k t : ForallT P t -> ForallT P (Sf.above k t).
Proof.
  induction t as [|l IHl k' v r IHr]; simpl; [tauto|]. intros (H1 & H2 & H3).
  destruct (k' <=? k); simpl; tauto.
Qed.

Lemma below_lt k t : Bst t -> ForallT (fun x => x < k) (Sf.below k t).
Proof.
  induction t as [|l IHl k' v r IHr]; simpl; [tauto|]. intros (Hl & Hr & Bl & Br).
  destruct (Nat.leb_spec k k'); simpl; auto. repeat split; auto.
  eapply ForallT_impl; [|exact Hl]. simpl; lia.
Qed.

Lemma above_gt k t : Bst t -> ForallT (fun x => k < x) (Sf.above k t).
Proof.
  induction t as [|l IHl k' v r IHr]; simpl; [tauto|]. intros (Hl & Hr & Bl & Br).
  destruct (Nat.leb_spec k' k); simpl; auto. repeat split; auto.
  eapply ForallT_impl; [|exact Hr]. simpl; lia.
Qed.

Lemma below_Bst k t : Bst t -> Bst (Sf.below k t).
Proof.
  induction t as [|l IHl k' v r IHr]; simpl; [tauto|]. intros (Hl & Hr & Bl & Br).
  destruct (k <=? k'); simpl; auto. repeat split; auto. apply below_ForallT; auto.
Qed.

Lemma above_Bst k t : Bst t -> Bst (Sf.above k t).
Proof.
  induction t as [|l IHl k' v r IHr]; simpl; [tauto|]. intros (Hl & Hr & Bl & Br).
  destruct (k' <=? k); simpl; auto. repeat split; auto. apply above_ForallT; auto.
Qed.


Lemma below_find k t k2 :
  Bst t -> Sf.find k2 (Sf.below k t) = if k2 <? k then Sf.find k2 t else None.
Proof.
  induction t as [|l IHl k' v r IHr]; simpl; intros B.
  - destruct (k2 <? k); reflexivity.
  - destruct B as (Hl & Hr & Bl & Br).
    destruct (Nat.leb_spec k k'); simpl.
    + rewrite IHl by auto. destruct (Nat.ltb_spec k2 k); [|reflexivity].
      destruct (Nat.ltb_spec k2 k'); [reflexivity|lia].
    + destruct (Nat.ltb_spec k2 k'); simpl.
      * destruct (Nat.ltb_spec k2 k); [reflexivity|lia].
      * destruct (Nat.ltb_spec k' k2); simpl.
        -- rewrite IHr by auto. reflexivity.
        -- destruct (Nat.ltb_spec k2 k); [reflexivity|lia].
Qed.

Lemma above_find k t k2 :
  Bst t -> Sf.find k2 (Sf.above k t) = if k <? k2 then Sf.find k2 t else None.
Proof.
  induction t as [|l IHl k' v r IHr]; simpl; intros B.
  - destruct (k <? k2); reflexivity.
  - destruct B as (Hl & Hr & Bl & Br).
    destruct (Nat.leb_spec k' k); simpl.
    + rewrite IHr by auto. destruct (Nat.ltb_spec k k2); [|reflexivity].
      destruct (Nat.ltb_spec k2 k'); [lia|]. destruct (Nat.ltb_spec k' k2); [reflexivity|lia].
    + destruct (Nat.ltb_spec k2 k'); simpl.
      * rewrite IHl by auto. reflexivity.
      * destruct (Nat.ltb_spec k' k2); simpl.
        -- destruct (Nat.ltb_spec k k2); [reflexivity|lia].
        -- destruct (Nat.ltb_spec k k2); [reflexivity|lia].
Qed.

Lemma union_ForallT P a b f : ForallT P a -> ForallT P b -> ForallT P (Sf.union_ a b f).
Proof.
  revert a b. induction f as [|f IH]; intros a b Ha Hb; [destruct a; exact I|].
  destruct a as [|l k v r]; [exact Hb|]. destruct b as [|l' k' v' r'] eqn:Eb; [exact Ha|].
  rewrite <- Eb in *.
  replace (Sf.union_ (T l k v r) b (S f)) with (T (Sf.union_ l (Sf.below k b) f) k v (Sf.union_ r (Sf.above k b) f))
    by (subst; reflexivity).
  destruct Ha as (H1 & H2 & H3). refine (conj H1 (conj _ _)).
  - apply IH; auto. apply below_ForallT; exact Hb.
  - apply IH; auto. apply above_ForallT; exact Hb.
Qed.

Fixpoint size (t : Tree) : nat := match t with E => 0 | T l _ _ r => 1 + size l + size r end.

Lemma size_eq t : Sf.size t = size t.
Proof. induction t; simpl; auto. Qed.

(* The correct union: a BST whose lookups prefer t1. *)
Lemma union_correct a : forall b f, Bst a -> Bst b -> size a < f ->
  Bst (Sf.union_ a b f) /\
  forall k, Sf.find k (Sf.union_ a b f) = match Sf.find k a with Some v => Some v | None => Sf.find k b end.
Proof.
  induction a as [|l IHl k v r IHr]; intros b f Ba Bb Hf.
  - destruct f; [simpl in Hf; lia|]. simpl. split; auto.
  - destruct f as [|f]; [simpl in Hf; lia|]. simpl in Hf.
    destruct b as [|l' k' v' r'].
    + change (Sf.union_ (T l k v r) E (S f)) with (T l k v r). split; [exact Ba|].
      intros k0. destruct (Sf.find k0 (T l k v r)); reflexivity.
    + set (b := T l' k' v' r') in *.
      change (Sf.union_ (T l k v r) b (S f)) with
             (T (Sf.union_ l (Sf.below k b) f) k v (Sf.union_ r (Sf.above k b) f)).
      clearbody b. destruct Ba as (Hl & Hr & Bl & Br).
      destruct (IHl (Sf.below k b) f Bl (below_Bst k b Bb) ltac:(lia)) as [BL FL].
      destruct (IHr (Sf.above k b) f Br (above_Bst k b Bb) ltac:(lia)) as [BR FR].
      split.
      * simpl. repeat split; auto.
        -- apply union_ForallT; auto. apply below_lt; auto.
        -- apply union_ForallT; auto. apply above_gt; auto.
      * intros k0. simpl. rewrite FL, FR, below_find, above_find by auto.
        destruct (Nat.ltb_spec k0 k).
        -- destruct (Sf.find k0 l); reflexivity.
        -- destruct (Nat.ltb_spec k k0); [|reflexivity].
           destruct (Sf.find k0 r); reflexivity.
Qed.

Lemma union_toList a b f : Bst a -> Bst b -> size a < f ->
  toList (Sf.union_ a b f) = SpecSf.L_sort (SpecSf.L_unionBy (fun x y => x) (toList a) (toList b)).
Proof.
  intros Ba Bb Hf. destruct (union_correct a b f Ba Bb Hf) as [BU FU].
  apply sorted_ext.
  - apply toList_sorted, BU.
  - apply L_sort_sorted.
  - intros k. rewrite <- find_lookup by exact BU.
    rewrite L_sort_find, L_unionBy_find, FU, !find_lookup by auto. reflexivity.
Qed.
