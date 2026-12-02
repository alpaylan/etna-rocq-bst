(* etna-rocq-bst union_8. S = union(t1, t2) (= union_ t1 t2 fuel); Sb = RE.bst.gen.Sb_union_8,
   Sf = RE.bst.gen.Sf; valid x = isBST t1 ∧ isBST t2; P = UnionValid ∧ UnionPost (every k) ∧
   UnionModel; b = Pred.member (= wrong_value t1 t2 false).
   Fuel: Sb's swap arm spends fuel without shrinking the trees, so the claims assume
   2 * (size t1 + size t2) < fuel (Lean: size t1 + size t2 <= 4999 with FUEL = 10000). *)
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.bst.gen Require Import Base.
From RE.bst.gen Require Sf SpecSf Sb_union_8 SpecSb_union_8.
From RE.bst Require Import BstLib BstSf BstUnion.
From RE.bst.union_8 Require Import Pred.
Module Sb := Sb_union_8.
Module SpecSb := SpecSb_union_8.

Definition valid (x : Input) : Prop := SpecSf.isBST x.(t1) && SpecSf.isBST x.(t2) = true.

Definition P_sb (x : Input) : Prop :=
  SpecSb.prop_UnionValid x.(t1) x.(t2) <> Some false /\
  (forall k, SpecSb.prop_UnionPost x.(t1) x.(t2) k <> Some false) /\
  SpecSb.prop_UnionModel x.(t1) x.(t2) <> Some false.
Definition P_sf (x : Input) : Prop :=
  SpecSf.prop_UnionValid x.(t1) x.(t2) <> Some false /\
  (forall k, SpecSf.prop_UnionPost x.(t1) x.(t2) k <> Some false) /\
  SpecSf.prop_UnionModel x.(t1) x.(t2) <> Some false.

Lemma P_sb_PU x : P_sb x <-> PU x.(t1) x.(t2) (Sb.union x.(t1) x.(t2)). Proof. reflexivity. Qed.
Lemma P_sf_PU x : P_sf x <-> PU x.(t1) x.(t2) (Sf.union x.(t1) x.(t2)). Proof. reflexivity. Qed.
Lemma sb_UV a b : SpecSb.prop_UnionValid a b = UV a b (Sb.union a b). Proof. reflexivity. Qed.
Lemma sb_UP a b k : SpecSb.prop_UnionPost a b k = UP a b (Sb.union a b) k. Proof. reflexivity. Qed.

Lemma valid_B x : valid x -> Bst x.(t1) /\ Bst x.(t2).
Proof. unfold valid. rewrite andb_true_iff, !isBST_Bst. tauto. Qed.

Notation U := Sb.union_.
Notation UF := Sf.union_.

Lemma tsize_size t0 : tsize t0 = size t0. Proof. induction t0; simpl; auto. Qed.

Lemma size_ind (Q : Tree -> Tree -> Prop) :
  (forall a b, (forall a' b', size a' + size b' < size a + size b -> Q a' b') -> Q a b) ->
  forall a b, Q a b.
Proof.
  intros H. assert (G : forall n a b, size a + size b < n -> Q a b).
  { induction n as [|n IH]; intros a b Hn; [lia|]. apply H. intros. apply IH. lia. }
  intros a b. apply (G (S (size a + size b))). lia.
Qed.

(* Union semantics with priority: s = false prefers a, s = true prefers b. *)
Definition usem_s (s : bool) (a b : Tree) (k : nat) : option nat := if s then usem b a k else usem a b k.

Lemma usem_s_swap s a b k : usem_s (negb s) b a k = usem_s s a b k.
Proof. destruct s; reflexivity. Qed.

Lemma find_gtc_none c t0 k0 : ForallT (fun x => c < x) t0 -> k0 <= c -> Sf.find k0 t0 = None.
Proof. intros H Hk. apply find_notin. intros Hin. rewrite ForallT_In in H. specialize (H _ Hin). lia. Qed.
Lemma find_ltc_none c t0 k0 : ForallT (fun x => x < c) t0 -> c <= k0 -> Sf.find k0 t0 = None.
Proof. intros H Hk. apply find_notin. intros Hin. rewrite ForallT_In in H. specialize (H _ Hin). lia. Qed.

Lemma find_node k0 l k' v r : Sf.find k0 (T l k' v r) =
  if k0 <? k' then Sf.find k0 l else if k' <? k0 then Sf.find k0 r else Some v.
Proof. reflexivity. Qed.

Lemma usem_cases s a b k0 : Sf.find k0 a = None -> Sf.find k0 b = None -> usem_s s a b k0 = None.
Proof. intros Ha Hb. unfold usem_s, usem. destruct s; rewrite ?Ha, ?Hb; reflexivity. Qed.

(* A finite search for a wrong lookup. *)
Lemma first_diff (l : list nat) (g h : nat -> option nat) :
  (forall k0, In k0 l -> g k0 = h k0) \/ (exists k0, In k0 l /\ g k0 <> h k0).
Proof.
  induction l as [|x l IH]; [left; intros _ []|].
  destruct (opt_dec (g x) (h x)) as [E1|N1]; [|right; exists x; simpl; auto].
  destruct IH as [H|(k0 & Hin & Hne)]; [left|right; exists k0; simpl; auto].
  intros k0 [<-|Hin]; auto.
Qed.

Lemma keys_InT k0 t0 : In k0 (SpecSf.keys t0) <-> InT k0 t0.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [tauto|].
  rewrite in_app_iff, IHl, IHr. intuition.
Qed.


Lemma below_eq : Sb.below = Sf.below. Proof. reflexivity. Qed.
Lemma above_eq : Sb.above = Sf.above. Proof. reflexivity. Qed.
Lemma below_k_eq : below_k = Sf.below. Proof. reflexivity. Qed.
Lemma above_k_eq : above_k = Sf.above. Proof. reflexivity. Qed.

Lemma U_0 a b : U a b 0 = E. Proof. destruct a; reflexivity. Qed.
Lemma U_node l1 k1 v1 r1 l2 k2 v2 r2 f :
  U (T l1 k1 v1 r1) (T l2 k2 v2 r2) (S f) =
  if k1 =? k2 then T (U l1 l2 f) k1 v1 (U r1 r2 f)
  else if k1 <? k2 then T (U l1 (Sf.below k1 l2) f) k1 v1 (U r1 (T (Sf.above k1 l2) k2 v2 r2) f)
  else U (T l2 k2 v2 r2) (T l1 k1 v1 r1) f.
Proof. reflexivity. Qed.

Lemma wv_E_l b s : wrong_value E b s = false. Proof. reflexivity. Qed.
Lemma wv_E_r a s : wrong_value a E s = false. Proof. destruct a; reflexivity. Qed.

Lemma wv_node la ka va ra lb kb vb rb s :
  wrong_value (T la ka va ra) (T lb kb vb rb) s =
  if ka =? kb then (s && negb (va =? vb)) || wrong_value la lb s || wrong_value ra rb s
  else if ka <? kb then
    (s && binds_other ka va (T lb kb vb rb)) || wrong_value la (Sf.below ka lb) s
      || wrong_value ra (T (Sf.above ka lb) kb vb rb) s
  else (negb s && binds_other kb vb (T la ka va ra)) || wrong_value lb (Sf.below kb la) (negb s)
      || wrong_value rb (T (Sf.above kb la) ka va ra) (negb s).
Proof.
  rewrite wrong_value_eq. destruct (Nat.eqb_spec ka kb); [reflexivity|].
  destruct (Nat.ltb_spec ka kb).
  - simpl. destruct (Nat.leb_spec ka kb); [|lia]. destruct (Nat.leb_spec kb ka); [lia|]. reflexivity.
  - rewrite wrong_value_eq. destruct (Nat.eqb_spec kb ka); [lia|]. destruct (Nat.ltb_spec kb ka); [|lia].
    simpl. destruct (Nat.leb_spec kb ka); [|lia]. destruct (Nat.leb_spec ka kb); [lia|]. reflexivity.
Qed.

Lemma binds_other_iff k0 v0 t0 : binds_other k0 v0 t0 = true <-> exists w, Sf.find k0 t0 = Some w /\ w <> v0.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [split; [discriminate|intros (w & H & _); discriminate]|].
  destruct (Nat.eqb_spec k0 k') as [<-|Hne].
  - rewrite Nat.ltb_irrefl. rewrite negb_true_iff, Nat.eqb_neq.
    split; [intros; eauto|intros (w & Hw & Hne); injection Hw as ->; auto].
  - destruct (Nat.ltb_spec k0 k'); [exact IHl|]. destruct (Nat.ltb_spec k' k0); [exact IHr|lia].
Qed.

Lemma U_FT P a b f : ForallT P a -> ForallT P b -> ForallT P (U a b f).
Proof.
  revert a b. induction f as [|f IH]; intros a b Ha Hb; [rewrite U_0; exact I|].
  destruct a as [|l1 k1 v1 r1]; [exact Hb|]. destruct b as [|l2 k2 v2 r2]; [exact Ha|].
  rewrite U_node. destruct Ha as (Hk1 & Hl1 & Hr1). destruct Hb as (Hk2 & Hl2 & Hr2).
  destruct (k1 =? k2); [refine (conj Hk1 (conj _ _)); apply IH; auto|].
  destruct (k1 <? k2).
  - refine (conj Hk1 (conj _ _)); apply IH; auto.
    + apply below_ForallT; auto.
    + refine (conj Hk2 (conj _ Hr2)). apply above_ForallT; auto.
  - apply IH; repeat split; auto.
Qed.

Lemma find_none_outside (Q : nat -> Prop) t0 k0 : ForallT Q t0 -> ~ Q k0 -> Sf.find k0 t0 = None.
Proof. intros H Hn. apply find_notin. intros Hin. rewrite ForallT_In in H. auto. Qed.

(* Lookups on a node, split at its key. *)
Lemma node_sem ml k1 v1 mr (g gl gr : nat -> option nat) (c : Prop) :
  ForallT (fun x => x < k1) ml -> ForallT (fun x => k1 < x) mr ->
  (forall k0, k1 <= k0 -> gl k0 = None) -> (forall k0, k0 <= k1 -> gr k0 = None) ->
  (forall k0, k0 < k1 -> g k0 = gl k0) -> (forall k0, k1 < k0 -> g k0 = gr k0) ->
  (Some v1 = g k1 <-> c) ->
  ((forall k0, Sf.find k0 (T ml k1 v1 mr) = g k0) <->
   c /\ (forall k0, Sf.find k0 ml = gl k0) /\ (forall k0, Sf.find k0 mr = gr k0)).
Proof.
  intros Hml Hmr Ngl Ngr Gl Gr Gc. split.
  - intros H. repeat split.
    + apply Gc. rewrite <- (H k1). simpl. rewrite Nat.ltb_irrefl. reflexivity.
    + intros k0. destruct (Nat.ltb_spec k0 k1).
      * rewrite <- Gl by auto. rewrite <- (H k0). simpl. destruct (Nat.ltb_spec k0 k1); [reflexivity|lia].
      * rewrite Ngl by lia. apply (find_none_outside _ _ _ Hml). lia.
    + intros k0. destruct (Nat.ltb_spec k1 k0).
      * rewrite <- Gr by auto. rewrite <- (H k0). simpl. destruct (Nat.ltb_spec k0 k1); [lia|].
        destruct (Nat.ltb_spec k1 k0); [reflexivity|lia].
      * rewrite Ngr by lia. apply (find_none_outside _ _ _ Hmr). lia.
  - intros (Hc & Hl & Hr) k0. simpl. destruct (Nat.ltb_spec k0 k1).
    + rewrite Gl by auto. apply Hl.
    + destruct (Nat.ltb_spec k1 k0).
      * rewrite Gr by auto. apply Hr.
      * assert (k0 = k1) by lia. subst. apply Gc, Hc.
Qed.

Lemma usem_s_find s a b k0 : usem_s s a b k0 =
  if s then match Sf.find k0 b with Some v => Some v | None => Sf.find k0 a end
  else match Sf.find k0 a with Some v => Some v | None => Sf.find k0 b end.
Proof. reflexivity. Qed.

(* The "<" arm: root a = k1 < k2 = root b. *)
Lemma lt8_case s l1 k1 v1 r1 l2 k2 v2 r2 ml mr :
  Bst (T l1 k1 v1 r1) -> Bst (T l2 k2 v2 r2) -> k1 < k2 ->
  ForallT (fun x => x < k1) ml -> ForallT (fun x => k1 < x) mr ->
  (wrong_value l1 (Sf.below k1 l2) s = false <-> forall k, Sf.find k ml = usem_s s l1 (Sf.below k1 l2) k) ->
  (wrong_value r1 (T (Sf.above k1 l2) k2 v2 r2) s = false <->
     forall k, Sf.find k mr = usem_s s r1 (T (Sf.above k1 l2) k2 v2 r2) k) ->
  (((s && binds_other k1 v1 (T l2 k2 v2 r2)) || wrong_value l1 (Sf.below k1 l2) s
      || wrong_value r1 (T (Sf.above k1 l2) k2 v2 r2) s) = false <->
   forall k, Sf.find k (T ml k1 v1 mr) = usem_s s (T l1 k1 v1 r1) (T l2 k2 v2 r2) k).
Proof.
  intros Ba Bb H12 Hml Hmr IHl IHr.
  pose proof Ba as (Hl1 & Hr1 & Bl1 & Br1). pose proof Bb as (Hl2 & Hr2 & Bl2 & Br2).
  assert (Hbl : ForallT (fun x => x < k1) (Sf.below k1 l2)) by (apply below_lt; auto).
  assert (Hab : ForallT (fun x => k1 < x) (T (Sf.above k1 l2) k2 v2 r2)).
  { refine (conj H12 (conj _ _)); [apply above_gt; auto|eapply ForallT_impl; [|exact Hr2]; simpl; intros; lia]. }
  rewrite !orb_false_iff, IHl, IHr.
  rewrite (node_sem ml k1 v1 mr _ (usem_s s l1 (Sf.below k1 l2)) (usem_s s r1 (T (Sf.above k1 l2) k2 v2 r2))
             ((s && binds_other k1 v1 (T l2 k2 v2 r2)) = false)); auto.
  - tauto.
  - intros k0 Hk. apply usem_cases; apply (find_none_outside (fun x => x < k1)); auto; lia.
  - intros k0 Hk. apply usem_cases; apply (find_none_outside (fun x => k1 < x)); auto; lia.
  - intros k0 Hk. rewrite !usem_s_find, below_find by auto.
    rewrite (find_node k0 l1 k1). destruct (Nat.ltb_spec k0 k1); [|lia].
    rewrite (find_node k0 l2 k2). destruct (Nat.ltb_spec k0 k2); [|lia]. reflexivity.
  - intros k0 Hk. rewrite !usem_s_find.
    assert (Ea : Sf.find k0 (T l2 k2 v2 r2) = Sf.find k0 (T (Sf.above k1 l2) k2 v2 r2)).
    { assert (Hab' : Sf.above k1 (T l2 k2 v2 r2) = T (Sf.above k1 l2) k2 v2 r2)
        by (simpl; destruct (Nat.leb_spec k2 k1); [lia|reflexivity]).
      rewrite <- Hab', above_find by auto. destruct (Nat.ltb_spec k1 k0); [reflexivity|lia]. }
    rewrite Ea, (find_node k0 l1 k1). destruct (Nat.ltb_spec k0 k1); [lia|].
    destruct (Nat.ltb_spec k1 k0); [reflexivity|lia].
  - rewrite usem_s_find, (find_node k1 l1 k1), Nat.ltb_irrefl.
    destruct s; unfold andb; cbv beta iota; [|split; reflexivity].
    destruct (Sf.find k1 (T l2 k2 v2 r2)) as [w|] eqn:Hw.
    + destruct (Nat.eqb_spec w v1) as [->|Hne].
      * split; [intros _|reflexivity]. apply not_true_iff_false. rewrite binds_other_iff.
        intros (w' & Hw' & Hne'). congruence.
      * split; [congruence|]. intros H. exfalso. apply (proj2 (not_true_iff_false _) H).
        apply binds_other_iff. eauto.
    + split; [intros _|reflexivity]. apply not_true_iff_false. rewrite binds_other_iff.
      intros (w' & Hw' & _). congruence.
Qed.

Lemma U_spec : forall a b f s, Bst a -> Bst b -> 2 * (size a + size b) < f ->
  Bst (U a b f) /\
  (wrong_value a b s = false <-> forall k, Sf.find k (U a b f) = usem_s s a b k).
Proof.
  intros a b. pattern a, b. apply size_ind. clear a b. intros a b IH f s Ba Bb Hf.
  destruct f as [|f]; [lia|].
  destruct a as [|l1 k1 v1 r1].
  { rewrite wv_E_l. change (U E b (S f)) with b. split; [exact Bb|]. split; [intros _|reflexivity].
    intros k0. unfold usem_s, usem. destruct s; simpl; [destruct (Sf.find k0 b)|]; reflexivity. }
  destruct b as [|l2 k2 v2 r2].
  { rewrite wv_E_r. change (U (T l1 k1 v1 r1) E (S f)) with (T l1 k1 v1 r1). split; [exact Ba|].
    split; [intros _|reflexivity]. intros k0. unfold usem_s, usem.
    destruct s; [reflexivity|]. destruct (Sf.find k0 (T l1 k1 v1 r1)); reflexivity. }
  simpl in Hf. rewrite wv_node, U_node.
  pose proof Ba as (Hl1 & Hr1 & Bl1 & Br1). pose proof Bb as (Hl2 & Hr2 & Bl2 & Br2).
  destruct (Nat.eqb_spec k1 k2) as [<-|Hne].
  - destruct (IH l1 l2 ltac:(simpl; lia) f s Bl1 Bl2 ltac:(lia)) as [BL SL].
    destruct (IH r1 r2 ltac:(simpl; lia) f s Br1 Br2 ltac:(lia)) as [BR SR].
    assert (FL : ForallT (fun x => x < k1) (U l1 l2 f)) by (apply U_FT; auto).
    assert (FR : ForallT (fun x => k1 < x) (U r1 r2 f)) by (apply U_FT; auto).
    split; [simpl; tauto|].
    rewrite !orb_false_iff, SL, SR.
    rewrite (node_sem _ k1 v1 _ _ (usem_s s l1 l2) (usem_s s r1 r2) ((s && negb (v1 =? v2)) = false)); auto.
    + tauto.
    + intros k0 Hk. apply usem_cases; apply (find_none_outside (fun x => x < k1)); auto; lia.
    + intros k0 Hk. apply usem_cases; apply (find_none_outside (fun x => k1 < x)); auto; lia.
    + intros k0 Hk. rewrite !usem_s_find, !(find_node k0 _ k1). destruct (Nat.ltb_spec k0 k1); [reflexivity|lia].
    + intros k0 Hk. rewrite !usem_s_find, !(find_node k0 _ k1).
      destruct (Nat.ltb_spec k0 k1); [lia|]. destruct (Nat.ltb_spec k1 k0); [reflexivity|lia].
    + rewrite usem_s_find, !(find_node k1 _ k1), Nat.ltb_irrefl.
      destruct s, (Nat.eqb_spec v1 v2); simpl; subst; split; intros; congruence.
  - destruct (Nat.ltb_spec k1 k2) as [H12|H21].
    + assert (Bbl : Bst (Sf.below k1 l2)) by (apply below_Bst; auto).
      assert (Bab : Bst (T (Sf.above k1 l2) k2 v2 r2)).
      { repeat split; auto; [|apply above_Bst; auto]. apply above_ForallT; auto. }
      pose proof (below_ForallT (fun _ => True) k1 l2) as _.
      assert (Sbl : size (Sf.below k1 l2) <= size l2).
      { clear. induction l2 as [|l IHl k' v' r IHr]; simpl; [lia|]. destruct (k1 <=? k'); simpl; lia. }
      assert (Sab : size (Sf.above k1 l2) <= size l2).
      { clear. induction l2 as [|l IHl k' v' r IHr]; simpl; [lia|]. destruct (k' <=? k1); simpl; lia. }
      destruct (IH l1 (Sf.below k1 l2) ltac:(simpl; lia) f s Bl1 Bbl ltac:(lia)) as [BL SL].
      destruct (IH r1 (T (Sf.above k1 l2) k2 v2 r2) ltac:(simpl; lia) f s Br1 Bab ltac:(simpl; lia)) as [BR SR].
      assert (FL : ForallT (fun x => x < k1) (U l1 (Sf.below k1 l2) f)) by (apply U_FT; auto; apply below_lt; auto).
      assert (FR : ForallT (fun x => k1 < x) (U r1 (T (Sf.above k1 l2) k2 v2 r2) f)).
      { apply U_FT; auto. refine (conj H12 (conj _ _)); [apply above_gt; auto|].
        eapply ForallT_impl; [|exact Hr2]; simpl; intros; lia. }
      split; [simpl; tauto|]. apply lt8_case; auto.
    + destruct f as [|f]; [lia|]. rewrite U_node.
      destruct (Nat.eqb_spec k2 k1); [lia|]. destruct (Nat.ltb_spec k2 k1); [|lia].
      assert (Bbl : Bst (Sf.below k2 l1)) by (apply below_Bst; auto).
      assert (Bab : Bst (T (Sf.above k2 l1) k1 v1 r1)).
      { repeat split; auto; [|apply above_Bst; auto]. apply above_ForallT; auto. }
      assert (Sbl : size (Sf.below k2 l1) <= size l1).
      { clear. induction l1 as [|l IHl k' v' r IHr]; simpl; [lia|]. destruct (k2 <=? k'); simpl; lia. }
      assert (Sab : size (Sf.above k2 l1) <= size l1).
      { clear. induction l1 as [|l IHl k' v' r IHr]; simpl; [lia|]. destruct (k' <=? k2); simpl; lia. }
      destruct (IH l2 (Sf.below k2 l1) ltac:(simpl; lia) f (negb s) Bl2 Bbl ltac:(lia)) as [BL SL].
      destruct (IH r2 (T (Sf.above k2 l1) k1 v1 r1) ltac:(simpl; lia) f (negb s) Br2 Bab ltac:(simpl; lia)) as [BR SR].
      assert (FL : ForallT (fun x => x < k2) (U l2 (Sf.below k2 l1) f)) by (apply U_FT; auto; apply below_lt; auto).
      assert (FR : ForallT (fun x => k2 < x) (U r2 (T (Sf.above k2 l1) k1 v1 r1) f)).
      { apply U_FT; auto. split; [lia|split]; [apply above_gt; auto|].
        eapply ForallT_impl; [|exact Hr1]; simpl; intros; lia. }
      split; [simpl; tauto|].
      rewrite (lt8_case (negb s) l2 k2 v2 r2 l1 k1 v1 r1); auto.
      split; intros H0 k0; [rewrite <- usem_s_swap|rewrite usem_s_swap]; apply H0.
      all: first [exact FL | exact FR | exact SL | exact SR].
Qed.

(* ---- BUG SOUNDNESS: valid ∧ b ⇒ UnionPost fails at a key of t1 or t2 (UnionValid holds). ---- *)
Theorem bug_soundness_f x f : valid x -> member x = true -> 2 * (size x.(t1) + size x.(t2)) < f ->
  Bst (U x.(t1) x.(t2) f) /\
  exists k, (InT k x.(t1) \/ InT k x.(t2)) /\ Sf.find k (U x.(t1) x.(t2) f) <> usem x.(t1) x.(t2) k.
Proof.
  intros Hv Hm Hf. destruct (valid_B x Hv) as [B1 B2].
  destruct (U_spec x.(t1) x.(t2) f false B1 B2 Hf) as [HB HS]. split; [exact HB|].
  destruct (first_diff (SpecSf.keys x.(t1) ++ SpecSf.keys x.(t2))
              (fun k => Sf.find k (U x.(t1) x.(t2) f)) (usem x.(t1) x.(t2))) as [Hall|(k0 & Hin & Hne)].
  - exfalso. unfold member in Hm.
    assert (Hsem : forall k, Sf.find k (U x.(t1) x.(t2) f) = usem_s false x.(t1) x.(t2) k).
    { intros k0. destruct (in_dec Nat.eq_dec k0 (SpecSf.keys x.(t1) ++ SpecSf.keys x.(t2))) as [Hi|Hn].
      - apply Hall, Hi.
      - rewrite in_app_iff, !keys_InT in Hn.
        assert (FU := U_FT (fun j => InT j x.(t1) \/ InT j x.(t2)) x.(t1) x.(t2) f).
        rewrite !ForallT_In in FU.
        rewrite find_notin; [|intros Hi; apply Hn, FU; auto].
        unfold usem_s, usem. rewrite !find_notin; tauto. }
    pose proof (proj2 HS Hsem). congruence.
  - exists k0. rewrite in_app_iff, !keys_InT in Hin. auto.
Qed.

Theorem bug_soundness x : valid x -> member x = true -> 2 * (size x.(t1) + size x.(t2)) < fuel ->
  exists k, (InT k x.(t1) \/ InT k x.(t2)) /\ SpecSb.prop_UnionPost x.(t1) x.(t2) k = Some false.
Proof.
  intros Hv Hm Hf. destruct (valid_B x Hv) as [B1 B2].
  destruct (bug_soundness_f x fuel Hv Hm Hf) as [_ (k0 & Hin & H)].
  exists k0. split; auto. rewrite sb_UP, UP_false by auto. exact H.
Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> 2 * (size x.(t1) + size x.(t2)) < fuel -> ~ P_sb x.
Proof. intros Hv Hm Hf (_ & HP & _). destruct (bug_soundness x Hv Hm Hf) as (k0 & _ & H). exact (HP k0 H). Qed.

(* ---- FIX SOUNDNESS, refined: ¬b ⇒ α(Sb) = α(Sf). ---- *)
Theorem refined_fix_soundness_f x f : valid x -> member x = false -> 2 * (size x.(t1) + size x.(t2)) < f ->
  alpha (U x.(t1) x.(t2) f) = alpha (UF x.(t1) x.(t2) f).
Proof.
  intros Hv Hm Hf. destruct (valid_B x Hv) as [B1 B2].
  destruct (U_spec x.(t1) x.(t2) f false B1 B2 Hf) as [BU HS].
  destruct (sf_union_sem _ _ f B1 B2 ltac:(lia)) as [BF FF].
  apply (alpha_of_sem _ _ x.(t1) x.(t2)); auto. apply HS, Hm.
Qed.

Theorem refined_fix_soundness x : valid x -> member x = false -> 2 * (size x.(t1) + size x.(t2)) < fuel ->
  alpha (Sb.union x.(t1) x.(t2)) = alpha (Sf.union x.(t1) x.(t2)).
Proof. apply refined_fix_soundness_f. Qed.

Theorem fix_soundness_P x : valid x -> member x = false -> 2 * (size x.(t1) + size x.(t2)) < fuel ->
  (P_sb x <-> P_sf x).
Proof.
  intros Hv Hm Hf. destruct (valid_B x Hv) as [B1 B2].
  rewrite P_sb_PU, P_sf_PU. apply P_factors; auto. apply refined_fix_soundness; auto.
Qed.

(* ---- FIX CORRECTNESS: valid ∧ b ⇒ P on Sf. ---- *)
Theorem fix_correctness x : valid x -> member x = true -> 2 * (size x.(t1) + size x.(t2)) < fuel ->
  SpecSf.prop_UnionValid x.(t1) x.(t2) = Some true /\
  (forall k, SpecSf.prop_UnionPost x.(t1) x.(t2) k = Some true) /\
  SpecSf.prop_UnionModel x.(t1) x.(t2) = Some true.
Proof.
  intros Hv _ Hf. destruct (valid_B x Hv) as [B1 B2].
  repeat split; [apply sf_union_valid|intros; apply sf_union_post|apply sf_union_model]; auto; lia.
Qed.

Theorem fix_correctness_P x : valid x -> member x = true -> 2 * (size x.(t1) + size x.(t2)) < fuel -> P_sf x.
Proof.
  intros Hv Hm Hf. destruct (fix_correctness x Hv Hm Hf) as (H1 & H2 & H3).
  repeat split; [rewrite H1| intros k; rewrite H2 |rewrite H3]; discriminate.
Qed.

(* ---- EXACT FOOTPRINT: r = Agree (the Lean r: the buggy recursion never takes its swap arm). ---- *)
Fixpoint Agree (a b : Tree) : Prop :=
  match a, b with
  | E, _ => True
  | T _ _ _ _, E => True
  | T l1 k1 _ r1, T l2 k2 v2 r2 =>
      k1 <= k2 /\ Agree l1 (Sf.below k1 (T l2 k2 v2 r2)) /\ Agree r1 (Sf.above k1 (T l2 k2 v2 r2))
  end.

Lemma UF_node l1 k1 v1 r1 b f :
  UF (T l1 k1 v1 r1) b (S f) = match b with E => T l1 k1 v1 r1 | _ => T (UF l1 (Sf.below k1 b) f) k1 v1 (UF r1 (Sf.above k1 b) f) end.
Proof. destruct b; reflexivity. Qed.

Lemma below_size k0 t0 : size (Sf.below k0 t0) <= size t0.
Proof. induction t0 as [|l IHl k' v' r IHr]; simpl; [lia|]. destruct (k0 <=? k'); simpl; lia. Qed.
Lemma above_size k0 t0 : size (Sf.above k0 t0) <= size t0.
Proof. induction t0 as [|l IHl k' v' r IHr]; simpl; [lia|]. destruct (k' <=? k0); simpl; lia. Qed.

Lemma agree_iff_f : forall a b f, Bst a -> Bst b -> 2 * (size a + size b) < f ->
  (U a b f = UF a b f <-> Agree a b).
Proof.
  induction a as [|l1 IHl k1 v1 r1 IHr]; intros b f Ba Bb Hf; destruct f as [|f]; try lia.
  - simpl. tauto.
  - destruct b as [|l2 k2 v2 r2]; [simpl; tauto|].
    rewrite U_node, UF_node. simpl Agree.
    pose proof Ba as (Hl1 & Hr1 & Bl1 & Br1).
    pose proof (below_size k1 (T l2 k2 v2 r2)). pose proof (above_size k1 (T l2 k2 v2 r2)).
    simpl in Hf.
    destruct (Nat.eqb_spec k1 k2) as [<-|Hne].
    + rewrite <- (IHl (Sf.below k1 (T l2 k1 v2 r2)) f), <- (IHr (Sf.above k1 (T l2 k1 v2 r2)) f)
        by (auto using below_Bst, above_Bst; simpl in *; lia).
      assert (Eb : Sf.below k1 (T l2 k1 v2 r2) = l2).
      { simpl. rewrite Nat.leb_refl. destruct Bb as (Hl2 & _). clear -Hl2.
        induction l2 as [|l IHl k' v' r IHr]; simpl in *; [reflexivity|]. destruct Hl2 as (H1 & H2 & H3).
        destruct (Nat.leb_spec k1 k'); [lia|]. now rewrite IHr. }
      assert (Ea : Sf.above k1 (T l2 k1 v2 r2) = r2).
      { simpl. rewrite Nat.leb_refl. destruct Bb as (_ & Hr2 & _). clear -Hr2.
        induction r2 as [|l IHl k' v' r IHr]; simpl in *; [reflexivity|]. destruct Hr2 as (H1 & H2 & H3).
        destruct (Nat.leb_spec k' k1); [lia|]. now rewrite IHl. }
      rewrite Eb, Ea. split; [intros Heq0; injection Heq0; auto|intros (_ & -> & ->); reflexivity].
    + destruct (Nat.ltb_spec k1 k2) as [H12|H21].
      * assert (Eb : Sf.below k1 (T l2 k2 v2 r2) = Sf.below k1 l2)
          by (simpl; destruct (Nat.leb_spec k1 k2); [reflexivity|lia]).
        assert (Ea : Sf.above k1 (T l2 k2 v2 r2) = T (Sf.above k1 l2) k2 v2 r2)
          by (simpl; destruct (Nat.leb_spec k2 k1); [lia|reflexivity]).
        rewrite <- (IHl (Sf.below k1 (T l2 k2 v2 r2)) f), <- (IHr (Sf.above k1 (T l2 k2 v2 r2)) f)
          by (auto using below_Bst, above_Bst; simpl in *; lia).
        rewrite Eb, Ea. split; [intros Heq0; injection Heq0; intros; repeat split; auto; lia|].
        intros (_ & -> & ->). reflexivity.
      * split; [|intros (Hc & _); lia].
        destruct f as [|f]; [lia|]. rewrite U_node.
        destruct (Nat.eqb_spec k2 k1); [lia|]. destruct (Nat.ltb_spec k2 k1); [|lia].
        intros Heq. injection Heq as _ Hk _ _. lia.
Qed.

Theorem footprint_iff x : valid x -> 2 * (size x.(t1) + size x.(t2)) < fuel ->
  (Sb.union x.(t1) x.(t2) = Sf.union x.(t1) x.(t2) <-> Agree x.(t1) x.(t2)).
Proof. intros Hv Hf. destruct (valid_B x Hv). apply agree_iff_f; auto. Qed.

Theorem footprint_sound x : valid x -> 2 * (size x.(t1) + size x.(t2)) < fuel -> Agree x.(t1) x.(t2) ->
  Sb.union x.(t1) x.(t2) = Sf.union x.(t1) x.(t2).
Proof. intros Hv Hf. apply footprint_iff; auto. Qed.

Theorem footprint_exact x : valid x -> 2 * (size x.(t1) + size x.(t2)) < fuel -> ~ Agree x.(t1) x.(t2) ->
  Sb.union x.(t1) x.(t2) <> Sf.union x.(t1) x.(t2).
Proof. intros Hv Hf Hr Heq. apply Hr, footprint_iff; auto. Qed.

Theorem member_changes x : valid x -> 2 * (size x.(t1) + size x.(t2)) < fuel -> member x = true ->
  Sb.union x.(t1) x.(t2) <> Sf.union x.(t1) x.(t2).
Proof.
  intros Hv Hf Hm Heq. apply (bug_soundness_P x Hv Hm Hf).
  rewrite P_sb_PU, Heq, <- P_sf_PU. apply fix_correctness_P; auto.
Qed.

(* F ∖ b ≠ ∅: a swap with no shared key. *)
Definition collateral_x : Input := {| t1 := T E 1 0 E; t2 := T E 0 0 E |}.

Theorem collateral : valid collateral_x /\ member collateral_x = false /\
  forall f, 2 * (size collateral_x.(t1) + size collateral_x.(t2)) < f ->
    U collateral_x.(t1) collateral_x.(t2) f <> UF collateral_x.(t1) collateral_x.(t2) f.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. intros f Hf.
  rewrite agree_iff_f by (simpl; auto; lia). simpl. lia.
Qed.
