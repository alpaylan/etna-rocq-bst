(* etna-rocq-bst union_7. S = union(t1, t2) (= union_ t1 t2 fuel); Sb = RE.bst.gen.Sb_union_7,
   Sf = RE.bst.gen.Sf; valid x = isBST t1 ∧ isBST t2; P = UnionValid ∧ UnionPost (every k) ∧
   UnionModel; b = Pred.member (= bad t1 t2 false).
   Fuel: Sb's swap arm spends fuel without shrinking the trees, so the claims assume
   2 * (size t1 + size t2) < fuel (Lean: size t1 + size t2 <= 4999 with FUEL = 10000). *)
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.bst.gen Require Import Base.
From RE.bst.gen Require Sf SpecSf Sb_union_7 SpecSb_union_7.
From RE.bst Require Import BstLib BstSf BstUnion.
From RE.bst.union_7 Require Import Pred.
Module Sb := Sb_union_7.
Module SpecSb := SpecSb_union_7.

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

Lemma hkg_iff t0 k0 : has_key_ge t0 k0 = false <-> ForallT (fun x => x < k0) t0.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [tauto|].
  rewrite !orb_false_iff, IHl, IHr, Nat.leb_gt. tauto.
Qed.

Lemma hkl_iff t0 k0 : has_key_le t0 k0 = false <-> ForallT (fun x => k0 < x) t0.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [tauto|].
  rewrite !orb_false_iff, IHl, IHr, Nat.leb_gt. tauto.
Qed.

(* Union semantics with priority: s = false prefers a, s = true prefers b. *)
Definition usem_s (s : bool) (a b : Tree) (k : nat) : option nat := if s then usem b a k else usem a b k.

Lemma usem_s_swap s a b k : usem_s (negb s) b a k = usem_s s a b k.
Proof. destruct s; reflexivity. Qed.

Lemma U_FT P a b f : ForallT P a -> ForallT P b -> ForallT P (U a b f).
Proof.
  revert a b. induction f as [|f IH]; intros a b Ha Hb; simpl; [exact I|].
  destruct a as [|l1 k1 v1 r1]; [exact Hb|]. destruct b as [|l2 k2 v2 r2]; [exact Ha|].
  destruct (k1 =? k2); [simpl in *; intuition|].
  destruct (k1 <? k2); [simpl in *; intuition|]. apply IH; auto.
Qed.

Lemma U_FT_inv P : forall a b f, 2 * (size a + size b) < f ->
  ForallT P (U a b f) -> ForallT P a /\ ForallT P b.
Proof.
  intros a b. pattern a, b. apply size_ind. clear a b. intros a b IH f Hf H.
  destruct f as [|f]; [lia|].
  destruct a as [|l1 k1 v1 r1]; [split; [exact I|exact H]|].
  destruct b as [|l2 k2 v2 r2]; [split; [exact H|exact I]|].
  simpl in Hf. simpl in H.
  destruct (Nat.eqb_spec k1 k2) as [<-|].
  - simpl in H. destruct H as (Hk & HL & HR).
    destruct (IH l1 l2 ltac:(simpl; lia) f ltac:(lia) HL). destruct (IH r1 r2 ltac:(simpl; lia) f ltac:(lia) HR).
    simpl; tauto.
  - destruct (Nat.ltb_spec k1 k2).
    + simpl in H. destruct H as (Hk & HL & Hk2 & HM & HR).
      destruct (IH r1 l2 ltac:(simpl; lia) f ltac:(lia) HM). simpl; tauto.
    + destruct f as [|f]; [lia|]. simpl in H.
      destruct (Nat.eqb_spec k2 k1); [lia|]. destruct (Nat.ltb_spec k2 k1); [|lia].
      simpl in H. destruct H as (Hk & HL & Hk2 & HM & HR).
      destruct (IH r2 l1 ltac:(simpl; lia) f ltac:(lia) HM). simpl; tauto.
Qed.

Lemma U_FT_iff P a b f : 2 * (size a + size b) < f ->
  (ForallT P (U a b f) <-> ForallT P a /\ ForallT P b).
Proof. intros Hf. split; [apply U_FT_inv; auto|intros []; apply U_FT; auto]. Qed.

Lemma find_none_FT k0 t0 (P : nat -> Prop) : ForallT P t0 -> ~ P k0 -> Sf.find k0 t0 = None.
Proof. intros H Hn. apply find_notin. intros Hin. rewrite ForallT_In in H. auto. Qed.


Lemma find_gtc_none c t0 k0 : ForallT (fun x => c < x) t0 -> k0 <= c -> Sf.find k0 t0 = None.
Proof. intros H Hk. apply find_notin. intros Hin. rewrite ForallT_In in H. specialize (H _ Hin). lia. Qed.
Lemma find_ltc_none c t0 k0 : ForallT (fun x => x < c) t0 -> c <= k0 -> Sf.find k0 t0 = None.
Proof. intros H Hk. apply find_notin. intros Hin. rewrite ForallT_In in H. specialize (H _ Hin). lia. Qed.

Lemma find_node k0 l k' v r : Sf.find k0 (T l k' v r) =
  if k0 <? k' then Sf.find k0 l else if k' <? k0 then Sf.find k0 r else Some v.
Proof. reflexivity. Qed.

Lemma usem_cases s a b k0 : Sf.find k0 a = None -> Sf.find k0 b = None -> usem_s s a b k0 = None.
Proof. intros Ha Hb. unfold usem_s, usem. destruct s; rewrite ?Ha, ?Hb; reflexivity. Qed.

(* The "<" arm, pointwise: root a = k1 < k2 = root b, output T l1 k1 v1 (T m k2 v2 r2) with m
   holding the keys of r1 and l2. *)
Lemma lt_point s l1 k1 v1 r1 l2 k2 v2 r2 m k0 :
  Bst (T l1 k1 v1 r1) -> Bst (T l2 k2 v2 r2) -> k1 < k2 ->
  ForallT (fun x => x < k2) r1 -> ForallT (fun x => k1 < x) l2 ->
  ForallT (fun x => k1 < x) m -> ForallT (fun x => x < k2) m ->
  (Sf.find k0 (T l1 k1 v1 (T m k2 v2 r2)) = usem_s s (T l1 k1 v1 r1) (T l2 k2 v2 r2) k0 <->
   Sf.find k0 m = usem_s s r1 l2 k0).
Proof.
  intros (Hl1 & Hr1 & _ & _) (Hl2 & Hr2 & _ & _) H12 Hg Hle Hm1 Hm2.
  assert (Hk1r2 : ForallT (fun x => k1 < x) r2) by (eapply ForallT_impl; [|exact Hr2]; simpl; intros; lia).
  assert (Hl1k2 : ForallT (fun x => x < k2) l1) by (eapply ForallT_impl; [|exact Hl1]; simpl; intros; lia).
  unfold usem_s, usem. rewrite !find_node.
  destruct (lt_eq_lt_dec k0 k1) as [[Hlt|<-]|Hgt].
  - destruct (Nat.ltb_spec k0 k1); [|lia].
    rewrite (find_gtc_none k1 m), (find_gtc_none k1 r1), (find_gtc_none k1 l2), (find_gtc_none k1 r2) by (auto; lia).
    destruct (Nat.ltb_spec k0 k2); [|lia]. destruct s; [destruct (Sf.find k0 l1)|destruct (Sf.find k0 l1)]; tauto.
  - rewrite Nat.ltb_irrefl.
    rewrite (find_gtc_none k0 m), (find_gtc_none k0 r1), (find_gtc_none k0 l2) by (auto; lia).
    destruct (Nat.ltb_spec k0 k2); [|lia]. destruct s; tauto.
  - destruct (Nat.ltb_spec k0 k1); [lia|]. destruct (Nat.ltb_spec k1 k0); [|lia].
    destruct (lt_eq_lt_dec k0 k2) as [[Hlt2|<-]|Hgt2].
    + destruct (Nat.ltb_spec k0 k2); [|lia]. tauto.
    + rewrite Nat.ltb_irrefl.
      rewrite (find_ltc_none k0 m), (find_ltc_none k0 r1), (find_ltc_none k0 l2) by (auto; lia).
      destruct s; tauto.
    + destruct (Nat.ltb_spec k0 k2); [lia|]. destruct (Nat.ltb_spec k2 k0); [|lia].
      rewrite (find_ltc_none k2 m), (find_ltc_none k2 r1), (find_ltc_none k2 l2) by (auto; lia).
      destruct s; [destruct (Sf.find k0 r2)|destruct (Sf.find k0 r2)]; tauto.
Qed.

Lemma lt_case s l1 k1 v1 r1 l2 k2 v2 r2 m :
  Bst (T l1 k1 v1 r1) -> Bst (T l2 k2 v2 r2) -> k1 < k2 ->
  (forall P, ForallT P m <-> ForallT P r1 /\ ForallT P l2) ->
  (bad r1 l2 s = false <-> Bst m /\ forall k, Sf.find k m = usem_s s r1 l2 k) ->
  ((has_key_ge r1 k2 || has_key_le l2 k1 || bad r1 l2 s) = false <->
   Bst (T l1 k1 v1 (T m k2 v2 r2)) /\
   forall k, Sf.find k (T l1 k1 v1 (T m k2 v2 r2)) = usem_s s (T l1 k1 v1 r1) (T l2 k2 v2 r2) k).
Proof.
  intros Ba Bb H12 Hm IH.
  pose proof Ba as (Hl1 & Hr1 & Bl1 & Br1). pose proof Bb as (Hl2 & Hr2 & Bl2 & Br2).
  rewrite !orb_false_iff, hkg_iff, hkl_iff, IH.
  assert (Hk1r2 : ForallT (fun x => k1 < x) r2) by (eapply ForallT_impl; [|exact Hr2]; simpl; intros; lia).
  assert (HBu : Bst (T l1 k1 v1 (T m k2 v2 r2)) <->
                ForallT (fun x => x < k2) r1 /\ ForallT (fun x => k1 < x) l2 /\ Bst m).
  { change (Bst (T l1 k1 v1 (T m k2 v2 r2))) with
      (ForallT (fun x => x < k1) l1 /\ (k1 < k2 /\ ForallT (fun x => k1 < x) m /\ ForallT (fun x => k1 < x) r2)
       /\ Bst l1 /\ (ForallT (fun x => x < k2) m /\ ForallT (fun x => k2 < x) r2 /\ Bst m /\ Bst r2)).
    rewrite !Hm. tauto. }
  rewrite HBu. split.
  - intros [[Hg Hle] [BM FM]]. split; [tauto|]. intros k0.
    apply (lt_point s l1 k1 v1 r1 l2 k2 v2 r2 m k0); auto; apply Hm; auto.
  - intros [(Hg & Hle & BM) FU]. split; [tauto|]. split; [exact BM|]. intros k0.
    apply (lt_point s l1 k1 v1 r1 l2 k2 v2 r2 m k0); auto; apply Hm; auto.
Qed.

Lemma U_node l1 k1 v1 r1 l2 k2 v2 r2 f :
  U (T l1 k1 v1 r1) (T l2 k2 v2 r2) (S f) =
  if k1 =? k2 then T (U l1 l2 f) k1 v1 (U r1 r2 f)
  else if k1 <? k2 then T l1 k1 v1 (T (U r1 l2 f) k2 v2 r2)
  else U (T l2 k2 v2 r2) (T l1 k1 v1 r1) f.
Proof. reflexivity. Qed.

Lemma bad_E_l b s : bad E b s = false. Proof. reflexivity. Qed.
Lemma bad_E_r a s : bad a E s = false. Proof. destruct a; reflexivity. Qed.

(* Sb's union is a BST with the s-priority lookups exactly when `bad` is false. *)
Lemma U_spec : forall a b f s, Bst a -> Bst b -> 2 * (size a + size b) < f ->
  (bad a b s = false <-> Bst (U a b f) /\ forall k, Sf.find k (U a b f) = usem_s s a b k).
Proof.
  intros a b. pattern a, b. apply size_ind. clear a b. intros a b IH f s Ba Bb Hf.
  destruct f as [|f]; [lia|].
  destruct a as [|l1 k1 v1 r1].
  { rewrite bad_E_l. change (U E b (S f)) with b. split; [intros _|tauto]. split; [exact Bb|].
    intros k0. unfold usem_s, usem. destruct s; simpl; [destruct (Sf.find k0 b)|]; reflexivity. }
  destruct b as [|l2 k2 v2 r2].
  { rewrite bad_E_r. change (U (T l1 k1 v1 r1) E (S f)) with (T l1 k1 v1 r1). split; [intros _|tauto].
    split; [exact Ba|]. intros k0. unfold usem_s, usem.
    destruct s; [reflexivity|]. destruct (Sf.find k0 (T l1 k1 v1 r1)); reflexivity. }
  simpl in Hf. rewrite bad_node, U_node.
  pose proof Ba as (Hl1 & Hr1 & Bl1 & Br1). pose proof Bb as (Hl2 & Hr2 & Bl2 & Br2).
  destruct (Nat.eqb_spec k1 k2) as [<-|Hne].
  - (* equal roots *)
    rewrite !orb_false_iff.
    rewrite (IH l1 l2 ltac:(simpl; lia) f s Bl1 Bl2 ltac:(lia)).
    rewrite (IH r1 r2 ltac:(simpl; lia) f s Br1 Br2 ltac:(lia)).
    assert (FL : ForallT (fun x => x < k1) (U l1 l2 f)) by (apply U_FT; auto).
    assert (FR : ForallT (fun x => k1 < x) (U r1 r2 f)) by (apply U_FT; auto).
    assert (HB : Bst (T (U l1 l2 f) k1 v1 (U r1 r2 f)) <-> Bst (U l1 l2 f) /\ Bst (U r1 r2 f))
      by (simpl; tauto).
    rewrite HB.
    assert (Hpt : forall k0,
      Sf.find k0 (T (U l1 l2 f) k1 v1 (U r1 r2 f)) = usem_s s (T l1 k1 v1 r1) (T l2 k1 v2 r2) k0 <->
      (k0 < k1 -> Sf.find k0 (U l1 l2 f) = usem_s s l1 l2 k0) /\
      (k0 = k1 -> (s && negb (v1 =? v2)) = false) /\
      (k1 < k0 -> Sf.find k0 (U r1 r2 f) = usem_s s r1 r2 k0)).
    { intros k0. unfold usem_s, usem. rewrite !find_node.
      destruct (lt_eq_lt_dec k0 k1) as [[Hlt|<-]|Hgt].
      - destruct (Nat.ltb_spec k0 k1); [|lia]. split; [intros Hx; repeat split; auto; lia|].
        intros (Hx & _ & _). apply Hx; auto.
      - rewrite Nat.ltb_irrefl. split.
        + intros Heq. split; [intros; lia|]. split; [|intros; lia]. intros _.
          destruct s; simpl in *; [|reflexivity]. injection Heq as ->. rewrite Nat.eqb_refl. reflexivity.
        + intros (_ & Hs & _). specialize (Hs eq_refl).
          destruct s; simpl in *; [|reflexivity].
          destruct (Nat.eqb_spec v1 v2); [subst; reflexivity|discriminate].
      - destruct (Nat.ltb_spec k0 k1); [lia|]. destruct (Nat.ltb_spec k1 k0); [|lia].
        split; [intros Hx; repeat split; auto; lia|]. intros (_ & _ & Hx). apply Hx; auto. }
    assert (NL : forall k0, k1 <= k0 -> Sf.find k0 (U l1 l2 f) = None /\ usem_s s l1 l2 k0 = None).
    { intros k0 Hk. split; [apply (find_ltc_none k1); auto|].
      apply usem_cases; apply (find_ltc_none k1); auto. }
    assert (NR : forall k0, k0 <= k1 -> Sf.find k0 (U r1 r2 f) = None /\ usem_s s r1 r2 k0 = None).
    { intros k0 Hk. split; [apply (find_gtc_none k1); auto|].
      apply usem_cases; apply (find_gtc_none k1); auto. }
    split.
    + intros ((Hs & [BL SL]) & [BR SR]). split; [tauto|]. intros k0. apply Hpt.
      repeat split; intros; subst; auto.
    + intros [[BL BR] SU]. repeat split; auto.
      * pose proof (proj1 (Hpt k1) (SU k1)) as (_ & H & _). apply H; reflexivity.
      * intros k0. destruct (Nat.ltb_spec k0 k1).
        -- apply (proj1 (Hpt k0) (SU k0)); auto.
        -- destruct (NL k0 ltac:(lia)) as [-> ->]. reflexivity.
      * intros k0. destruct (Nat.ltb_spec k1 k0).
        -- apply (proj1 (Hpt k0) (SU k0)); auto.
        -- destruct (NR k0 ltac:(lia)) as [-> ->]. reflexivity.
  - destruct (Nat.ltb_spec k1 k2) as [H12|H21].
    + apply lt_case; auto.
      * intros P. apply U_FT_iff. lia.
      * apply IH; auto. simpl; lia. lia.
    + destruct f as [|f]; [lia|]. rewrite U_node.
      destruct (Nat.eqb_spec k2 k1); [lia|]. destruct (Nat.ltb_spec k2 k1); [|lia].
      assert (Hsw : forall k0, usem_s (negb s) (T l2 k2 v2 r2) (T l1 k1 v1 r1) k0 = usem_s s (T l1 k1 v1 r1) (T l2 k2 v2 r2) k0)
        by (intros; apply usem_s_swap).
      rewrite (lt_case (negb s) l2 k2 v2 r2 l1 k1 v1 r1 (U r2 l1 f)); auto.
      * split; intros [B0 F0]; split; auto; intros k0; [rewrite <- Hsw|rewrite Hsw]; auto.
      * intros P. apply U_FT_iff. lia.
      * apply IH; auto. simpl; lia. lia.
Qed.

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

(* ---- BUG SOUNDNESS: valid ∧ b ⇒ UnionValid fails, or UnionPost fails at a key of t1 or t2. ---- *)
Theorem bug_soundness_f x f : valid x -> member x = true -> 2 * (size x.(t1) + size x.(t2)) < f ->
  ~ Bst (U x.(t1) x.(t2) f) \/
  exists k, (InT k x.(t1) \/ InT k x.(t2)) /\ Sf.find k (U x.(t1) x.(t2) f) <> usem x.(t1) x.(t2) k.
Proof.
  intros Hv Hm Hf. destruct (valid_B x Hv) as [B1 B2].
  destruct (SpecSf.isBST (U x.(t1) x.(t2) f)) eqn:HB; [|left; rewrite <- isBST_false; exact HB].
  apply isBST_Bst in HB. right.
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
    pose proof (proj2 (U_spec x.(t1) x.(t2) f false B1 B2 Hf) (conj HB Hsem)). congruence.
  - exists k0. rewrite in_app_iff, !keys_InT in Hin. auto.
Qed.

Theorem bug_soundness x : valid x -> member x = true -> 2 * (size x.(t1) + size x.(t2)) < fuel ->
  SpecSb.prop_UnionValid x.(t1) x.(t2) = Some false \/
  exists k, (InT k x.(t1) \/ InT k x.(t2)) /\ SpecSb.prop_UnionPost x.(t1) x.(t2) k = Some false.
Proof.
  intros Hv Hm Hf. destruct (valid_B x Hv) as [B1 B2].
  destruct (bug_soundness_f x fuel Hv Hm Hf) as [H|(k0 & Hin & H)].
  - left. rewrite sb_UV, UV_false by auto. exact H.
  - right. exists k0. split; auto. rewrite sb_UP, UP_false by auto. exact H.
Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> 2 * (size x.(t1) + size x.(t2)) < fuel -> ~ P_sb x.
Proof.
  intros Hv Hm Hf (HV & HP & _). destruct (bug_soundness x Hv Hm Hf) as [H|(k0 & _ & H)].
  - exact (HV H).
  - exact (HP k0 H).
Qed.

(* ---- FIX SOUNDNESS, refined: ¬b ⇒ α(Sb) = α(Sf). ---- *)
Theorem refined_fix_soundness_f x f : valid x -> member x = false -> 2 * (size x.(t1) + size x.(t2)) < f ->
  alpha (U x.(t1) x.(t2) f) = alpha (UF x.(t1) x.(t2) f).
Proof.
  intros Hv Hm Hf. destruct (valid_B x Hv) as [B1 B2].
  destruct (proj1 (U_spec x.(t1) x.(t2) f false B1 B2 Hf) Hm) as [BU FU].
  destruct (sf_union_sem _ _ f B1 B2 ltac:(lia)) as [BF FF].
  apply (alpha_of_sem _ _ x.(t1) x.(t2)); auto.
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

(* ---- EXACT FOOTPRINT: r = Agree (the Lean r). ---- *)
Fixpoint Agree (a b : Tree) : Prop :=
  match a, b with
  | E, _ => True
  | T _ _ _ _, E => True
  | T l1 k1 _ r1, T l2 k2 v2 r2 =>
      if k1 =? k2 then Agree l1 l2 /\ Agree r1 r2
      else k1 < k2 /\ r1 = E /\ ForallT (fun j => k1 < j) (T l2 k2 v2 r2)
  end.

Lemma below_id k0 t0 : ForallT (fun j => j < k0) t0 -> Sf.below k0 t0 = t0.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [reflexivity|]. intros (H1 & H2 & H3).
  destruct (Nat.leb_spec k0 k'); [lia|]. now rewrite IHr.
Qed.
Lemma above_id k0 t0 : ForallT (fun j => k0 < j) t0 -> Sf.above k0 t0 = t0.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [reflexivity|]. intros (H1 & H2 & H3).
  destruct (Nat.leb_spec k' k0); [lia|]. now rewrite IHl.
Qed.
Lemma below_gt k0 t0 : ForallT (fun j => k0 < j) t0 -> Sf.below k0 t0 = E.
Proof.
  induction t0 as [|l IHl k' v' r IHr]; simpl; [reflexivity|]. intros (H1 & H2 & H3).
  destruct (Nat.leb_spec k0 k'); [auto|lia].
Qed.
Lemma UF_node l1 k1 v1 r1 b f :
  UF (T l1 k1 v1 r1) b (S f) = match b with E => T l1 k1 v1 r1 | _ => T (UF l1 (Sf.below k1 b) f) k1 v1 (UF r1 (Sf.above k1 b) f) end.
Proof. destruct b; reflexivity. Qed.
Lemma UF_E_l b f : UF E b (S f) = b. Proof. reflexivity. Qed.
Lemma UF_E_r a f : 0 < f -> UF a E f = a.
Proof. destruct f; [lia|]. destruct a; reflexivity. Qed.
Lemma U_E_l b f : U E b (S f) = b. Proof. reflexivity. Qed.

Lemma agree_iff_f : forall a b f, Bst a -> Bst b -> 2 * (size a + size b) < f ->
  (U a b f = UF a b f <-> Agree a b).
Proof.
  induction a as [|l1 IHl k1 v1 r1 IHr]; intros b f Ba Bb Hf; destruct f as [|f]; try lia.
  - simpl. tauto.
  - destruct b as [|l2 k2 v2 r2]; [simpl; tauto|].
    simpl in Hf. rewrite U_node, UF_node.
    pose proof Ba as (Hl1 & Hr1 & Bl1 & Br1). pose proof Bb as (Hl2 & Hr2 & Bl2 & Br2).
    simpl Agree. destruct (Nat.eqb_spec k1 k2) as [<-|Hne].
    + assert (Eb : Sf.below k1 (T l2 k1 v2 r2) = l2) by (simpl; rewrite Nat.leb_refl; apply below_id; auto).
      assert (Ea : Sf.above k1 (T l2 k1 v2 r2) = r2) by (simpl; rewrite Nat.leb_refl; apply above_id; auto).
      rewrite Eb, Ea, <- (IHl l2 f), <- (IHr r2 f) by (auto; lia).
      split; [intros H; injection H; auto|intros [-> ->]; reflexivity].
    + destruct (Nat.ltb_spec k1 k2) as [H12|H21].
      * split.
        -- intros Heq.
           assert (HB : Bst (UF (T l1 k1 v1 r1) (T l2 k2 v2 r2) (S f)))
             by (apply union_correct; simpl; auto; lia).
           rewrite UF_node, <- Heq in HB.
           destruct HB as (_ & (_ & Hm1 & _) & _ & Hm2 & _).
           rewrite U_FT_iff in Hm1, Hm2 by lia.
           destruct Hm1 as [_ Hle]. destruct Hm2 as [Hg _].
           assert (Hgt : ForallT (fun j => k1 < j) (T l2 k2 v2 r2))
             by (repeat split; auto; eapply ForallT_impl; [|exact Hr2]; simpl; intros; lia).
           split; [exact H12|]. split; [|exact Hgt].
           rewrite (above_id _ _ Hgt) in Heq. injection Heq as _ Hr.
           destruct r1 as [|rl kr vr rr]; [reflexivity|].
           destruct f as [|f]; [simpl in Hf; lia|].
           rewrite UF_node in Hr. injection Hr as _ Hk _ _. simpl in Hg. lia.
        -- intros (_ & -> & Hgt). change (ForallT (fun j => k1 < j) (T l2 k2 v2 r2)) in Hgt.
           rewrite (below_gt _ _ Hgt), (above_id _ _ Hgt).
           rewrite UF_E_r by lia. destruct f as [|f]; [lia|]. rewrite U_E_l, UF_E_l. reflexivity.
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

Definition collateral_x : Input := {| t1 := T E 0 0 (T E 1 0 E); t2 := T E 2 0 E |}.

Theorem collateral : valid collateral_x /\ member collateral_x = false /\
  forall f, 2 * (size collateral_x.(t1) + size collateral_x.(t2)) < f ->
    U collateral_x.(t1) collateral_x.(t2) f <> UF collateral_x.(t1) collateral_x.(t2) f.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. intros f Hf.
  rewrite agree_iff_f by (simpl; auto; lia). simpl. intros (_ & H & _). discriminate.
Qed.
