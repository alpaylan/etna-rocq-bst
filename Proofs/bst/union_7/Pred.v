(* Translation of etna-bst/union_7/check/src/pred.rs (blind predicate; i32 -> nat).
   NON-LITERAL (termination): Rust's `bad` calls `bad(b, a, !swapped)` in its `k1 > k2` arm,
   which is not structural. Here `bad_fuel` takes a fuel bound and its `k1 > k2` arm is that
   call unfolded once (in `(b, a)` the root keys satisfy k2 < k1, so the call takes the `<` arm);
   every recursive call then shrinks size a + size b, and `bad` gives it size a + size b + 1.
   `bad_eq` below proves that `bad` satisfies Rust's defining equation literally (including
   `bad b a (negb s)`); since that recursion terminates, this pins `bad` to Rust's function. *)
From Coq Require Import Arith Bool Lia.
From RE.bst.gen Require Import Base.

Record Input := { t1 : Tree; t2 : Tree }.

Fixpoint tsize (t : Tree) : nat := match t with E => 0 | T l _ _ r => 1 + tsize l + tsize r end.

(* States: some key in t is >= k. *)
Fixpoint has_key_ge (t : Tree) (k : nat) : bool :=
  match t with E => false | T l k2 _ r => (k <=? k2) || has_key_ge l k || has_key_ge r k end.

(* States: some key in t is <= k. *)
Fixpoint has_key_le (t : Tree) (k : nat) : bool :=
  match t with E => false | T l k2 _ r => (k2 <=? k) || has_key_le l k || has_key_le r k end.

Fixpoint bad_fuel (n : nat) (a b : Tree) (swapped : bool) : bool :=
  match n with
  | O => false
  | S n =>
    match a, b with
    | E, _ => false
    | _, E => false
    | T l1 k1 v1 r1, T l2 k2 v2 r2 =>
        if k1 =? k2 then (swapped && negb (v1 =? v2)) || bad_fuel n l1 l2 swapped || bad_fuel n r1 r2 swapped
        else if k1 <? k2 then has_key_ge r1 k2 || has_key_le l2 k1 || bad_fuel n r1 l2 swapped
        else (* bad(b, a, !swapped), unfolded once *)
          has_key_ge r2 k1 || has_key_le l1 k2 || bad_fuel n r2 l1 (negb swapped)
    end
  end.

Definition bad (a b : Tree) (swapped : bool) : bool := bad_fuel (S (tsize a + tsize b)) a b swapped.

(* b(x): union(t1, t2) on the buggy code builds a non-BST or picks t2's value for a shared key. *)
Definition member (x : Input) : bool := bad x.(t1) x.(t2) false.

Lemma bad_fuel_enough n a b s : tsize a + tsize b < n -> bad_fuel n a b s = bad a b s.
Proof.
  unfold bad. revert n a b s.
  assert (H : forall n m a b s, tsize a + tsize b < n -> tsize a + tsize b < m ->
            bad_fuel n a b s = bad_fuel m a b s).
  { induction n as [|n IH]; intros m a b s Hn Hm; [lia|]. destruct m as [|m]; [lia|].
    destruct a as [|l1 k1 v1 r1]; destruct b as [|l2 k2 v2 r2]; simpl in *; auto.
    rewrite (IH m l1 l2), (IH m r1 r2), (IH m r1 l2), (IH m r2 l1) by lia. reflexivity. }
  intros. apply H; lia.
Qed.

Lemma bad_fuel_S n a b s :
  bad_fuel (S n) a b s =
  match a, b with
  | E, _ => false
  | _, E => false
  | T l1 k1 v1 r1, T l2 k2 v2 r2 =>
      if k1 =? k2 then (s && negb (v1 =? v2)) || bad_fuel n l1 l2 s || bad_fuel n r1 r2 s
      else if k1 <? k2 then has_key_ge r1 k2 || has_key_le l2 k1 || bad_fuel n r1 l2 s
      else has_key_ge r2 k1 || has_key_le l1 k2 || bad_fuel n r2 l1 (negb s)
  end.
Proof. reflexivity. Qed.

(* One step of bad on two nodes. *)
Lemma bad_node l1 k1 v1 r1 l2 k2 v2 r2 s :
  bad (T l1 k1 v1 r1) (T l2 k2 v2 r2) s =
  if k1 =? k2 then (s && negb (v1 =? v2)) || bad l1 l2 s || bad r1 r2 s
  else if k1 <? k2 then has_key_ge r1 k2 || has_key_le l2 k1 || bad r1 l2 s
  else has_key_ge r2 k1 || has_key_le l1 k2 || bad r2 l1 (negb s).
Proof. unfold bad at 1. rewrite bad_fuel_S. rewrite !bad_fuel_enough by (simpl; lia). reflexivity. Qed.

(* Rust's defining equation of `bad`, literally. *)
Lemma bad_eq a b s :
  bad a b s =
  match a, b with
  | E, _ => false
  | _, E => false
  | T l1 k1 v1 r1, T l2 k2 v2 r2 =>
      if k1 =? k2 then (s && negb (v1 =? v2)) || bad l1 l2 s || bad r1 r2 s
      else if k1 <? k2 then has_key_ge r1 k2 || has_key_le l2 k1 || bad r1 l2 s
      else bad b a (negb s)
  end.
Proof.
  destruct a as [|l1 k1 v1 r1]; destruct b as [|l2 k2 v2 r2]; try reflexivity.
  rewrite bad_node.
  destruct (Nat.eqb_spec k1 k2); [reflexivity|]. destruct (Nat.ltb_spec k1 k2); [reflexivity|].
  rewrite bad_node. destruct (Nat.eqb_spec k2 k1); [lia|]. destruct (Nat.ltb_spec k2 k1); [|lia].
  reflexivity.
Qed.
