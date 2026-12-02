(* Translation of etna-bst/union_8/check/src/pred.rs (blind predicate; i32 -> nat).
   NON-LITERAL (termination): Rust's `wrong_value` recurses on `below_k(ka, b)` /
   `above_k(ka, b)` (not subterms) and calls `wrong_value(b, a, !flip)` in its `ka > kb` arm.
   Here `wv_fuel` takes a fuel bound and its `ka > kb` arm is that call unfolded once (in
   `(b, a)` the root keys satisfy kb < ka, so the call takes the `<` arm); every recursive
   call then shrinks size a + size b, and `wrong_value` gives it size a + size b + 1.
   `wrong_value_eq` proves Rust's defining equation literally. *)
From Coq Require Import Arith Bool Lia.
From RE.bst.gen Require Import Base.

Record Input := { t1 : Tree; t2 : Tree }.

Fixpoint tsize (t : Tree) : nat := match t with E => 0 | T l _ _ r => 1 + tsize l + tsize r end.

(* The subtree of t with keys < k, built as the buggy union's `below` builds it. *)
Fixpoint below_k (k : nat) (t : Tree) : Tree :=
  match t with
  | E => E
  | T l k2 v2 r => if k <=? k2 then below_k k l else T l k2 v2 (below_k k r)
  end.

(* The subtree of t with keys > k, built as the buggy union's `above` builds it. *)
Fixpoint above_k (k : nat) (t : Tree) : Tree :=
  match t with
  | E => E
  | T l k2 v2 r => if k2 <=? k then above_k k r else T (above_k k l) k2 v2 r
  end.

(* t binds key k to a value different from v. *)
Fixpoint binds_other (k v : nat) (t : Tree) : bool :=
  match t with
  | E => false
  | T l k2 v2 r => if k =? k2 then negb (v2 =? v) else if k <? k2 then binds_other k v l else binds_other k v r
  end.

Fixpoint wv_fuel (n : nat) (a b : Tree) (flip : bool) : bool :=
  match n with
  | O => false
  | S n =>
    match a, b with
    | E, _ => false
    | _, E => false
    | T la ka va ra, T lb kb vb rb =>
        if ka =? kb then (flip && negb (va =? vb)) || wv_fuel n la lb flip || wv_fuel n ra rb flip
        else if ka <? kb then
          (flip && binds_other ka va b) || wv_fuel n la (below_k ka b) flip || wv_fuel n ra (above_k ka b) flip
        else (* wrong_value(b, a, !flip), unfolded once *)
          (negb flip && binds_other kb vb a) || wv_fuel n lb (below_k kb a) (negb flip)
            || wv_fuel n rb (above_k kb a) (negb flip)
    end
  end.

Definition wrong_value (a b : Tree) (flip : bool) : bool := wv_fuel (S (tsize a + tsize b)) a b flip.

(* b(x): the buggy union gives some key shared by t1 and t2 (with different values) t2's value. *)
Definition member (x : Input) : bool := wrong_value x.(t1) x.(t2) false.

Lemma below_k_size k t : tsize (below_k k t) <= tsize t.
Proof. induction t; simpl; [lia|]. destruct (k <=? n); simpl; lia. Qed.

Lemma above_k_size k t : tsize (above_k k t) <= tsize t.
Proof. induction t; simpl; [lia|]. destruct (n <=? k); simpl; lia. Qed.

Lemma wv_fuel_S n a b flip :
  wv_fuel (S n) a b flip =
  match a, b with
  | E, _ => false
  | _, E => false
  | T la ka va ra, T lb kb vb rb =>
      if ka =? kb then (flip && negb (va =? vb)) || wv_fuel n la lb flip || wv_fuel n ra rb flip
      else if ka <? kb then
        (flip && binds_other ka va b) || wv_fuel n la (below_k ka b) flip || wv_fuel n ra (above_k ka b) flip
      else
        (negb flip && binds_other kb vb a) || wv_fuel n lb (below_k kb a) (negb flip)
          || wv_fuel n rb (above_k kb a) (negb flip)
  end.
Proof. reflexivity. Qed.

Lemma wv_fuel_enough n a b s : tsize a + tsize b < n -> wv_fuel n a b s = wrong_value a b s.
Proof.
  unfold wrong_value. revert n a b s.
  assert (H : forall n m a b s, tsize a + tsize b < n -> tsize a + tsize b < m ->
            wv_fuel n a b s = wv_fuel m a b s).
  { induction n as [|n IH]; intros m a b s Hn Hm; [lia|]. destruct m as [|m]; [lia|].
    rewrite !wv_fuel_S.
    destruct a as [|la ka va ra]; destruct b as [|lb kb vb rb]; auto.
    pose proof (below_k_size ka (T lb kb vb rb)). pose proof (above_k_size ka (T lb kb vb rb)).
    pose proof (below_k_size kb (T la ka va ra)). pose proof (above_k_size kb (T la ka va ra)).
    set (A := T la ka va ra) in *. set (Bt := T lb kb vb rb) in *.
    assert (tsize A = S (tsize la + tsize ra)) by reflexivity.
    assert (tsize Bt = S (tsize lb + tsize rb)) by reflexivity.
    rewrite (IH m la lb), (IH m ra rb), (IH m la (below_k _ _)), (IH m ra (above_k _ _)),
      (IH m lb (below_k _ _)), (IH m rb (above_k _ _)) by lia. reflexivity. }
  intros. apply H; lia.
Qed.

Lemma wv_node la ka va ra lb kb vb rb flip :
  wrong_value (T la ka va ra) (T lb kb vb rb) flip =
  if ka =? kb then (flip && negb (va =? vb)) || wrong_value la lb flip || wrong_value ra rb flip
  else if ka <? kb then
    (flip && binds_other ka va (T lb kb vb rb)) || wrong_value la (below_k ka (T lb kb vb rb)) flip
      || wrong_value ra (above_k ka (T lb kb vb rb)) flip
  else
    (negb flip && binds_other kb vb (T la ka va ra)) || wrong_value lb (below_k kb (T la ka va ra)) (negb flip)
      || wrong_value rb (above_k kb (T la ka va ra)) (negb flip).
Proof.
  pose proof (below_k_size ka (T lb kb vb rb)). pose proof (above_k_size ka (T lb kb vb rb)).
  pose proof (below_k_size kb (T la ka va ra)). pose proof (above_k_size kb (T la ka va ra)).
  unfold wrong_value at 1. rewrite wv_fuel_S.
  set (A := T la ka va ra) in *. set (Bt := T lb kb vb rb) in *.
  assert (tsize A = S (tsize la + tsize ra)) by reflexivity.
  assert (tsize Bt = S (tsize lb + tsize rb)) by reflexivity.
  rewrite !wv_fuel_enough by lia. reflexivity.
Qed.

(* Rust's defining equation of `wrong_value`, literally. *)
Lemma wrong_value_eq a b flip :
  wrong_value a b flip =
  match a, b with
  | E, _ => false
  | _, E => false
  | T la ka va ra, T lb kb vb rb =>
      if ka =? kb then (flip && negb (va =? vb)) || wrong_value la lb flip || wrong_value ra rb flip
      else if ka <? kb then
        (flip && binds_other ka va b) || wrong_value la (below_k ka b) flip || wrong_value ra (above_k ka b) flip
      else wrong_value b a (negb flip)
  end.
Proof.
  destruct a as [|la ka va ra]; destruct b as [|lb kb vb rb]; try reflexivity.
  rewrite wv_node.
  destruct (Nat.eqb_spec ka kb); [reflexivity|]. destruct (Nat.ltb_spec ka kb); [reflexivity|].
  rewrite wv_node. destruct (Nat.eqb_spec kb ka); [lia|]. destruct (Nat.ltb_spec kb ka); [|lia].
  reflexivity.
Qed.
