(* Translation of etna-bst/insert_2/check/src/pred.rs (blind predicate; i32 -> nat).
   Literal: `k > k2` is written `k2 <? k`. *)
From Coq Require Import Arith Bool.
From RE.bst.gen Require Import Base.

Record Input := { k : nat; v : nat; t : Tree }.

(* States: looking up k in the BST t finds it with value v. *)
Fixpoint finds_with (k v : nat) (t : Tree) : bool :=
  match t with
  | E => false
  | T l k2 v2 r => if k <? k2 then finds_with k v l else if k2 <? k then finds_with k v r else v2 =? v
  end.

(* States: descending left while k is smaller, we stop at a node (k2, v2, r) with k2 < k, and
   inserting there makes a visible change: v2 != v, or k is not already in r with value v. *)
Fixpoint hits (k v : nat) (t : Tree) : bool :=
  match t with
  | E => false
  | T l k2 v2 r =>
      if k <? k2 then hits k v l
      else if k2 <? k then negb (v2 =? v) || negb (finds_with k v r)
      else false
  end.

Definition member (x : Input) : bool := hits x.(k) x.(v) x.(t).
