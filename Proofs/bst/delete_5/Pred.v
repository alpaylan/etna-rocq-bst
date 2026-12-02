(* Translation of etna-bst/delete_5/check/src/pred.rs (blind predicate; i32 -> nat). Literal. *)
From Coq Require Import Arith Bool.
From RE.bst.gen Require Import Base.

Record Input := { k : nat; t : Tree }.

(* States: some node of t has key k (full traversal, no BST assumption). *)
Fixpoint contains (t : Tree) (k : nat) : bool :=
  match t with E => false | T l k2 _ r => (k2 =? k) || contains l k || contains r k end.

(* States: t is non-empty and its root key is k. *)
Definition root_is (t : Tree) (k : nat) : bool :=
  match t with E => false | T _ k2 _ _ => k2 =? k end.

Definition member (x : Input) : bool := contains x.(t) x.(k) && negb (root_is x.(t) x.(k)).
