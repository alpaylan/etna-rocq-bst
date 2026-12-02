(* Translation of etna-bst/insert_1/check/src/pred.rs (blind predicate; i32 keys/values become
   nat, as in the Rocq workload). Literal: same functions, same case split. *)
From Coq Require Import Arith Bool.
From RE.bst.gen Require Import Base.

Record Input := { k : nat; v : nat; t : Tree }.

(* States: t is the empty tree. *)
Definition is_empty (t : Tree) : bool := match t with E => true | T _ _ _ _ => false end.

(* States: t is a single node (both children empty) whose key is k. *)
Definition is_leaf_with_key (t : Tree) (k : nat) : bool :=
  match t with
  | T l k2 _ r => (k2 =? k) && is_empty l && is_empty r
  | E => false
  end.

(* b(x): t is non-empty and is not just the single node for key k. *)
Definition member (x : Input) : bool := negb (is_empty x.(t)) && negb (is_leaf_with_key x.(t) x.(k)).
