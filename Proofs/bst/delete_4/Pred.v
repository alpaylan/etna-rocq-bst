(* Translation of etna-bst/delete_4/check/src/pred.rs (blind predicate; i32 -> nat). Literal. *)
From Coq Require Import Arith Bool.
From RE.bst.gen Require Import Base.

Record Input := { k : nat; t : Tree }.

(* States: t is a node (non-empty) whose root key differs from k. *)
Definition root_key_differs (k : nat) (t : Tree) : bool :=
  match t with E => false | T _ k2 _ _ => negb (k2 =? k) end.

Definition member (x : Input) : bool := root_key_differs x.(k) x.(t).
