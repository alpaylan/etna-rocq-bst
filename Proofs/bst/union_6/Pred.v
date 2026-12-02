(* Translation of etna-bst/union_6/check/src/pred.rs (blind predicate; i32 -> nat). Literal. *)
From Coq Require Import Arith Bool.
From RE.bst.gen Require Import Base.

Record Input := { t1 : Tree; t2 : Tree }.

(* All keys of t are strictly greater than k. *)
Fixpoint all_gt (t : Tree) (k : nat) : bool :=
  match t with E => true | T l k2 _ r => (k <? k2) && all_gt l k && all_gt r k end.

(* All keys of t are strictly less than k. *)
Fixpoint all_lt (t : Tree) (k : nat) : bool :=
  match t with E => true | T l k2 _ r => (k2 <? k) && all_lt l k && all_lt r k end.

(* The buggy union of t1 and t2 is a BST. *)
Fixpoint buggy_union_ok (t1 t2 : Tree) : bool :=
  match t1, t2 with
  | E, _ => true
  | _, E => true
  | T _ k1 _ r1, T l2 k2 _ _ => all_gt t2 k1 && all_lt r1 k2 && buggy_union_ok r1 l2
  end.

(* b(x): the buggy union's result is not a BST. *)
Definition member (x : Input) : bool := negb (buggy_union_ok x.(t1) x.(t2)).
