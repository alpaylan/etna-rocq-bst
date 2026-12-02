(* Translation of etna-bst/insert_3/check/src/pred.rs (blind predicate; i32 -> nat). Literal. *)
From Coq Require Import Arith Bool.
From RE.bst.gen Require Import Base.

Record Input := { k : nat; v : nat; t : Tree }.

(* States: key k is stored in t (found by BST search) with a value different from v. *)
Fixpoint stored_with_other_value (k v : nat) (t : Tree) : bool :=
  match t with
  | E => false
  | T l k2 v2 r =>
      if k <? k2 then stored_with_other_value k v l
      else if k2 <? k then stored_with_other_value k v r
      else negb (v2 =? v)
  end.

Definition member (x : Input) : bool := stored_with_other_value x.(k) x.(v) x.(t).
