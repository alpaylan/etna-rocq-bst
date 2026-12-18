(* Replays serialized test cases against a property: the `test` capability.

   Usage: Replay.native <inputs-file> <property>

   <inputs-file> holds one s-expression list of cases, `(c1 c2 ...)`. A case is
   the list of the property's arguments, e.g. `((T E 2 1 E) 0 2 0)` for
   InsertPost; a property with a single argument takes that argument as the
   case, e.g. `(T E 0 0 E)` for UnionUnionIdem. The empty tree is written
   `E`, and `(E)` (what the samplers print) is read as well.

   The reader is written in OCaml, inside the extracted driver, rather than in
   Gallina: it has to report malformed input and reject negative numbers, and
   the extracted code is the only place that has file access and exceptions.
   The properties it runs are the extracted ones from Spec.v. *)

From QuickChick Require Import QuickChick.

Set Warnings "-extraction-opaque-accessed,-extraction".

From BST Require Import Impl.
From BST Require Import Spec.

Axiom replay_main : unit -> unit.
Extract Constant replay_main => "
fun () ->
  let module S = struct
    type t = A of string | L of t list
    exception Bad of string

    let parse s =
      let n = String.length s in
      let pos = ref 0 in
      let is_space c = c = ' ' || c = '\n' || c = '\t' || c = '\r' in
      let skip () = while !pos < n && is_space s.[!pos] do incr pos done in
      let rec sexp () =
        skip ();
        if !pos >= n then raise (Bad ""unexpected end of input"")
        else match s.[!pos] with
          | '(' -> incr pos; L (items ())
          | ')' -> raise (Bad ""unexpected ')'"")
          | _ ->
            let start = !pos in
            while !pos < n && not (is_space s.[!pos]) && s.[!pos] <> '(' && s.[!pos] <> ')' do incr pos done;
            A (String.sub s start (!pos - start))
      and items () =
        skip ();
        if !pos >= n then raise (Bad ""missing ')'"")
        else if s.[!pos] = ')' then (incr pos; [])
        else let x = sexp () in x :: items ()
      in
      let x = sexp () in
      skip ();
      if !pos < n then raise (Bad ""trailing input after the list of cases"");
      x

    let rec to_string = function
      | A a -> a
      | L l -> ""("" ^ String.concat "" "" (List.map to_string l) ^ "")""
  end in
  let nat = function
    | S.A a when a <> """" && String.for_all (fun c -> c >= '0' && c <= '9') a ->
      (match int_of_string_opt a with
       | Some i -> i
       | None -> raise (S.Bad (""number too large: "" ^ a)))
    | x -> raise (S.Bad (""expected a natural number, got "" ^ S.to_string x))
  in
  let rec tree = function
    | S.A ""E"" | S.L [S.A ""E""] -> E
    | S.L [S.A ""T""; l; k; v; r] -> let l = tree l in let k = nat k in let v = nat v in let r = tree r in T (l, k, v, r)
    | x -> raise (S.Bad (""expected a tree, got "" ^ S.to_string x))
  in
  let props = [
    (""InsertValid"", 3, (function [t; k; v] -> prop_InsertValid (tree t) (nat k) (nat v) | _ -> assert false));
    (""DeleteValid"", 2, (function [t; k] -> prop_DeleteValid (tree t) (nat k) | _ -> assert false));
    (""UnionValid"", 2, (function [t1; t2] -> prop_UnionValid (tree t1) (tree t2) | _ -> assert false));
    (""InsertPost"", 4, (function [t; k; k'; v] -> prop_InsertPost (tree t) (nat k) (nat k') (nat v) | _ -> assert false));
    (""DeletePost"", 3, (function [t; k; k'] -> prop_DeletePost (tree t) (nat k) (nat k') | _ -> assert false));
    (""UnionPost"", 3, (function [t; t'; k] -> prop_UnionPost (tree t) (tree t') (nat k) | _ -> assert false));
    (""InsertModel"", 3, (function [t; k; v] -> prop_InsertModel (tree t) (nat k) (nat v) | _ -> assert false));
    (""DeleteModel"", 2, (function [t; k] -> prop_DeleteModel (tree t) (nat k) | _ -> assert false));
    (""UnionModel"", 2, (function [t; t'] -> prop_UnionModel (tree t) (tree t') | _ -> assert false));
    (""InsertInsert"", 5, (function [t; k; k'; v; v'] -> prop_InsertInsert (tree t) (nat k) (nat k') (nat v) (nat v') | _ -> assert false));
    (""InsertDelete"", 4, (function [t; k; k'; v] -> prop_InsertDelete (tree t) (nat k) (nat k') (nat v) | _ -> assert false));
    (""InsertUnion"", 4, (function [t; t'; k; v] -> prop_InsertUnion (tree t) (tree t') (nat k) (nat v) | _ -> assert false));
    (""DeleteInsert"", 4, (function [t; k; k'; v'] -> prop_DeleteInsert (tree t) (nat k) (nat k') (nat v') | _ -> assert false));
    (""DeleteDelete"", 3, (function [t; k; k'] -> prop_DeleteDelete (tree t) (nat k) (nat k') | _ -> assert false));
    (""DeleteUnion"", 3, (function [t; t'; k] -> prop_DeleteUnion (tree t) (tree t') (nat k) | _ -> assert false));
    (""UnionDeleteInsert"", 4, (function [t; t'; k; v] -> prop_UnionDeleteInsert (tree t) (tree t') (nat k) (nat v) | _ -> assert false));
    (""UnionUnionIdem"", 1, (function [t] -> prop_UnionUnionIdem (tree t) | _ -> assert false));
    (""UnionUnionAssoc"", 3, (function [t1; t2; t3] -> prop_UnionUnionAssoc (tree t1) (tree t2) (tree t3) | _ -> assert false))
  ] in
  let fail msg = prerr_endline (""Replay: "" ^ msg); exit 2 in
  if Array.length Sys.argv < 3 then fail ""usage: Replay.native <inputs-file> <property>"";
  let path = Sys.argv.(1) and property = Sys.argv.(2) in
  let (arity, run) =
    match List.find_opt (fun (name, _, _) -> name = property) props with
    | Some (_, arity, run) -> (arity, run)
    | None -> fail (""unknown property "" ^ property)
  in
  let text =
    try In_channel.with_open_bin path In_channel.input_all
    with Sys_error e -> fail e
  in
  let started = Unix.gettimeofday () in
  let tests = ref 0 and discarded = ref 0 in
  let report status extra =
    Printf.printf {|{""status"": ""%s"", ""tests"": %d, ""discarded"": %d, ""time"": ""%dns""%s}|}
      status !tests !discarded (int_of_float ((Unix.gettimeofday () -. started) *. 1e9)) extra;
    print_newline ()
  in
  try
    let cases = match S.parse text with
      | S.L cases -> cases
      | x -> raise (S.Bad ""expected a list of cases"")
    in
    let args_of case =
      if arity = 1 then [case]
      else match case with
        | S.L args when List.length args = arity -> args
        | _ -> raise (S.Bad (Printf.sprintf ""expected %d arguments for %s, got %s"" arity property (S.to_string case)))
    in
    let rec go = function
      | [] -> report ""passed"" """"
      | case :: rest ->
        incr tests;
        (match run (args_of case) with
         | None -> incr discarded; go rest
         | Some true -> go rest
         | Some false ->
           report ""found_bug"" (Printf.sprintf {|, ""counterexample"": ""%s""|} (S.to_string case)))
    in
    go cases
  with S.Bad msg -> fail msg

let () = replay_main ()
".

Extraction "Replay.ml" prop_InsertValid prop_DeleteValid prop_UnionValid prop_InsertPost prop_DeletePost prop_UnionPost prop_InsertModel prop_DeleteModel prop_UnionModel prop_InsertInsert prop_InsertDelete prop_InsertUnion prop_DeleteInsert prop_DeleteDelete prop_DeleteUnion prop_UnionDeleteInsert prop_UnionUnionIdem prop_UnionUnionAssoc replay_main.
