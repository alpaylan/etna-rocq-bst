# Bug quantification proofs for this workload

This branch has native Rocq proofs, with no extraction, of the bug-quantification claims for the 8 mutants of this workload (`../Src`, at `57fde49c`). The same claims are proved in Lean over Aeneas-extracted Rust for the Rust version of the workload.

## Claims per mutant

`bst/<mutant>/Claims.v` proves these claims:

| claim | statement |
|---|---|
| bug soundness | valid ∧ b ⇒ ¬P on Sb |
| fix soundness | ¬b ⇒ Sb = Sf (or, for the three unions, the refined claim over the same α as the Lean proofs) |
| fix correctness | valid ∧ b ⇒ P on Sf |
| exact footprint | `footprint_sound` / `footprint_exact` (r ⇒ Sb = Sf, ¬r ⇒ Sb ≠ Sf) |

The predicate b (`bst/<mutant>/Pred.v`) is a faithful translation of the blind Rust predicate written for the same mutant. That predicate was written by a model that did not see the fix.

The mutants are `insert_1`, `insert_2`, `insert_3`, `delete_4`, `delete_5`, `union_6`, `union_7` and `union_8`.

## Trust

`bst/ASSUMPTIONS.txt` has the `Print Assumptions` output for all 75 main theorems:

- 45 are "Closed under the global context".
- The other 30, all for the union mutants, depend only on `Base.fuel : nat`. This is `Axiom fuel : nat` from the workload itself (`../Src/Impl.v:27`), the recursion bound of `union_`. Each of those theorems carries an explicit bound as a hypothesis (`size t1 < fuel` for union_6, `2·(size t1 + size t2) < fuel` for union_7/8), so it holds for every `fuel` meeting that bound. Every union theorem also has a version that takes the fuel as an explicit argument, and those are closed.

There is no `Admitted` and no `admit`.

## Layout

- `bst/gen/`: the workload's code with each mutant applied (`Sb_<mutant>.v`, `SpecSb_<mutant>.v`) and the correct code (`Sf.v`, `SpecSf.v`). These files are generated from `../Src/Impl.v` and `../Src/Spec.v` by `tools/gen.py`, which expects a clone of this repository under `~/.cache/ephyra-verus/repos/etna-rocq-bst`.
- `bst/BstLib.v`, `bst/BstSf.v`, `bst/BstUnion.v`: shared lemmas.
- `tools/`: the toolchain (`coqenv.sh`, `build.sh`, `build-quickchick.sh`, `crun.py`) and the assumption check (`assumptions.py`).

The build uses Coq 8.20 from nixpkgs, plus QuickChick built from alpaylan/QuickChick@`7f148351` and ExtLib.

To build, from `Proofs/`: `sh tools/coqenv.sh sh tools/build.sh`. That generates the `Makefile` from `_CoqProject` and runs `make`. (`tools/crun.py` wraps the build in a memory cap, but it relies on a helper that is not on this branch.)

## Status

All 8 mutants are done. The same proofs for the ETNA RBT and STLC Rocq workloads are in progress, and will go to those workloads' repositories.
