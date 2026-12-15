# Check every solution under --allow-unsolved-metas

[Decision 0619](0619_rewriting_differential.md) refused the flag before
checking the source. In agda2hs v1.4, Haskell.Law.Num.Word sets the flag,
but none of its declarations needs an open goal. Remove the first line in
a separate copy of the pinned base library. Agda 2.8.0 checks the entire
Haskell.Law.Num import graph even with `--ignore-interfaces --double-check`,
`--no-libraries`, the base include and the library's erasure, projection
and warning flags. The earlier agx also checks Word without the pragma.

Use the existing option parsing, warning conformance and safe-mode checks.
Allow the checker to proceed with this flag outside safe mode. Unsolved
metavariables, interaction goals and blocked equations are hard failures
during elaboration, independent of the warning mask. This deliberately
keeps a stronger acceptance condition than Agda when work remains.
Never export a partial module to its importer.

The [metavariable tests](../../agda-oxide/semantics/elab/constraints/metas_test.ml)
cover an inferred argument, an unconstrained implicit, an underscore, a
question mark, a blocked lambda, an unfinished import and the conflict with
`--safe`. The unmodified pinned Word, Int and Num modules check with
64, 12 and 0 definitions respectively. Pin each count in the conformance
suite.
