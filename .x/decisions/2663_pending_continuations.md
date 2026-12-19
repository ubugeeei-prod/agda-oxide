# Keep a definition blocker in continuation matching

In Calf's merge sort totality proof, the second congruence step binds a
return to a continuation containing a recursive use of the proof being
checked. The right unit rule first compares two families. The untyped
comparison is inconclusive. Looking at the continuation then reveals
that its body is blocked on a definition still being checked.

Use the same waiting outcome as direct function pattern matching for
this definition blocker. The ordinary rule loop tries the remaining
rules, preserving an earlier blocker if present. If none applies, the
call can resume when the definition arrives. A successful continuation
comparison cannot establish the earlier equality. Leave an open
metavariable or a merely inconclusive continuation undecided.

Agda 2.8.0 accepts the lower priority result of the [mutual example](../../agda-oxide/semantics/elab/declarations/rewriting_reduction_test.ml)
and rejects the other result. The executable checks agree, including
the existing unchanged, irrelevant and Prop field cases. The
[Calf measurements](../bench/history/2026_12_19_calf_sequential/README.md)
exercise both the recursive proof and its importing examples.
How to decide repeated families by typed conversion remains open.
