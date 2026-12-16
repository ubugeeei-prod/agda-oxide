# 2323. Compare literal arguments of retained calls as conversion does

[Decision 2275](2275_unique_retained_calls.md) equates two retained
calls of one definition when their arguments are the same.
`Unify_calls.same_arguments` compared literals with OCaml's structural
`=`, which identifies `0.0` and `-0.0`. Agda 2.8.0 compares float
literals with `doubleDenotEq`
([Literal.hs](../fixtures/git/agda/src/full/Agda/Syntax/Literal.hs)),
which separates the two zeros, as `Term.equal_literals` does. With
`F x = x ≡ x`, Ag2O accepted `refl : F 0.0 ≡ F -0.0`,
`refl : H (F 0.0) ≡ H (F -0.0)` and the same equation under a lambda,
with and without `--lossy-unification`. Agda rejects all of them.
`same_arguments` now uses `Term.equal_literals`.

The rest of that walk is conservative. It compares heads, metavariable
and blocker identities, spines, binders by identity and closures by
body and environment. A scan of other shapes that could equate calls
Agda distinguishes found no further case. Agda and Ag2O both rejected
calls of module copies applied to different parameters, a `where`
function reading a clause variable, a pattern lambda reading one and a
parameterised module function opened with different arguments.
The native cases are in
[unify_calls_test.ml](../../agda-oxide/semantics/core/unify/unify_calls_test.ml)
and
[pragmas_float_conversion_test.ml](../../agda-oxide/semantics/elab/declarations/pragmas_float_conversion_test.ml).
