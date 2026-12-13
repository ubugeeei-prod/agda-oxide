# 1197. Compare repeated variables after pattern refinement

Two occurrences of a pattern name can agree even if they do not point to
one rigid variable. Two equality proofs can force the same numeral, and
two inputs of a record with eta and no fields are definitionally equal.
[Agda's linearity check](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Rules/LHS.hs#L509-L540)
compares the types before comparing the terms and permits no new constraints.

Keep the existing shared-variable shortcut and the
[allocation contract](0195_clause_rename_prefixes.md) for the name scan.
On a disputed pair, return both list positions. Compare their slot types
and values in the refined context with read-only conversion. Allow the
existing singleton test only at a common type. Require distinct,
relevant, non-erased slots and reject unresolved metavariables in this
fallback. Resume at the next candidate so a third occurrence cannot
escape checking. This preserves shadowing, the original context slots
and all preceding index checks.

Agda 2.8.0 with `--safe --double-check` and the four Ag2O evaluators
check the reduction laws in `clauses.agda`. These laws specify source
behavior. Native tests exercise the scanner and failures. Both checkers
reject independent naturals, unequal refinements, a partially forced
triple, different singleton types, disabled eta, unresolved types,
reflexive elimination without K and a nondecreasing recursive call.

With the pinned sources unmodified, Ag2O now checks
`ScopedTuple.agda` (34 definitions, previously stopped at 50:15 on
`tt`) and `greatest-common-divisor-integers.lagda.md` (63 definitions,
previously stopped at 300:24 on `zero-ℤ`). The
[paired measurements](../bench/history/2026_12_14_repeated_pattern_variables/README.md)
cover the shared-variable case. Extending conversion to erased binders
would require separate evidence about relevance.
