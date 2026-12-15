# 1555. Retry constructor readings in clause arguments

PS-Lenses writes `[ y<x , H ]` as a constructor pattern. The
ordinary operator grammar parses it as the in-scope function
`[_,_]`. Agda's pattern grammar instead parses it as constructor
`[_]` around the pair constructor.

When a named clause's operator reading places a non-constructor
operator in an argument, try the existing constructor grammar.
Require that the new reading keep the same pending defining head.
The resulting pattern still has to pass type checking, constructor
resolution, irrelevance checks, and coverage.

Pinned Agda 2.8.0 accepts the reduced pair pattern and computes the
ordinary bracket expression through the function `[_,_]`. Ag2O
matches both behaviors. The [pattern tests](../../agda-oxide/semantics/elab/clauses/patterns_test.ml)
also require rejection when the constructor's type is unknown or
when a fallback clause follows a pattern for the wrong datatype.

`Domain/QList.agda` now parses the intended constructor and reaches
a separate match on erased evidence at 215:54. The PS-Lenses total
stays at 20 of 23. The
[replay and measurements](../bench/history/2026_12_15_constructor_clause_readings/README.md)
record the exact diagnostic and equivalent workloads.
