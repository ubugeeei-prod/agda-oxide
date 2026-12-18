# Reindex refinements of enclosing variables in nested abstractions

A helper can match a witness that refines an enclosing variable to
`f n`. If its next rewrite moves `k` into the former position of `n`,
truncating the context leaves that refinement pointing at `f k`.
This rejected a valid use of a field and accepted an ill-typed one.

Move the enclosing values and their dependent types along the same
permutation as the pattern variables. Preserve the original declaration
telescope. Check partially refined records too, since their untouched
fields still need a bound receiver. Skip the type pass when no enclosing
value mentions a moved slot.

Agda 2.8.0 with `--double-check` accepts `use n val` and rejects
`use k val` in both examples. The previous release build had the
opposite verdicts. The corrected checker agrees on all four cases.
The focused suites passed. Mint Soundness Properties Substitutions
now reports an unsolved implicit at 241:57 instead of a mismatched
substitution at 265:117. That module remains excluded.

The control used 0.0175 seconds more user CPU on average, with lower
peak RSS and fewer instructions. The cost for large captured contexts
has not been measured separately.

See the [control measurements](../bench/history/2026_12_18_reindex_outer_refinements/README.md).
