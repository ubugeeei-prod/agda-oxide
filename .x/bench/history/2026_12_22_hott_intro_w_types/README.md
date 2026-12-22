# Bound the remaining HoTT-Intro roots by the W-types chapter

## Result

`book/W-types.agda` is rejected, so the coverage does not change.
HoTT-Intro stays at **33 of 101** and the
[cumulative inventory](../2026_12_22_hott_intro_sequences/README.md#pinned-inventory)
stays at 8,457 of 12,343.

The releases at `11336d6fc` and `9db2df6b3` checked the
[pinned source](sources.sha256) at revision `58adeebc`. Both stopped at the
same declaration. The [diagnostics](checks.txt) are identical for the
reference, cached, native and projection evaluators at `11336d6fc`, and for
the reference evaluator at `9db2df6b3`. Each run used one job, compact
diagnostics and default limits.

```text
book/W-types.agda:545:1: typing: termination checking failed for
map-hom-𝕎-Alg: a recursive call does not decrease any argument
```

The rejected clause passes the recursive function, partially applied,
to an ordinary composition:

```agda
map-hom-𝕎-Alg X (tree-𝕎 x α) =
  structure-algebra-polynomial-endofunctor X (pair x (map-hom-𝕎-Alg X ∘ α))
```

Pinned Agda 2.8.0 does not auto-inline definitions by default. The project
descriptor sets no flags and `_∘_` in `book/02-pi.agda` has no `INLINE`
pragma. As a result, the call `map-hom-𝕎-Alg X` lacks its tree argument and
no argument decreases. The existing `--no-auto-inline` composition case in
[`termination_inline_test.ml`](../../../../agda-oxide/semantics/elab/datatypes/termination_inline_test.ml)
covers the same rule. Upstream Agda 2.8.0 was
[recorded](../2026_12_14_forced_heads/README.md) failing in this file at the
recursive map and at the equation on line 554, which needs that map to
reduce. The pinned agda-unimath `trees/w-types.lagda.md` writes the same
call as `λ y → map-hom-𝕎-Alg X (α y)`.

Upstream Agda was not rerun in this session. The rejection is agreement with
the earlier upstream record, not a new upstream run.

## Consequences for the remaining roots

`book.agda` imports `book.W-types` publicly and fails at the same position.
The other unchecked modules import `book` directly or through `extra`,
`algebra`, `type-theories`, `wild-algebra` or the index modules. Under the
pinned source and compiler, W-types and its 66 importers, 67 of the 68
unchecked modules, therefore cannot succeed. They are not candidates for semantic work.

The only independent unchecked root is
`univalent-combinatorics/OEIS-A000001.agda`, a 14,000-line module that
imports only `Agda.Primitive`. Its importer `univalent-combinatorics.agda`
is already blocked by `book`, so the highest possible count is 34 of 101.

A reference check of that root at `11336d6fc` was stopped after 19 minutes
without a result. Peak memory could not be observed in that session. The
earlier upstream Agda run in the local scratch area was terminated after 216
seconds at 3.2 GB without a verdict. Neither run counts as a pass or a
failure.
