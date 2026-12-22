# Bound the remaining HoTT-Intro roots by the W-types chapter

## Result

`book/W-types.agda` is rejected, so the coverage does not change.
HoTT-Intro stays at **33 of 101** and the
[cumulative inventory](../2026_12_22_type_topology_grayson/README.md#pinned-inventory)
stays at 8,458 of 12,343.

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

A fresh export of `58adeebcba674ec5babf2d7790ad9b348f5c03a3` reproduced
[both errors](oracle.txt). Agda 2.8.0-3d04bac ran
`agda --no-default-libraries book/W-types.agda` with the project descriptor
and no prebuilt interfaces. It exited 42 after 149.11 s with peak RSS
of 1,954,054,144 bytes. The ag2o reference check at `4ca4d0fc0` gave
the same termination diagnostic as the earlier ag2o runs.

## Consequences for the remaining roots

`book.agda` imports `book.W-types` publicly and fails at the same position.
The other unchecked modules import `book` directly or through `extra`,
`algebra`, `type-theories`, `wild-algebra` or the index modules. Under the
pinned source and compiler, W-types and its 66 importers, 67 of the 68
unchecked modules, therefore cannot succeed. The [import paths](imports.tsv)
give one direct import and its line number for each dependent module.
Following the imports decreases the distance by one at every step.
These 67 paths alone limit the whole pinned inventory to at most
12,276 of 12,343 successes (99.46%). Other rejections can lower that bound.

The only independent unchecked root is
`univalent-combinatorics/OEIS-A000001.agda`, a 14,000-line module that
imports only `Agda.Primitive`. Its importer `univalent-combinatorics.agda`
is already blocked by `book`, so the highest possible count is 34 of 101.

A reference check of that root at `11336d6fc` was stopped after 19 minutes
without a result. Peak memory could not be observed in that session. The
earlier upstream Agda run in the local scratch area was terminated after 216
seconds at 3.2 GB without a verdict. Neither run counts as a pass or a
failure.

## Check without the library descriptor

On another clean export of the same pin, Agda 2.8.0 ran
`agda --no-libraries -i . book/W-types.agda` with no prebuilt interfaces.
This covers both explicit configurations in the
[coverage goal](../../../fixtures/README.md#coverage-goal) because the
manifest lists only the project root and no flags. The process exited
42 after 277.22 s with peak RSS of 1,940,471,808 bytes. It again reported
`TerminationIssue` at 541.1–546.76 and `UnequalTerms` at 554.36–40.

The full rate is **33/101 (32.67%)**. Removing W-types and exactly the
66 importers above gives **33/34 (97.06%)** provisionally. The remaining
file, OEIS-A000001, has no upstream verdict.
