# Installed Ag2O replay

Install the native package at 0ae821e1 into an empty prefix with
`dune install --prefix "$prefix" agx`. The two installed commands
`ag2o` and `agx` were byte-identical and both checked identity.agda.
These runs used the installed executable on Apple Silicon.

## Categories

The [cumulative list](categories.txt) contains 457 distinct files of
502. Combine the [previous 453](../2026_12_13_category_indices/README.md#deadline-retries)
with the four successful files below. The 30-second sweep remains
separate. These retries ran without a deadline at the default checker
limits. For each file use a fresh process and include both source roots.

```sh
ag2o check --diagnostics compact --include .x/fixtures/git/agda_categories/src \
  --include .x/fixtures/git/standard_library/src "$file"
```

| Path under Categories | Previous outcome | Definitions |
| --- | --- | ---: |
| Category/Instance/Properties/Setoids.agda | timeout | 0 |
| Diagram/End/Limit.agda | unsupported option | 388 |
| Diagram/End/Properties.agda | unsupported option | 1,169 |
| Enriched/NaturalTransformation/NaturalIsomorphism.agda | timeout | 409 |

Retry the eight rejections in the previous sweep with two processes.
Four still failed type checking. Fubini and Parameterized reached
resource limits. For timeouts remove the 11 earlier retries and take
Bicategory.agda and the eight files outside Bicategory, using three
processes. Bicategory, Lan and Ran exhausted the work budget. Stop
SymmetricMonoidalFunctors, Kleisli, CounitalCopy and PointwiseTensor
for high memory use. The four stopped runs contribute no successes.

## Regression checks

- Replayed the [694 Cubical paths](../2026_12_13_lattices/README.md)
  in their recorded groups. All 31 invocations finished successfully,
  including the 16 individual Codata files.
- The reference evaluator checked all 1,187 standard library files with
  output and diagnostics byte-identical to the previous replay.
- All 171 previously accepted Cubical v0.9 files and 103 agda2hs files
  retained their checked output in all four evaluation modes.
