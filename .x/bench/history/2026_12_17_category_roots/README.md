# Rechecking the six remaining agda-categories roots

These [six imports](../2026_12_16_spans_properties/README.md#remaining-modules)
account for all 17 outstanding files. Each ran in a fresh process with a
release build of `1cc8ee042` on an Apple M2 Max with concurrent checks.
The cumulative count remains [485 of 502](../2026_12_16_spans_properties/categories.txt).
No interrupted check contributes to coverage.

| Path under Categories | Result | Wall seconds | Peak RSS bytes |
| --- | --- | ---: | ---: |
| Bicategory/Instance/EnrichedCats.agda | Step budget | 169.28 | 7083966464 |
| Category/Complete/Properties/SolutionSet.agda | Step budget | 73.79 | 13411336192 |
| Category/Monoidal/Construction/Kleisli/CounitalCopy.agda | External time limit | 602.78 | 10560946176 |
| Diagram/End/Parameterized.agda | Step budget | 135.77 | 8837349376 |
| Diagram/Limit/Ran.agda | Step budget | 63.39 | 1460224000 |
| Functor/Monoidal/PointwiseTensor.agda | External memory limit | 127.03 | 13008732160 |

The external guard sampled resident memory and elapsed time. It stopped
PointwiseTensor above 12 GiB and CounitalCopy after ten minutes. The
other four reported resource exhaustion themselves. The default checker
budget was unchanged. [Decision 2308](../../../decisions/2308_folded_readback_trial.md)
describes the known cost of unfolding and the regressions from eagerly
folding stored types.

```sh
ag2o check --jobs 1 --include .x/fixtures/git/agda_categories/src \
  --include .x/fixtures/git/standard_library/src --diagnostics compact \
  --eval-mode reference "$FILE"
```
