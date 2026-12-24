# Unfold member types that are expensive to name

[Decision 3857](../../../decisions/3857_costly_member_types.md) brings back
[`Adjoint/Monadic/Crude`](additions.txt). A fresh check of all 502
agda-categories modules accepts [**500**](categories.txt) (99.60%), and no module of
the [previous 499](../2026_12_24_whole_context_calls/README.md) is lost.
`Bicategory/Construction/Spans/Properties` (30:5) and `Diagram/End/Fubini` (100:16)
still run out of steps.

| Module | Before | After |
| --- | --- | --- |
| `Adjoint/Monadic/Crude` | out of steps after 141 s | passes in 98 s |
| The seven modules of [decision 2963](../2026_12_21_applied_members/README.md) | pass | pass in 3 to 4 s |

## TypeTopology

The same build accepts [1,001](type_topology.txt) of the 1,014 recorded TypeTopology
modules. The [13 failures](failures.txt) stop at two places, and the code without
this change stops at the same places.

| Module | Position | Recorded modules that stop there | Known history |
| --- | --- | ---: | --- |
| `Iterative/Ordinals` | 1139:21 | 4 | Already failed at `0a0e6825c` |
| `SyntheticHomotopyTheory/Circle/Induction` | 320:26 | 9 | Passes at `d067b9588`, fails from `17cefacfb` |

The 21 TypeTopology modules that were never recorded were not run.

## Method

Each module ran in its own process on a 32-vCPU testbox, 26 at a time, on
`38bd58aa3` with this change, in the default evaluation mode with a limit of 1,500 s:

```sh
OCAMLRUNPARAM=b,o=25 ag2o check --jobs 1 --diagnostics compact \
  --include .x/fixtures/git/agda_categories/src \
  --include .x/fixtures/git/standard_library/src "$FILE"
```

TypeTopology used `--include .x/fixtures/git/type_topology/source` instead.
