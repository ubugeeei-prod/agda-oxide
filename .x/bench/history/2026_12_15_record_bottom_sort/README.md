# Open record field sorts in Algebraic Graphs

The [previous 3,378](../2026_12_15_parameter_domains/current.txt) plus
[six additions](additions.txt) give [3,384 of 9,424](current.txt) checked
modules across 47 additional projects. The additions are independent of
Cubical. The single-version totals are 3,331 for v0.9, 3,334 for
2d159b4d and 3,382 for f92da774.

[Algebraic Graphs](https://github.com/algebraic-graphs/agda/tree/0fdb96c0233d9be83eba637f0434d0fd22aefb1d)
now passes **12 of 12** modules. With `2d1cae535`, each of the six new
files stops at the same field universe error in `Algebra/Dioid.agda`.
[Decision 1468](../../../decisions/1468_record_bottom_sort.md) describes
the rule that settles the open sort of its carrier.

All twelve unchanged files passed in separate Ag2O invocations with
the same results in reference, cached, native and projection modes.
Agda 2.8.0 also accepted the original twelve files with `--double-check`.
Use a clean export of the pinned sources as `a`. For each tracked `.agda`
file under `a/src`, use the default work limits.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include a/src "$FILE"
agda --no-libraries --double-check -i a/src "$FILE"
```

| Addition under `Algebra/` | Checked definitions |
| --- | ---: |
| `Dioid.agda` | 28 |
| `Dioid/Bool.agda` | 9 |
| `Dioid/Bool/Theorems.agda` | 16 |
| `LabelledGraph.agda` | 20 |
| `LabelledGraph/Reasoning.agda` | 8 |
| `LabelledGraph/Theorems.agda` | 22 |

## Shared workload

Under the [same package check procedure](../2026_12_15_projection_captures/README.md),
run `Categories/Category/Construction/Grothendieck.agda` in reference mode
with `/usr/bin/time -lp`. With agda-categories `02be9337` and standard
library `2a5a0dec`, all four runs returned the same 1,128 definitions.
The sequential samples on Apple silicon used pinned OxCaml and default work
limits. They compare `2d1cae535` with the record change on the same base.

| Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 4.78 | 4.56 | 852525056 | 61824014725 |
| Record change | 4.78 | 4.63 | 854917120 | 61834330112 |
| Record change | 4.63 | 4.49 | 852492288 | 61787302561 |
| Baseline | 5.19 | 4.95 | 852459520 | 61846869355 |

The elapsed times overlap. The largest peak RSS increased by 0.28% and
mean retired instructions changed by less than 0.1%.
