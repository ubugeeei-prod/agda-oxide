# Constructor arguments during metavariable pruning

[Decision 2380](../../../decisions/2380_constructor_pruning.md) avoids a
readback that cannot affect pruning. In separate diagnostic builds on
Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f, the original exhausted
the budget reading the proposed solution at 107,276 metavariables. The
new evaluator reached 107,367 and was checking pending obligations at
exhaustion. Neither completed TensorProduct.

The [measurements](controls.tsv) use unchanged successful Cubical roots.
Build with the pinned OxCaml release profile on an Apple M5 Pro and run
`ag2o check --jobs 1 --include . --diagnostics compact FILE` from the
Cubical root under `/usr/bin/time -lp`. The 371b91197 sources (red20c)
and candidate (prune20c) gave equal output in ABBA order. Relative
changes of the two-run means were as follows.

| Root | Wall | User | Peak RSS | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| HITs.Torus.Base | +15.51% | −0.58% | +0.05% | +0.01% |
| Algebra.AbGroup.Base | −11.80% | −1.88% | −0.29% | −0.20% |

Wall times varied substantially on this busy shared host. These controls
do not demonstrate a general speedup.
