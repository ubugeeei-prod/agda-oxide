# Class levels before instance search

Compare release builds at 118ee9afa (pt1) and with level inference
(pcl1), on Apple M5 Pro using the pinned OxCaml switch.

[Steps](scaling.tsv) are the smallest passing --max-steps values
found by binary search, in reference mode with the nested numeral
example from instances_test.ml. Each call adds one instance goal and
a constraint on its indexed operand. At 64 calls the new checker uses
6,269 steps versus 18,877. Agda 2.8.0 and all four evaluator modes
accept all five sizes and reject a final zero in place of true.

[Controls](controls.tsv) use /usr/bin/time -lp and
`ag2o check --jobs 1 --include . --diagnostics compact FILE` on
Cubical f92da774d, with the default per-module limit. All outputs
match. Compare arithmetic means of two runs per build in ABBA order.

| Module | Wall | User | Peak RSS | Instructions |
| --- | ---: | ---: | ---: | ---: |
| ZCohomology.Groups.Unit | -5.11% | -4.90% | -6.78% | -4.88% |
| ZCohomology.Properties | -4.70% | -4.79% | +3.16% | -5.07% |
| Algebra.Group.GroupPath | +0.30% | +0.15% | -0.69% | -0.45% |

Other builds and checks ran concurrently. GroupPath took slightly
longer, and Properties retained more peak memory. These are local
samples, not a comparison against upstream Agda.
