# Closing dependent transport lines

For [decision 1195](../../../decisions/1195_transport_readback.md),
compare 492f615b with the scoped evaluator change on Apple Silicon
using the pinned OxCaml compiler. Use the first 138 lines of Cubical
f92da774 `Cubical/Algebra/Group/GroupPath.agda`, ending with
`InducedGroupPathFromPres·`. Name the module `group_path` and set
`--safe --cubical --no-import-sorts -WnoUnsupportedIndexedMatch --guardedness --lossy-unification`.
Agda 2.8.0 accepted this input.

At the default 100 million steps the baseline exhausted the budget.
The changed build checked all 110 definitions. To compare equal output,
run both builds in fresh processes with
`/usr/bin/time -lp ag2o check --jobs 1 --max-steps 160000000 --diagnostics compact --include ROOT group_path.agda`.
The higher budget is solely for this comparison. All
[three alternating pairs](pairs.csv) produced byte-identical output
with no diagnostics. Other work shared the machine.

| Median | Baseline | Changed | Reduction |
| --- | ---: | ---: | ---: |
| Wall seconds | 17.81 | 16.75 | 5.95% |
| User seconds | 17.48 | 16.46 | 5.84% |
| Peak RSS bytes | 1,616,199,680 | 1,342,160,896 | 16.96% |
| Instructions | 178,514,914,529 | 169,435,805,839 | 5.09% |

Memory savings depend on the input. In a separate single-run diagnostic
the smaller `group_pres` input omits lines 57–101. Both builds checked
83 definitions, the baseline at 130 million steps and the changed build
at default. Peak RSS grew from 844,890,112 to 1,129,824,256 bytes.

The 121 evaluator and 217 unification cases passed. With lossy inference
enabled on all six [readback controls](../2026_12_14_cubical_readback/README.md),
reference, native, projection and cached evaluation agreed with Agda 2.8.0
`--double-check` on three acceptances and three unequal-term rejections.

The changed build at default also checked the
[149-line prefix](../2026_12_14_capture_eviction/README.md) through
`uaGroupId` with 113 definitions. Appending `uaCompGroupEquiv` through
line 158 still exhausted the budget, as did the complete file.
These probes do not contribute a module to upstream coverage.

| Build | SHA-256 |
| --- | --- |
| Baseline | `69ae979869366afb60e000eb712461b399a45b0a9333ecfd18704380cfad7fbc` |
| Changed | `8eccc0282401279067d7c53d8db437748852d3c95af068ff79d2b469e0611d57` |
