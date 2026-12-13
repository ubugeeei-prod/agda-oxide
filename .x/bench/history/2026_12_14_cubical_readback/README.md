# Rebuilt lambdas during cubical readback

For [decision 1175](../../../decisions/1175_cubical_readback.md) compare
11c9afdb with the same sources plus the readback change on Apple Silicon
using the pinned OxCaml compiler. Start with the first 135 lines of
Cubical f92da774 `Cubical/Algebra/Group/GroupPath.agda` through
`InducedGroupEquivFromPres·`. Name the module `group_equiv` and set
`--safe --cubical --no-import-sorts -WnoUnsupportedIndexedMatch --guardedness --lossy-unification`.
Agda 2.8.0 checked this input with the library flags.

Run `/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --include ROOT group_equiv.agda`
in fresh processes. After one warmup per build,
[three alternating pairs](pairs.csv) gave identical stdout for all
109 definitions and no diagnostics. The changed build went first in
pairs one and three. Other jobs shared the machine.

| Median | Baseline | Changed | Reduction |
| --- | ---: | ---: | ---: |
| Wall seconds | 14.41 | 13.19 | 8.47% |
| User seconds | 13.95 | 12.33 | 11.61% |
| Peak RSS bytes | 1,712,193,536 | 1,400,602,624 | 18.20% |
| Instructions | 140,945,193,575 | 124,880,024,675 | 11.40% |

All 120 evaluator cases passed, including the allocation checks.
Agda 2.8.0 with `--double-check` and both builds in reference, native,
projection and cached modes agreed on three positive and three
negative controls. The controls transport the second component of a
dependent pair and compare binary trees of depth twelve with functions
at the leaves. They change the second component, swap a captured
variable and change its value. The tree with a repeated capture
reported a resource error under `--max-steps 500`.

The complete `GroupPath.agda` still exhausts the default step budget.
The prefix contributes no checked module to coverage.

| Build | SHA-256 |
| --- | --- |
| Baseline | `2798effe7ad264794b707ecf76ecf1c46c57964b3e4d0946c69f5ba9f6a8a511` |
| Changed | `58bff402b260bd37a48cdac5b9280865d86571e6537df04ba5852de1629b16a9` |
