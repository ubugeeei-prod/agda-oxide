# Package coverage at 28c1a3f4

The [combined run](results.json) used the clean Darwin arm64 development
build at `28c1a3f44dc23c720bb94ea4bca156fb09a0c0d7`. Each check starts
a fresh process on a pinned source file and its imports with a 30-second
deadline and 65,536 bytes per stream. Other validation ran concurrently.
The [previous run](../2026_12_12_package_coverage_87aaf90e/README.md)
used nine workers. Use these runs to compare outcomes. The individual
decisions link paired measurements for performance comparisons.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 87aaf90e | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| [Standard library v2.4](compare_standard_library.json) | 1,113 / 1,187 | 0 | 74 | 0 |
| [Cubical v0.9](compare_cubical.json) | 128 / 1,091 | +2 | 963 | 0 |
| [agda2hs v1.4](compare_agda2hs.json) | 103 / 103 | 0 | 0 | 0 |

All 1,342 previous successes still pass, including three standard library
modules with warnings. The total is 1,344 of 2,381. Each comparison
matches individual source paths across both runs.

## Source checks against Agda 2.8.0

Use the [standard library importers](../2026_12_12_package_coverage_9cc34da5/upstream.md)
for the unchanged set of 1,187 files. Agda accepted them all. The
[agda2hs observations](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv)
cover the same 103 modules as this run. All passed with their package options.

In Cubical v0.9, [record patterns in syntax holes](../../../decisions/0858_notation_patterns.md)
let InductiveContainers check all 18 definitions. [Operator shadowing](../../../decisions/0859_syntax_shadowing.md)
allows a boundary variable to bind the name of a prefix part in
Cubes.Subtypes. Both changes have self-checked examples in
[notations.agda](../../../../agda-oxide/semantics/elab/notations/notations.agda).
Agda accepted [all 128 imports](cubical.json). Follow the
[importer instructions](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with these rows and module name Accepted32. The importer SHA-256 was
`5aa7e8e24f3283cc927ef065de59c6e489af089162fd43698289a1768595fbc5`.
Both new modules also passed with Agda's `--double-check` enabled
locally for each root. Agda accepted Cubes and Cubes.HLevels under
ordinary checking. Both still stop in agx at Cubes.HLevels:126.
These checks compare acceptance only. Equivalence of elaborated programs
remains open.

## Cubical after the upstream correction

Use the [separate checkout procedure](../2026_12_12_package_coverage_87aaf90e/README.md#cubical-after-the-upstream-correction)
for Cubical at `f92da774dd687f717fd0db4e095768e1b73c7a8f`. The source
checkout has 1,257 roots. This experiment intentionally changes the
manifest and gitlink in a separate worktree and uses the checker built
from clean main. The [report](upstream/results.json) therefore records
`working_tree: true`. The baseline uses seven workers and this run uses
three. Compare this checkout only against itself.

The checker accepted 126 of 1,257 modules, rejected 1,131 and left none
incomplete. The [comparison with dd2d1c5d](upstream/compare_before.json)
retains 111 successes and adds 15. The [comparison with 87aaf90e](upstream/compare_after.json)
retains 124 successes and adds the same two modules as v0.9.
Agda accepted all 126 imports with the procedure above on the corrected
checkout. The Accepted32 importer SHA-256 was
`8a9537f35aeb72381475e11efaf9f1a3c0e34557ccb68d78d3470c36f6bde4ed`.
In the [remaining rejections](upstream/cubical.json), 484 checks first
stop at Functions.Embedding:376 and 381 at Structures.Pointed:38.

## Verification

The [arm64 CI report](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48983674063)
counts 4,474 named tests and 138 modules with tests and safe specifications.
The [instrumented run](coverage.json) reached 36,292 of 37,622 lines and
18,394 of 20,209 branch outcomes across 114 implementations with no
skipped points.
