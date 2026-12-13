# Package coverage at 014ef8eb

The [pinned run](results.json) and the [upstream run](upstream/results.json)
used one development executable built at
`014ef8eb6f9f597c57df8c955e5b332dfe872df9` on Darwin arm64.
Both record SHA-256
`f079234371de68034d6a54b96e4cdea31952c754cf66a822bc77d9181a602179`.
Start one fresh process per root with its imports. Allow 30 seconds
and 65,536 bytes per stream. Other verification ran concurrently.

## Pinned packages

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 4 --output .tools/packages
```

| Package | Accepted | Change since 14b8bc83 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| [Standard library v2.4](standard_library.json) | 1,187 / 1,187 | [0](compare_standard_library.json) | 0 | 0 |
| [Cubical v0.9](cubical.json) | 171 / 1,091 | [0](compare_cubical.json) | 920 | 0 |
| [agda2hs v1.4](agda2hs.json) | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,461 [previous successes](../2026_12_13_package_coverage_14b8bc83/README.md)
passed, including three standard library roots with warnings.
In v0.9, 747 failures first reach the
[incorrect corner](../../../decisions/0705_square_endpoint_oracle.md)
and 173 encounter `--lossy-unification`. Keep both groups in the pinned total.

## Upstream Cubical

In a separate checkout change only the Cubical gitlink and manifest
entry to [f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f)
with release label `f92da774`. These two input changes account for
`working_tree: true`. Use the same manifest as the
[previous full run](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction).
Leave the upstream sources and library options unchanged.

```sh
./x corpus --fixture cubical --jobs 10 --output .tools/upstream
```

| Revision | Accepted | Rejected | Resource limit | Timeout |
| --- | ---: | ---: | ---: | ---: |
| 81e9a119 | 323 | 933 | 1 | 0 |
| [014ef8eb](upstream/cubical.json) | 373 | 347 | 527 | 10 |

The [comparison](upstream/compare_cubical.json) retains all 323
previous successes and adds 50. Another 526 former rejections ran
out of resources and ten timed out. The runner exited 1 for the 537
incomplete checks. There were no I/O, internal, output limit or
process failures. The accepted paths match the
[373 checked with Agda 2.8.0](../2026_12_13_reflected_set/README.md).

Subsequent changes added three [large descriptor users](../2026_12_13_large_descriptors/README.md),
two [with-clause users](../2026_12_13_path_with/README.md),
two [base modules](../2026_12_13_applied_fields/README.md) and
two [localization modules](../2026_12_13_localization/README.md).
The later batch contains all 373 paths plus these nine. It does not
remeasure the other 875 roots.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49047941653)
recorded 4,762 named cases and 138 modules with safe specifications.
The [instrumented run](coverage.json) covered 38,765 of 40,194 lines
and 19,964 of 22,045 branch outcomes across 114 implementations with
zero skipped points. Source acceptance and native coverage leave
implementation refinement open.

## Evaluator batches

At 91bc241d, repeat the [four-mode checks](../2026_12_13_package_coverage_14b8bc83/README.md#evaluator-batches)
on the pinned successes in report order with three workers.
All four modes reproduced both earlier stdout hashes exactly for
171 Cubical and 103 agda2hs modules. The dashboard at 5338e92e combined the
pinned package report with the [91bc241d CI verification](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49050711064)
of 4,771 named cases and 138 modules.
