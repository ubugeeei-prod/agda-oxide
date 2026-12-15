# Package coverage at 32e84090

The [combined run](results.json) started a fresh development checker
for each root including its imports, on Darwin arm64 at
`32e8409060eb0b117ecab2affaf75e61d29015ce`. Each check had a 30-second timeout
and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since db30e29e | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,187 / 1,187 | [0](compare_standard_library.json) | 0 | 0 |
| Cubical v0.9 | 170 / 1,091 | [+2](compare_cubical.json) | 921 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,458 successes in the [previous run](../2026_12_13_package_coverage_db30e29e/README.md)
still pass. The combined total rose to 1,460. Three standard library
modules passed with warnings. All 1,187 standard library outcomes
matched db30e29e byte for byte. The four modes also agreed on the
103 agda2hs roots in a batch with the same include paths and three
workers (SHA-256 `ead71ad13abdac2967db8951ccf5756a0c70356d37cab9a2cd40b65e245a5cb0`).

## Evaluator batches

At the previous implementation `db30e29e`, all four modes checked
the standard library in two batches. Use the first 1,024 and last
163 paths in standard_library.json order with `--jobs 2`,
`--diagnostics compact` and the library src include path. Concatenate
the results per mode. Each path was reported in the input order.
All four stdout streams matched (SHA-256
`fa0c5a0b2074d30745f7076dd939740a55e10faa389f9e3cbabd2998a0505d61`),
as did the warnings (SHA-256
`5ecd02bb52d0017b7471027b0c97387f484ba70059d3b53500230f2cb1865113`).
This is separate from the current fresh-process run above.

## Cubical gains

[Projection inference](../../../decisions/1000_projected_arguments.md)
allows Categories.Instances.Discrete to check 20 definitions and
Modalities.Lex to check 59. The former restricts arguments to a
known record field. The latter recovers an eta pair under a blocked
projection. See the [paired controls](../2026_12_13_eta_pair_inference/README.md)
and [nested arrow checks](../2026_12_13_nested_arrow_levels/README.md).

For reference, native, cached and projection, run
`agx check --jobs 3 --include <cubical> --eval-mode <mode>` on the
170 accepted files in source path order. The output matched the input
list and was identical across all four modes (SHA-256
`653ef25c1f563f176800e47c6012e3db5cefc08a9a165b206508a534fb3546c0`).

Among the remaining 921 rejections, 747 first reach the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md)
and 173 encounter [lossy unification](../../../decisions/0619_rewriting_differential.md).
Only Foundations.HLevels.Extend (65:19) stops elsewhere.

See the [previous diagnostic run without the option](../2026_12_13_package_coverage_37d1d3c3/README.md#where-the-option-refusals-lead).
The pinned checks retain all source flags.

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
It also accepted one importer of all 170 successes in
[cubical.json](cubical.json). Follow the [Cubical importer procedure](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with module name Accepted91 (SHA-256
`742fae45b14fc3d92d7fcfff168d5df33c425aeaff5673fa336ae217f775c329`).

The [limitations of internal checks on dependencies](../2026_12_13_package_coverage_8dc89982/README.md#source-checks-against-agda-280)
remain. Source acceptance does not establish equivalence of elaborated terms.

## Focused mutation check

Run the [unification tests](../../../../agda-oxide/semantics/core/unify/unify_test.ml)
on the projection change and the [elaboration tests](../../../../agda-oxide/semantics/elab/driver/elab_test.ml)
on the nested arrow change. Both suites passed before mutation and
after restoration. Each change compiled and failed a test.

| Mutation | Result |
| --- | --- |
| Reverse the supplied fields | Reconstructed a wrapped pair incorrectly |
| Exclude blocked projections | Could not recover the original pair |
| Permit an irrelevant field | Incorrectly narrowed the argument |
| Ignore pending arrow binders | Rejected the nested transport law |
| Reject all nonempty joins | Rejected the nested transport law |

Agda 2.8.0 with double checking and all four agx modes accepted
five transport examples including nested arrows, mixed levels,
successors and a shifted join. They rejected all three variants
that dropped one of the necessary transports.

## Separate upstream Cubical checks

The [last full run at f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. Take the [347 roots checked at db30e29e](../2026_12_13_package_coverage_db30e29e/README.md#separate-upstream-cubical-checks)
and Modalities.Lex. Sort their upstream paths and run
`agx check --include <root> --jobs 3`. All 348 passed.
Agda also accepted an importer of those 348 modules in the same
order with module name Accepted91b (SHA-256
`e38f10e7b4f2abdcd655db4337cb7b6b316df9f73c907812965a4bae60013085`).

Adding Categories.Instances.Discrete exhausted the checking budget
in the batch and independently (exit 3). Agda accepted all 349 imports
in Accepted91 (SHA-256
`1326140a244c0099f5edd6ea6ac1433c910a65e21e9c3158ec07795ca876af8e`).
The Discrete root has identical source bytes on both revisions but
its imports differ. Count only the 348 shared successes.
This targeted run leaves the earlier full-run count unchanged.
The [Algebra.AbGroup.Base check](../2026_12_13_cubical_sharing/README.md)
remains outside this subset. See also the [separate samples of work to exhaustion](../../../decisions/0992_conversion_samples.md).

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49041839475)
ran 4,753 named cases. Agda double-checked all 138 safe specifications.
All four agx modes returned identical output for the same sources
(SHA-256 `7cb44be602f845664ef7c95ea99f15007ff5d86285672eda083696491d1b87d1`).
The [WrappedPair laws](../../../../agda-oxide/semantics/core/unify/unify.agda)
cover direct reconstruction and projection through a pending call.
Native refinement remains open.
The [instrumented run](coverage.json) covered 38,674 of 40,101 lines and 19,914 of 21,982 outcomes
across 114 implementations with no skipped points.
