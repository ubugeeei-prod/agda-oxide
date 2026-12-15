# Package coverage at b15d08d6

The [combined run](results.json) started a fresh development checker
for each root including its imports, on Darwin arm64 at
`b15d08d6fcf799925254c9701f8ec251e6ec3ec1`. Each check had a 30-second timeout
and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 32e84090 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,187 / 1,187 | [0](compare_standard_library.json) | 0 | 0 |
| Cubical v0.9 | 171 / 1,091 | [+1](compare_cubical.json) | 920 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,460 successes in the [previous run](../2026_12_13_package_coverage_32e84090/README.md)
still pass. The combined total rose to 1,461. Three standard library
modules passed with warnings. All 1,187 standard library outcomes
matched 32e84090 byte for byte. The four modes also agreed on the
103 agda2hs roots in a batch with the same include paths and three
workers (SHA-256 `ead71ad13abdac2967db8951ccf5756a0c70356d37cab9a2cd40b65e245a5cb0`).

## Evaluator batches

At `db30e29e`, all four modes checked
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

[Checking the faces of a local system](../../../decisions/1003_late_face_checks.md)
allows Foundations.HLevels.Extend to check all 13 definitions.
Save an equation only after applying its face assignment and proof.
If the local definition is pending, the retry checks the equation
after its clauses are installed. See the [control runs](../2026_12_13_late_face_checks/README.md).

For reference, native, cached and projection, run
`agx check --jobs 3 --include <cubical> --eval-mode <mode>` on the
171 accepted files in source path order. The output matched the input
list and was identical across all four modes (SHA-256
`8cd617ab8c1aa0fe34b1300e7694a3d5af454657218114ed2122f2322f30a1a4`).

Among the remaining 920 rejections, 747 first reach the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md)
and 173 encounter [lossy unification](../../../decisions/0619_rewriting_differential.md).
These two diagnostics account for every remaining rejection.

See the [previous diagnostic run without the option](../2026_12_13_package_coverage_37d1d3c3/README.md#where-the-option-refusals-lead).
The pinned checks retain all source flags.

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
It also accepted one importer of all 171 successes in
[cubical.json](cubical.json). Follow the [Cubical importer procedure](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with module name Accepted93 (SHA-256
`86f36c87f49b359c0ba5943a4661bb6ca17f70fbae9b55ba68559e28201e5fa7`).

The [limitations of internal checks on dependencies](../2026_12_13_package_coverage_8dc89982/README.md#source-checks-against-agda-280)
remain. Source acceptance does not establish equivalence of elaborated terms.

## Focused mutation check

All 65 [elaboration tests](../../../../agda-oxide/semantics/elab/driver/elab_test.ml)
passed before and after mutation. Each of the following changes to
unification compiled and failed the new local system test.

| Mutation | Result |
| --- | --- |
| Require both sides to await definitions | Rejected a valid two-face system |
| Drop the specialized equation | Left the inferred endpoint unsolved |
| Disable waiting in the postulate telescope | Rejected a valid two-face system |

Agda 2.8.0 with double checking and all four agx modes accepted a
single face, a two-face system and a system with an inferred endpoint.
They rejected the wrong single face and both ways to change just one
endpoint of the two-face system.

## Separate upstream Cubical checks

The [last full run at f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. Take the [348 roots checked at 32e84090](../2026_12_13_package_coverage_32e84090/README.md#separate-upstream-cubical-checks)
and Foundations.HLevels.Extend. Sort their upstream paths and run
`agx check --include <root> --jobs 3`. All 349 passed.
Agda also accepted an importer of those 349 modules in the same
order with module name Accepted93 (SHA-256
`5afdcd0775be8d6599afb3adc4a11ff1e69a297ae1ba335671a3301a5ea6bbfe`).
Unlike the previous 349-module attempt, this set excludes
Categories.Instances.Discrete, which exhausted the budget there.
This targeted run leaves the earlier full-run count unchanged.
The [Algebra.AbGroup.Base check](../2026_12_13_cubical_sharing/README.md)
remains outside this subset. See also the [separate samples of work to exhaustion](../../../decisions/0992_conversion_samples.md).

## Isolated corner correction

In a private copy of v0.9 (`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`),
change only `a₀₀ = f x` to `a₀₀ = f (s .fst (f x))` at
`Cubical/Foundations/Equiv/Properties.agda:195`. The resulting file
has SHA-256 `d16db6610fd1c2dca3b3d0d85cbe3291217e6ddd992fa010bf54d5dc745c7b39`.
Keep all flags. Select this module and its direct importers whose
paths also occur in the 349 upstream successes above. All nine
originals first failed at the same corner.

Agda accepted an importer of all nine modules in the copy (Sample93,
SHA-256 `de0f2e0d3df267c3fcf8bce5e0a2fe04a2ec7657753c0dc6451397032ac5fa38`).
Run `agx check --diagnostics compact --include <copy> <file>` separately
for each file. Eight passed.

| Cubical module | Result after correction |
| --- | --- |
| Foundations.Equiv.Fiberwise | Passed |
| Foundations.Equiv.PathSplit | Passed |
| Foundations.Equiv.Properties | Passed |
| Foundations.Pointed.Homotopy | Passed |
| Functions.Embedding | Type mismatch at 367:38 in `unquoteDecl boringSwap` |
| Functions.Fibration | Passed |
| Homotopy.Base | Passed |
| Modalities.Modality | Passed |
| Structures.Pointed | Passed |

Selection favors upstream successes. This sample cannot predict the
outcome for all 747 roots. It contributes nothing to the pinned totals.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49042610217)
ran 4,755 named cases. Agda double-checked all 138 safe specifications.
All four agx modes returned identical output for the same sources
(SHA-256 `ff8a102aaf569f538d9e9c940d236a23cfd5db9afef7909f3a9cab49909ac56d`).
The [ProjectedHole check](../../../../agda-oxide/semantics/core/unify/unify.agda)
covers inference and computation for the [projected pruning change](../../../decisions/1002_projected_pruning.md).
Native refinement remains open.
The [instrumented run](coverage.json) covered 38,688 of 40,115 lines and 19,926 of 21,996 outcomes
across 114 implementations with no skipped points.
