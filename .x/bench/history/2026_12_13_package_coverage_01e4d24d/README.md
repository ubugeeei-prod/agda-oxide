# Package coverage at 01e4d24d

The [combined run](results.json) started a fresh development checker
for each root including its imports, on Darwin arm64 at
`01e4d24d7f85d520668d9e41fe811b037ce0b85b`. Each check had a 30-second timeout
and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 8087cd60 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,187 / 1,187 | [0](compare_standard_library.json) | 0 | 0 |
| Cubical v0.9 | 167 / 1,091 | [+1](compare_cubical.json) | 924 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,456 successes in the [previous run](../2026_12_13_package_coverage_8087cd60/README.md)
still pass. The combined total rose to 1,457. Three standard library
modules passed with warnings. All 1,187 standard library outcomes
matched 8087cd60 byte for byte. The four modes also agreed on the
103 agda2hs roots in a batch with the same include paths and three
workers (SHA-256 `ead71ad13abdac2967db8951ccf5756a0c70356d37cab9a2cd40b65e245a5cb0`).

## Cubical gains

The [local interval argument change](../../../decisions/0996_local_interval_arguments.md)
allows Experiments.EscardoSIP to check 45 definitions. A later use of
an inferred path supplies its endpoints before a local type family
needs to compute them. See the
[paired measurements](../2026_12_13_local_interval_arguments/README.md).

For reference, native, cached and projection, run
`agx check --jobs 3 --include <cubical> --eval-mode <mode>` on the
167 accepted files in source path order. The output matched the input
list and was identical across all four modes (SHA-256
`99bb19e57c9d68e51dfcac10906e2ff4907bdf506f2b776eb467f94685d060ee`).

Among the remaining 924 rejections, 747 first reach the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md)
and 173 encounter [lossy unification](../../../decisions/0619_rewriting_differential.md).
The other 4 stop at 4 distinct file and line pairs.

See the [previous diagnostic run without the option](../2026_12_13_package_coverage_37d1d3c3/README.md#where-the-option-refusals-lead).
The pinned checks retain all source flags.

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
It also accepted one importer of all 167 successes in
[cubical.json](cubical.json). Follow the [Cubical importer procedure](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with module name Accepted89 (SHA-256
`3cd18b98aa5367a75c860f67c2ef32885edda2e639a0ff9b1d4596d71637cb75`).

The [limitations of internal checks on dependencies](../2026_12_13_package_coverage_8dc89982/README.md#source-checks-against-agda-280)
remain. Source acceptance does not establish equivalence of elaborated terms.

## Focused mutation check

Run the [expression tests](../../../../agda-oxide/semantics/elab/expressions/expression_test.ml)
with the local interval change on 8087cd60. All 72 tests passed
before and after restoring the implementation. Each of the following
changes compiled and failed a source test.

| Mutation | Result |
| --- | --- |
| Remove the deferred local type guard | Changed the diagnostic for a reversed path |
| Require the function name to equal the interval name | Rejected a valid family |
| Forget the binder name under parentheses | Rejected a valid family |

A first attempt at the third mutation did not compile because it
removed the only recursive call. It is excluded from the score.
Agda 2.8.0 with double checking and the four agx modes agreed on a
local success and five rejections. The negative cases covered both
endpoints, a reversed path, a hole and an inferred standalone
definition. Agda reported unsolved metas on the last one and agx
reported an endpoint mismatch.

## Separate upstream Cubical checks

The [last full run at f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. Take the [345 roots checked at 8087cd60](../2026_12_13_package_coverage_8087cd60/README.md#separate-upstream-cubical-checks)
and the new module above. Sort their upstream paths and run
`agx check --include <root> --jobs 3`. All 346 passed.
Agda also accepted an importer of those 346 modules in the same
order with module name Accepted89 (SHA-256
`2d3452214c61ea37bfe1c883053a3dae21e5d4f4f879854405d504f90edd3e1a`).
This targeted run leaves the earlier full-run count unchanged.
The [Algebra.AbGroup.Base check](../2026_12_13_cubical_sharing/README.md)
remains outside this subset. See also the [separate samples of work to exhaustion](../../../decisions/0992_conversion_samples.md).

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49038253693)
ran 4,745 named cases. Agda double-checked all 138 safe specifications.
All four agx modes returned identical output for the same sources
(SHA-256 `7e35a49227eebe09b382cc5dd23f032daf9c1540d5952cd748a46e30c6a0ee09`).
The existing [GuardDepth proof](../../../../agda-oxide/semantics/elab/datatypes/termination.agda)
checks strict decrease for observations with a common remaining budget.
Native refinement remains open.
The [instrumented run](coverage.json) covered 38,550 of 39,974 lines and 19,824 of 21,882 outcomes
across 114 implementations with no skipped points.

## Integration with path evaluation

The [path evaluation change](../../../decisions/0997_path_observation.md)
at `c1f43862` followed the package run.
[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49038498033)
checked 4,747 cases and all 138 specifications. The additional
PathEndpoints proof changed the four-mode specification log
(SHA-256 `17f09c2d373c2d5ee70720c07debcf1baf43d30886475548e5317d8d84b03c58`).
Native and cached mode both reproduced the Cubical and agda2hs success
logs above. All four modes reproduced the diagnostics and results
for the six local interval examples and the eleven guarded path examples.
The package table and instrumented counters remain tied to `01e4d24d`.
