# Package coverage at 6271f06f

The [combined run](results.json) started a fresh development checker
for each root including its imports, on Darwin arm64 at
`6271f06f65810c8e7acb36beb3974debd88848b0`. Each check had a 30-second timeout
and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since de82bcc9 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,187 / 1,187 | [+4](compare_standard_library.json) | 0 | 0 |
| Cubical v0.9 | 144 / 1,091 | [0](compare_cubical.json) | 947 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,430 successes in the [previous run](../2026_12_13_package_coverage_de82bcc9/README.md)
still pass. The total rose to 1,434. Three standard library files passed
with warnings. In Cubical v0.9, 745 roots first fail at the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md) and
173 encounter `--lossy-unification`.

## Standard library v2.4

All 1,187 unmodified roots checked with their imports. The four
previous failures also passed separately under the reference, native,
cached and projection evaluators.

| Module | Definitions | Change | Paired measurements |
| --- | ---: | --- | --- |
| Codata.Sized.M.Properties | 20 | [Infer nested copattern arguments](../../../decisions/0970_nested_copattern.md) | [Explicit recursive calls](../2026_12_13_nested_copattern/README.md) |
| Codata.Sized.Colist.Properties | 121 | [Check arrow codomains in the source context](../../../decisions/0972_arrow_scope.md) | [Lifted helper](../2026_12_13_arrow_scope/README.md) |
| Effect.Monad.Partiality.All | 82 | [Check index universes after parameter inference](../../../decisions/0971_inferred_index_universes.md) | [Three controls](../2026_12_13_inferred_index_universes/README.md) |
| Codata.Musical.Colist.Infinite-merge | 53 | [Pass generalized predicates to pattern lambdas](../../../decisions/0973_generalized_clauses.md) | [Explicit signature](../2026_12_13_generalized_clauses/README.md) |

## Evaluator batches

At 6271f06f, repeat the standard library check in the order of
[standard_library.json](standard_library.json). Run the first 1,024
files together and then the last 163 with the same settings.

```sh
agx check --diagnostics compact --eval-mode <mode> --jobs 4 \
  --include .x/fixtures/git/standard_library/src <files>
```

For each of reference, native, cached and projection, the 1,187
reported paths matched the input list in order. Concatenating the
two batches within each mode gave identical output across modes.

| Stream | Lines | SHA-256 |
| --- | ---: | --- |
| Standard output | 1,187 | `fa0c5a0b2074d30745f7076dd939740a55e10faa389f9e3cbabd2998a0505d61` |
| Warnings | 25 | `5ecd02bb52d0017b7471027b0c97387f484ba70059d3b53500230f2cb1865113` |

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
The [Cubical importer](../2026_12_13_package_coverage_e6d1ad41/README.md#source-checks-against-agda-280)
covered exactly the 144 Cubical successes observed here.

The separate `--double-check` pass succeeded for
Effect.Monad.Partiality.All and Codata.Musical.Colist.Infinite-merge.
For the two sized modules, it stopped in imports with unresolved size
constraints on [map](../2026_12_13_package_coverage_de82bcc9/README.md#sized-container-inference)
and [infinity](../../../decisions/0972_arrow_scope.md).
The earlier [AVL check](../../../decisions/0964_avl_membership.md)
also remains open. The package counts measure source acceptance.
They do not establish equivalence of elaborated terms.

## Separate upstream Cubical checks

The [last full run at f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. All 323 passed again in a batch at 6271f06f,
following the [previous procedure](../2026_12_13_package_coverage_e6d1ad41/README.md#separate-upstream-cubical-checks).
This subset does not update the full-run total.

The [earlier full-file check](../2026_12_13_package_coverage_eac6ee15/README.md#separate-upstream-cubical-checks)
of Algebra.AbGroup.Base exhausted its budget after the qualified operator
was resolved. That file is outside the rechecked subset.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49025499123)
ran 4,714 named cases. Agda double-checked all 138 safe specifications.
All four agx modes returned identical output for the same sources
(SHA-256 `32828257c5338a0faff68c62348ef70cc462619422e6191d5aae763dfddc5f6c`).
Native refinement remains open. The [instrumented run](coverage.json)
covered 38,101 of 39,513 lines and 19,516 of 21,537 outcomes across 114 implementations
with no skipped points.
