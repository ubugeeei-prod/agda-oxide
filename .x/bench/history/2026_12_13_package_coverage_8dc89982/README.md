# Package coverage at 8dc89982

The [combined run](results.json) started a fresh development checker
for each root including its imports, on Darwin arm64 at
`8dc899826bf71c4f9069bde2ee570f71ad4c719b`. Each check had a 30-second timeout
and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 10 --output .tools/packages
```

| Package | Accepted | Gain since 6271f06f | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,187 / 1,187 | [0](compare_standard_library.json) | 0 | 0 |
| Cubical v0.9 | 149 / 1,091 | [+5](compare_cubical.json) | 942 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,434 successes in the [previous run](../2026_12_13_package_coverage_6271f06f/README.md)
still pass. Three standard library files passed with warnings.
The [run before the optimization](before_optimization.json) used eight
workers at 61eebff8. The three outcome files were byte-identical at
both commits, including all rejection diagnostics.
The [four evaluator batches](../2026_12_13_package_coverage_6271f06f/README.md#evaluator-batches)
at 6271f06f covered all 1,187 standard library files.

## Cubical gains

All four evaluators checked all 149 accepted roots after the
[copattern optimization](../../../decisions/0977_copattern_pairs.md).
For each evaluator, run `agx check --jobs 3 --include <cubical>
--eval-mode <mode>` on the accepted files in path order. All four
batches printed the same 149 lines (SHA-256
`044091b68a3040b99feb54334f885d98a9c9770b51ba7e0d73ad1df00f26eade`). The five gains below first passed together at 61eebff8.
A re-export can check without adding local definitions.

| Module | Definitions | Change | Paired measurements |
| --- | ---: | --- | --- |
| HITs.Modulo.Base | 6 | [Check an omitted interval argument](../../../decisions/0974_synonym_paths.md) | [Written lambda](../2026_12_13_synonym_paths/README.md) |
| Functions.Morphism | 10 | [Keep a delimiter for the outer operator](../../../decisions/0975_repeated_delimiters.md) | [Parenthesized middle term](../2026_12_13_repeated_delimiters/README.md) |
| HITs.UnorderedPair.Base | 7 | [Disambiguate path endpoints](../../../decisions/0976_path_carrier.md) | [Explicit carrier](../2026_12_13_path_carrier/README.md) |
| HITs.UnorderedPair.Properties | 13 | Imports the base module | |
| HITs.UnorderedPair | 0 | Re-exports both modules | |

Of 942 remaining rejections, 746 first reach the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md)
and 173 encounter `--lossy-unification`. HITs.Modulo now reaches
the square endpoint after checking HITs.Modulo.Base.

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
Agda also accepted one importer of all 149 successes in
[cubical.json](cubical.json). Follow the [Cubical importer procedure](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with module name Accepted75 (SHA-256
`d71a9d16c2d8ec7e370d16f8c727824e9d81ba9961ef2ba40d9805b02819968c`).

The additional `--double-check` pass for HITs.Modulo.Base stopped at
Cubical.Foundations.Prelude line 588 with `ShouldBePath`. The
[standard library limitations](../2026_12_13_package_coverage_6271f06f/README.md#source-checks-against-agda-280)
also remain open. Source acceptance does not establish equivalence
of elaborated terms.

## Focused mutation check

Apply one mutation at a time to 61eebff8. Build and run the named
test executable, then restore the source. All four mutants compiled.
Each failed an assertion in a new case. The original 81 cases passed
before and after the experiment.

| Change | Test executable | Failure |
| --- | --- | --- |
| Omit the `IZERO` check in `Expression.path_boundary` | synonym_terms_test | Accepted a wrong left endpoint |
| Omit the `IONE` check in the same function | synonym_terms_test | Accepted a wrong right endpoint |
| Ignore `written_variable` in `Generalization.constrain_path_carrier` | datatypes_test | Solved an explicitly supplied variable |
| Replace `next = count` with `next > count` in `Mixfix.resolve_plain` | mixfix_test | Failed to parse the nested operator |

These four mutations target the new cases. They do not measure
mutation coverage across the whole checker.

## Separate upstream Cubical checks

The [last full run at f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. At 8dc89982, take the 323 successes
from [that run](../2026_12_13_package_coverage_81e9a119/upstream/cubical.json)
and the five modules in [Cubical gains](#cubical-gains). Sort by
source path and check the upstream copies together with
`agx check --include <root> --jobs 3`. All 328 passed.
Agda accepted an importer of these 328 modules, ordered by source path
with module name Accepted75 (SHA-256
`41592861efe3d07e28722dff6622b3966c8bf6548e1688d26e07298d7a4559e0`).
These targeted checks do not update the full-run total. At 61eebff8, two other
checks, HITs.Modulo and HITs.Bouquet.FundamentalGroupProof, exhausted
their resource budgets.

The [earlier full-file check](../2026_12_13_package_coverage_eac6ee15/README.md#separate-upstream-cubical-checks)
of Algebra.AbGroup.Base exhausted its budget after the qualified operator
was resolved. That file is outside the rechecked subset.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49027074785)
ran 4,718 named cases. Agda double-checked all 138 safe specifications.
All four agx modes returned identical output for the same sources
(SHA-256 `ff3fd4cce33cc5c8b66e7855a69ff2ec3caabd575fad310adac8f939b722fef6`).
Native refinement remains open. The [instrumented run](coverage.json)
covered 38,189 of 39,615 lines and 19,576 of 21,625 outcomes across 114 implementations
with no skipped points.
