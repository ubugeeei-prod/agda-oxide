# Coverage and compatibility at f1c96972

The Darwin arm64 instrumented test run covered 114 implementations with
zero skipped points. [CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48975060152)
reported 4,370 named cases and 138 modules with tests and safe Agda
specifications. The arm64 verification report's source hashes matched
the checkout used for coverage. Native implementation refinement remains open.

| Revision | Lines reached | Branch outcomes reached |
| --- | ---: | ---: |
| [7753ec97](../2026_12_12_branch_coverage_7753ec97/README.md) | 35,717 / 37,026 (96.46%) | 17,958 / 19,734 (91.00%) |
| [f1c96972f210108742c4644ebac440dfa5c5d2d9](coverage.json) | 35,821 / 37,137 (96.46%) | 18,033 / 19,806 (91.05%) |

Tests reached 104 additional lines and 75 additional branch outcomes.
The implementation grew by 111 measured lines and 72 branch outcomes.
This leaves seven more missed lines and three fewer missed outcomes.

## Mutation testing

[Additional index tests](../../../decisions/0796_index_splitting_tests.md)
raised detection from 243 to 257 of 362 mutations on the same implementation.
After [record field recovery changed](../../../decisions/0804_record_index_fields.md),
the [rerun](../2026_12_12_record_index_fields/mutations.txt) detected 256
of 360 mutations. There were 104 survivors, no exclusions and no timeouts.
The last two totals refer to different sets of mutations.

## agda2hs

The [focused run](agda2hs/results.json) used eight workers, a 30-second
deadline per source and the same manifest as the previous measurement.
All [103 modules](agda2hs/agda2hs.json) finished. The
[comparison with 7753ec97](agda2hs/comparison.json) retains all 70
previous acceptances and adds 28. The [comparison with c4bb382e](agda2hs/from_full.json)
retains all 83 acceptances from the [five-package run](../2026_12_12_fixture_compatibility_c4bb382e/README.md)
and adds 15. Keep those revisions separate in aggregate counts.

Three roots reach the unsupported `--allow-unsolved-metas` option in
Haskell.Law.Num.Word. Haskell.Extra.Delay stops at an unsolved constraint
at 23:36. Haskell.Law.Applicative.FromMonad stops at an unsolved implicit
argument at 51:28.

Match every source path against the [retained Agda 2.8.0 observations](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
The manifest run accepted all 103. The independent run with the additional
`--double-check` option accepted 65. See the [original procedure](../2026_12_12_branch_coverage_7753ec97/README.md#agda2hs).

| agx | Agda with manifest flags | Agda with additional check | Modules |
| --- | --- | --- | ---: |
| Accepted | Accepted | Accepted | 61 |
| Accepted | Accepted | Rejected | 37 |
| Rejected | Accepted | Accepted | 4 |
| Rejected | Accepted | Rejected | 1 |
