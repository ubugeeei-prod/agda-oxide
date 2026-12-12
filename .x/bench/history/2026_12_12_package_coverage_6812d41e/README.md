# Package compatibility at 6812d41e

All three runs used the same clean Darwin arm64 development build at
`6812d41e89f0588513bd58c0aab2347ae309c43e` and the same fixture manifest.
Each root ran in a fresh process with its imports, eight concurrent
workers, a 30-second deadline and 65,536 bytes per output stream.
These checks measure source acceptance. They do not exercise execution
or establish identical elaborated terms or diagnostics.

| Package | Before | Accepted | Rejected | Incomplete | Change by path |
| --- | ---: | ---: | ---: | ---: | --- |
| [Standard library](standard_library/results.json) | 1,086 | 1,102 | 84 | 1 | [+16](standard_library/comparison.json) |
| [Cubical](cubical/results.json) | 108 | 120 | 971 | 0 | [+12](cubical/comparison.json) |
| [agda2hs](agda2hs/results.json) | 98 | 103 | 0 | 0 | [+5](agda2hs/comparison.json) |

All previous successes still passed. For each fixture name, run
`./x corpus --fixture NAME --jobs 8 --output DIR` in a clean checkout.
Use a fresh directory for each package. Run
`./x corpus compare NAME BEFORE DIR` with the
[five-package run](../2026_12_12_fixture_compatibility_c4bb382e/all/results.json)
for the first two and the [later focused run](../2026_12_12_branch_coverage_f1c96972/agda2hs/results.json)
for agda2hs. The [comparison with the five-package run](agda2hs/from_full.json)
shows 20 additional agda2hs successes since that earlier baseline.

## Standard library

The [per-root outcomes](standard_library/standard_library.json) include
three successes with warnings. Six new roots use regular expressions,
four use rational arithmetic, three concern vector relations, two
concern list subsets and one is Data.List.Relation.Unary.Sufficient.
Data.Rational.Solver moved from a rejection to a timeout. The collector
reported incomplete evidence and exited unsuccessfully. A separate
[budget check](../../../decisions/0828_binary_composition.md) also stopped
before completing the solver. Keep the observed timeout in the table.

To compare the gains against Agda 2.8.0, export the pinned src tree
to an empty directory. In a fresh module import the new Text.Regex,
Data.Rational, vector and subset modules plus Data.Rational.Solver.
Check Data.List.Relation.Unary.Sufficient as a separate root.
Both checks passed, including the solver in the upstream run.

Agda 2.8.0 also accepted one module importing **all 1,102 accepted roots**
in path order. Use plain imports as in the Cubical procedure below and
`--warning=noUnsupportedIndexedMatch` from the standard library. Set
`{-# OPTIONS --guardedness --sized-types --rewriting #-}` on the importer
only. Without guardedness the importer cannot import Codata.Guarded.M.
The check emitted warnings, including deprecations. This aggregate run
shares interfaces within the exported tree. It checks the positive set
and leaves the 84 rejections unclassified by upstream.

## Cubical

The [per-root outcomes](cubical/cubical.json) add NatMinusOne and
NatMinusTwo modules, products and base modules for FreeGroup,
SetCoequalizer and SetQuotients. The most frequent stop rose from 697
to 725 roots as more imports passed. Preserve
[the check on the first corner of a square](../../../decisions/0705_square_endpoint_oracle.md).

Agda 2.8.0 accepted a module importing all 120 accepted roots in path
order. Export the pinned tree, convert each accepted relative path to
a dotted module name without the extension, and use one plain import
per module. Use the flags in cubical.agda-lib, including safe mode.
Both upstream package checks used separate exported trees, local include
directories and `--no-libraries`. No fixture sources were edited.

## agda2hs

The [103 successful paths](agda2hs/agda2hs.json) exactly match the
[Agda 2.8.0 successes](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv)
with the manifest flags. Adding `--double-check` upstream gave 65 successes.
The five gains are Delay, FromMonad, Num, Num.Int and Num.Word. The
[option handling](../../../decisions/0818_closed_solutions.md) still rejects
open goals even in modules that request `--allow-unsolved-metas`.

## Native tests

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48977502820)
passed on x64 and arm64. The arm64 source hashes matched the checkout.
It recorded 4,412 named cases and 138 modules with tests and safe Agda
specifications. Implementation refinement remains open. The separate
[instrumented run](coverage.json) reached 36,019 of 37,341 lines and
18,187 of 19,992 branch outcomes with no skipped points. The missed
counts grew by six lines and 32 outcomes since
[f1c96972](../2026_12_12_branch_coverage_f1c96972/README.md).
