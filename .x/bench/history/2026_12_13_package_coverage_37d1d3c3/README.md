# Package coverage at 37d1d3c3

The [combined run](results.json) started a fresh development checker
for each root including its imports, on Darwin arm64 at
`37d1d3c3ab870299fdb156d0db2852033c7ad93b`. Each check had a 30-second timeout
and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 1e1d0719 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,187 / 1,187 | [0](compare_standard_library.json) | 0 | 0 |
| Cubical v0.9 | 163 / 1,091 | [+2](compare_cubical.json) | 928 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,451 successes in the [previous run](../2026_12_13_package_coverage_1e1d0719/README.md)
still pass. The combined total rose to 1,453. Three standard library
modules passed with warnings. All 1,187 standard library outcomes
matched 1e1d0719 byte for byte. The four modes also agreed on the
103 agda2hs roots in a batch with the same include paths and three
workers (SHA-256 `ead71ad13abdac2967db8951ccf5756a0c70356d37cab9a2cd40b65e245a5cb0`).

## Cubical gains

[Nested point equations](../../../decisions/0990_nested_points.md)
now reduce after termination checking in Data.NatPlusOne.MoreNats.AssocNat.Properties.
The module checks all six definitions. The parent re-exports them.
See the [paired measurements](../2026_12_13_nested_points/README.md).

For reference, native, cached and projection, run
`agx check --jobs 3 --include <cubical> --eval-mode <mode>` on the
163 accepted files in source path order. The output matched the input
list and was identical across all four modes (SHA-256
`ab2b90869844b31c218aab4d7a38b7fda4079d9aaca2d10267aba444efe39d39`).

Among the remaining 928 rejections, 747 first reach the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md)
and 173 encounter [lossy unification](../../../decisions/0619_rewriting_differential.md).
The other 8 stop at 7 distinct file and line pairs.

## Where the option refusals lead

All 173 roots rejected on `--lossy-unification` still failed in a
separate diagnostic run without that option. Of those, 172 reached
`Foundations/Equiv/Properties.agda:195:74`. The remaining root,
`HITs/James/Inductive/Coherence.agda`, stopped at 486:12 on
`h i0 i` versus `f (sqr i0 i)`. With the usual library flags,
Agda 2.8.0 accepted both copies of Coherence. This identifies a
separate computation to investigate.

To reproduce, select the 173 paths whose standard error in
[cubical.json](cubical.json) contains `lossy-unification`, in file
order. Copy the pinned Cubical tree and library file to
`.tools/diagnostic87/`. Within that copy replace 159 standalone
`{-# OPTIONS --lossy-unification #-}` lines with blank lines and
remove the flag from the single options line that also enables
`--cubical --no-import-sorts`. Preserve line numbers and comments.
Run `agx check --diagnostics compact --include .tools/diagnostic87/`
on each copied path in a fresh process. Record the relative path
starting with `Cubical/`, exit status and first diagnostic line,
separated by tabs and terminated with LF. The SHA-256 is
`07a5da10aa9c42bd6342bab8d21a7d2f0d592141274ef18cfbcf9fd796fcec55`.
Each process exited 1. These edited inputs are excluded from all
coverage totals. The check cannot predict how implementing the
option would affect elaboration.

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
It also accepted one importer of all 163 successes in
[cubical.json](cubical.json). Follow the [Cubical importer procedure](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with module name Accepted86 (SHA-256
`2451a3bb257273c624fc2c1e8d4437429db9319357fdf83d33032eb455f6998d`).

The [limitations of internal checks on dependencies](../2026_12_13_package_coverage_8dc89982/README.md#source-checks-against-agda-280)
remain. Source acceptance does not establish equivalence of elaborated terms.

## Focused mutation check

Run `definitions_test.exe` at eb6076ae with the nested point
changes. All 21 cases passed before and after restoring the changes.
Each isolated mutation in `finish_function` compiled and failed the
[new source test](../../../../agda-oxide/semantics/elab/clauses/definitions_test.ml).

| Mutation | Result |
| --- | --- |
| Invert the higher inductive split guard | Rejected the valid nested point |
| Compare the left side with itself | Accepted an incorrect endpoint |
| Drop the remaining queue after one comparison | Accepted an incorrect endpoint |

Agda 2.8.0 with double checking and all four agx modes agreed on
one success and six rejections. These include mismatches on either
end of the path, an unresolved hole and a termination failure.

## Separate upstream Cubical checks

The [last full run at f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. Take the [340 roots checked at 1e1d0719](../2026_12_13_package_coverage_1e1d0719/README.md#separate-upstream-cubical-checks)
and the two new modules above. Sort their upstream paths and run
`agx check --include <root> --jobs 3`. All 342 passed. The follow-up and
four-mode batches used the executable built at c84c3511. It matched
the 37d1d3c3 executable byte for byte. Only the test expectation and
the decision record changed between the two builds.
Agda also accepted an importer of those 342 modules, in the same
order with module name Accepted86 (SHA-256
`19fdbfe93335f2405f16ea110a67ae42160dfe60106033b7b1352a81b583b143`).
This targeted run leaves the earlier full-run count unchanged.
The [Algebra.AbGroup.Base check](../2026_12_13_cubical_sharing/README.md)
remains outside this subset. See also the [separate samples of work to exhaustion](../../../decisions/0992_conversion_samples.md).

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49035813737)
ran 4,738 named cases. The [closed cube test](../../../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml)
now expects the termination error observed in Agda and all four modes. Agda double-checked all 138 safe specifications.
All four agx modes returned identical output for the same sources
(SHA-256 `cf9d9ab6658124fc40acba50cd74018f53069beb097c75f1242fca98d85e4581`).
The [NestedPoint proof](../../../../agda-oxide/semantics/elab/clauses/definitions.agda)
extends the point rule to arbitrary finite nesting. Native refinement remains open.
The [instrumented run](coverage.json) covered 38,447 of 39,878 lines and 19,744 of 21,805 outcomes
across 114 implementations with no skipped points.

## Integration with forwarded pair projection

After [the projection change](../../../decisions/0991_forwarded_pair.md)
at e5d68926, repeat the accepted Cubical and agda2hs batches in native
and cached modes. Both still match the reference streams above. All
four evaluators checked the 138 specification sources with identical
output (SHA-256 `50c3049c359819182ee97bcdce0fd844e83ad1ba5aebc5ddd5a866f6b3f13766`).
Only the number of definitions in eval.agda changed, from 1,185 to
1,186. The package totals and instrumentation above stay at 37d1d3c3.
