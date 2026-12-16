# Checking let-bound path lambdas

The [new roots](additions.txt) bring Cubical f92da774 from
[934](../2026_12_17_cubical_coprime/checked.txt) to [936 of 1,257](checked.txt) (74.46%).
The previous roots retain their original evidence.

[Decision 2327](../../../decisions/2327_local_path_lambdas.md) describes
the previously premature function inference in IntegerMatrix.Elementaries.
The two reference controls produced identical definition counts before
and after the change. The single samples below include concurrent work.
The higher RSS and instruction count for Divisibility are retained here.
These measurements do not establish a speedup.

| Control | Definitions | Real seconds | User seconds | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Data.Int.Divisibility before | 179 | 63.51 | 57.42 | 1673068544 | 461362374449 |
| Data.Int.Divisibility after | 179 | 54.42 | 52.52 | 1738997760 | 461493645638 |
| ZCohomology.GroupStructure before | 215 | 26.24 | 22.22 | 1052868608 | 171726620763 |
| ZCohomology.GroupStructure after | 215 | 21.26 | 20.22 | 1052966912 | 171651260001 |

The [measurements](integration.tsv) include imports and startup on a
shared Apple M2 Max. Each mode ran in a fresh process using the release
build of `1cc8ee042` plus this change with pinned OxCaml and the default per-module budget.
From the package root run
`ag2o check --jobs 1 --include . --diagnostics compact --eval-mode MODE FILE`.
Agda 2.8.0 checked the [same files](sources.sha256) in a separate checkout
with `agda --no-default-libraries FILE`.
