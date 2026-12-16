# Inferring path motives over sibling projections

The [new roots](additions.txt) bring Cubical f92da774 from
[929](../2026_12_17_cubical_determinants/checked.txt) to [931 of 1,257](checked.txt) (74.07%).
The previous roots retain their original evidence.

[Decision 2326](../../../decisions/2326_projected_path_motives.md)
describes the change. Data.Int.Divisibility used to fail on the
fibrancy check at 301:8. It now checks all 179 definitions, and
Data.Nat.GCD checks 168. No time comparison uses a failed check.

## Equal-output control

ZCohomology.GroupStructure checked 215 definitions in reference mode
before and after the change, with identical output. On this single
shared-host sample CPU and wall time increased, with little change in
retired instructions or resident memory. No speedup is claimed.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| c78537889 | 23.14 | 20.81 | 1052737536 | 171740295146 |
| With pruning | 26.24 | 22.22 | 1052868608 | 171726620763 |

## Reproduction

The [measurements](integration.tsv) include imports and startup on a
shared Apple M2 Max. Each mode ran in a fresh process using the release
build of `7dc627650` plus the projection pruning fix with pinned OxCaml
and the default per-module budget.
From the package root run
`ag2o check --jobs 1 --include . --diagnostics compact --eval-mode MODE FILE`.
Agda 2.8.0 checked the [same files](sources.sha256) in a separate checkout
with `agda --no-default-libraries FILE`.
