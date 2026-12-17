# Interval columns in lifted termination checks

The [additional roots](additions.txt) raise the cumulative lower bound from
[988](../2026_12_17_cubical_determinant/checked.txt) to [989 of 1,257](checked.txt)
(78.68%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

[Decision 2373](../../../decisions/2373_interval_columns.md) retains the
primitive interval column. The 134 definitions passed in all four modes.
The measured build uses 474bc70b1 plus this change, before the concurrent
evaluation update. All 3,167 release cases from core, elab and upstream
accepted and rejected suites passed on that build.

[Control samples](controls.tsv) compare ix19f (474bc70b1) and term19g
with the same reference command in ABBA order. Both roots gave identical
output. Changes in two-run means on the shared host follow. Concurrent
builds make the wall differences inconclusive.

| Root | Wall | User | Peak RSS | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| HITs.Torus.Base | +3.20% | −0.35% | −0.11% | −0.10% |
| HITs.Join.Base | −14.23% | −0.72% | −0.35% | −0.08% |

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
