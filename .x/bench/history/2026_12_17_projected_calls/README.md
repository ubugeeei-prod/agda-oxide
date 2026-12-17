# Inferring projected calls in UnivariatePolyHIT

The [additional roots](additions.txt) raise the cumulative lower bound from
[990](../2026_12_17_cubical_list_polynomials/checked.txt) to [991 of 1,257](checked.txt)
(78.84%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

[Decision 2376](../../../decisions/2376_projected_calls.md) recovers the
retained addition when a record is solved after projection. The original
UnivariatePolyHIT failed at 37:48 before the change. All four modes now check
its 51 definitions.

[Control samples](controls.tsv) alternate the parent (red19m) and candidate
(trial19m) in ABBA order. Both used the command below with default reference
evaluation and produced identical successful results. Mean relative changes
on this shared host were as follows.

| Root | Wall | User | Peak RSS | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| HITs.Torus.Base | −9.98% | −0.12% | −0.12% | −0.02% |
| Data.Nat.Properties | +8.07% | +2.33% | +0.18% | +0.15% |

Two observations per build cannot distinguish a speed change from scheduler
noise, particularly on the short Nat workload.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
