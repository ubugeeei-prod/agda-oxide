# Finishing the suspension map proof

The [additional roots](additions.txt) raise the cumulative lower bound from
[979](../2026_12_17_cubical_paired_boundary/checked.txt) to [980 of 1,257](checked.txt)
(77.96%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

After [closing the result families](../2026_12_17_dependent_transport_lines/README.md)
the full SuspensionMap still exhausted its step budget. [Stopping
irrecoverable trials](../../../decisions/2360_retained_call_trials.md)
allows all 79 definitions to check in each mode. PinSn still fails at
line 177 and contributes no credit.

[Controls](controls.tsv) compare 0f5bff509 (sm17h) and the new trial
(sm17m) with the reference evaluator, twice per build in ABBA order.
Both output comparisons were byte-identical. For Homotopy/Group/Base
mean wall time moved −5.39%, user time +0.17%, peak RSS +5.43% and
instructions −1.83%. For Algebra/Group/GroupPath the corresponding
changes were −6.53%, −3.24%, −1.06% and −0.56%. The Base memory
increase repeated. Concurrent builds and other checks make timing
differences uncertain.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
