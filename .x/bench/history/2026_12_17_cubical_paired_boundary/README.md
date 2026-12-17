# Path boundaries with two natural indices

The [additional roots](additions.txt) raise the cumulative lower bound from
[976](../2026_12_17_cubical_tagged_pair/checked.txt) to [979 of 1,257](checked.txt)
(77.88%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

Wedge checked on 8031ec7aa (sn1). The [paired boundary rule](../../../decisions/2357_paired_boundary.md)
then enabled CupProduct and S2wedgeS1wedgeS1 (scup3). The unfinished
SphereProduct and RingLaws checks contribute no credit.

[Controls](controls.tsv) are two runs per build in ABBA order, with
identical output. On this busy machine Wedge and Coproduct both took
12.4% longer on average. Wedge peak RSS moved +2.43% and retired
instructions −0.26%. Coproduct peak RSS moved −0.48% and retired
instructions less than 0.01%. Concurrent builds and other checks
overlapped these runs. In a [reverse-order repeat](reverse.tsv)
with the same outputs, mean wall times moved −7.55% and −17.20%
respectively. Peak RSS moved +1.89% and −0.60%, and instructions
−0.28% and −0.12%. The two orders disagree on elapsed time. The small
increase in Wedge peak memory repeated.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
