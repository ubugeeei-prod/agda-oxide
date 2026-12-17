# Checking coproduct cohomology

The [additional roots](additions.txt) raise the cumulative lower bound from
[973](../2026_12_17_cubical_numeral_heads/checked.txt) to [974 of 1,257](checked.txt)
(77.49%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

Two full projection arguments now suffice when a rigid call consumes
the whole pair. See [decision 2353](../../../decisions/2353_blocked_pair_calls.md).
The additional root has seven definitions.

[Controls](controls.tsv) compare d64e236ba (pcl1) with the single
unifier change (pc1) in ABBA order. Output matched. Mean instruction
counts changed by less than 0.02% and mean peak RSS by less than 0.02%
on both Unit and GroupPath. GroupPath wall time rose 1.62%. Unit's third
sample spans an interruption (344.84 s elapsed, 10.60 s user), so its
wall time is inconclusive. The [first run](first.tsv) also includes an
interruption in the first control. The original reference check took
508.51 s elapsed and 14.23 s user. A repeat took 11.41 s elapsed. The integration table uses a
further replay with the concurrent Glue change at 62dfb192c. No speedup is claimed.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
