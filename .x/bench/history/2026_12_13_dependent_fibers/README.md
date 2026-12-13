# Dependent fibers and parameterized squares

The [elaboration changes](../../../decisions/1064_dependent_fibers.md)
add Cubical.HITs.EilenbergMacLane1.Base to the
[previous 519](../2026_12_13_more_fibers/README.md).
Agda 2.8.0 accepted this import using the same procedure with
Checked346Em, SHA-256
`55230bf9fcdbfcb3bdb8935a8c8987cdc9c5a89cdadeafe605cd0f898585cbb6`.
Reference, native, cached and projection gave identical output for
the new module (26 definitions) and the previous five additions.
A further search at 68cc7ec9 found Homotopy.Prespectrum,
Homotopy.Serre.PointedHITs, Homotopy.Spectrum and
Homotopy.Spectrum.Truncation. All four evaluators agreed on the
definition counts (18, 3, 16 and 8). Agda 2.8.0 checked the four
imports in order as Checked353New with SHA-256
`e155298d6e54a7aac2cadcac76548f4125ef475ac66c6bd1013d09194e932816`.
The [524 paths](checked.txt) are a cumulative lower bound on f92da774.
Agda 2.8.0 also accepted the whole list in one importer using the
[standard procedure](../2026_12_13_reflected_set/README.md) with
module Checked359New and SHA-256
`eaa0bd23d5715f1c0c1705292a103f4eda43be7380beb78b88e7a8e9126ee185`.
All four modes reproduced the pinned 171 Cubical and 103 agda2hs
successes with identical definition counts.

## Equal-output control

Repeat the [alternating control](../2026_12_13_pushout_flattening/README.md#equal-output-control)
on HITs.FiniteMultiset.Properties and HITs.S2.Base with one job in
reference mode. Both binaries gave identical success lines for every
pair. The [eight measured pairs](pairs.csv) exclude the warmup.

| Apple Silicon macOS | Wall (s) | User (s) | Peak RSS (bytes) | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 5a0b2994 | 0.900 | 0.860 | 130,408,448 | 7,572,602,383.5 |
| Combined changes | 0.900 | 0.865 | 131,997,696 | 7,598,378,683 |

Median elapsed time held steady. Median peak RSS increased 1.22%
and retired instructions increased 0.34%. Keep the changes for
correctness and compatibility.
