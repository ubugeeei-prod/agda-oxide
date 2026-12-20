# Complete ordinary opaque record retries within the unfolding scope

After 777d40140, Categories.Diagram.End.Properties failed at
134:35. The isolated change restores it and End.Limit (388
definitions) in reference mode. Agda 2.8.0 accepted Properties
in ordinary package mode from source with the pinned standard
library. Its separate double check still fails at 141:29.

[Combined runs](integration.tsv) on 164286c37 with the pending
lossy dependency and reflected absurd clause changes checked
Properties and Agda Unimath's transpositions with the default
limits, compact diagnostics and one job. All 1,372 named cases
passed. The lint alias passed after adding the missing proof
in 9583b5bb1. Both roots were counted earlier.

The [alternating control](controls.tsv) checked the same 20
definitions in Agda Unimath's foundation.automorphisms with the
isolated release builds before (A) and after (B). Median user
time was 0.945 and 0.940 s. Maximum RSS was 157,696,000 and
157,286,400 bytes. This small difference need not generalize.
End.Parameterized still runs out of checking resources.
