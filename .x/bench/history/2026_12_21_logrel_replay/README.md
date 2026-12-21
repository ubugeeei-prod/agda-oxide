# Replay every Logrel-MLTT root on one release

The release at `6c96d4766` checked [all 94 roots](replay.txt)
of Logrel-MLTT at `9d6e290064962a1987c9e1a131c2fb967d6ef928`.
It used the reference evaluator, one job, compact diagnostics and
the manifest include paths for Logrel-MLTT and the standard library.
The [source hashes](sources.sha256) matched the independent copies.
Concatenating the [four batches](batches.tsv) in order recovers
the 94 distinct paths in the [inventory](../2026_12_21_real_subsets_and_short_maps/current.txt).
The counts for Canonicity and Logrel-MLTT.agda agree with the
individual runs at the same revision.

One invocation with all 94 paths returned status 3 after 46 successes.
It exhausted the source byte budget while reading
Algebra/Morphism/Structures.agda in the standard library. Starting
again at the first root with 24, 24, 24 and 22 inputs per invocation
gave four exits of zero. Each invocation has the same default limits.
The largest peak RSS was 2,371,092,480 bytes.
