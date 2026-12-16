# Reuse the spine when resuming a function

[Decision 2305](../../../decisions/2305_resumed_spines.md) allows
[two more roots](additions.txt) from Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f to finish under the default
100 million steps per module. The lower bound across builds rises from
[866](../2026_12_16_homotopy_group/checked.txt) to [868 of 1,257](checked.txt)
(69.05%). Agda 2.8.0 accepted the [same inputs](sources.sha256) with
`--no-default-libraries` in a separate archive. Ring.Properties checks 194
definitions. Ring imports checked modules and introduces no definitions.

The [eight fresh runs](integration.tsv) used the pinned release compiler on
an Apple M5 Pro. From the Cubical checkout run
`ag2o check --jobs 1 --include . --diagnostics compact --eval-mode MODE FILE`.
Ring.BigOps still runs out of steps in Ring.Properties at line 320 when
it imports the file through a different graph.

## Equal-output comparison

The [alternating samples](runs.tsv) compare ec44e6d88 (resume0) with
the same tree plus the evaluator change (resume3). Both use reference
evaluation. For Ring.Properties only, add `--max-steps 150000000` to
both commands so the baseline can complete. GroupPath is
`Cubical/Algebra/Group/GroupPath.agda` at the default limit. Standard
output matched byte for byte in each group.

On Ring.Properties mean retired instructions fell 2.90%, user CPU fell
4.55%, and peak RSS rose 9.33%. The baseline ran in 51.28 then 24.48
seconds. Both candidate wall times lie inside this range. On GroupPath
mean instructions rose 1.42%, user CPU rose 25.35% and peak RSS fell
4.23%. Concurrent work varied substantially on this host.

In [four further pairs](repeat.tsv) the GroupPath mean wall time rose
0.66%, user CPU rose 2.87%, peak RSS fell 3.07% and instructions rose
1.22%. The instruction increase was consistent. The timing results do
not establish a general speedup.
