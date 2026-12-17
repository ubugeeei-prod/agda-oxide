# Instance search at matching path endpoints

The [additional roots](additions.txt) raise the cumulative lower bound from
[974](../2026_12_17_cubical_coproduct/checked.txt) to [975 of 1,257](checked.txt)
(77.57%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

See [decision 2355](../../../decisions/2355_endpoint_instances.md) for
the scheduling change. Prelims exhausted the module budget on ce0c1447d
(pc4) and checked all 75 definitions with the change (pm2).

[Step thresholds](steps.tsv) are the minimum passing budgets by binary
search on the tree in instances_test.ml with a matching endpoint. Each
one-step-short run reported resource exhaustion. At depth 12 the cost
fell from 774,658 to 4,953 steps in all four modes.

[Controls](controls.tsv) used ABBA order with identical output. Mean
retired instructions changed by −0.18% for Coproduct and +0.13% for
GroupPath. Mean peak RSS changed by less than 0.1% on both. Mean elapsed
time moved by −11.94% and +5.03% respectively while other checks ran on
the same machine. These timings do not establish a general speedup.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
