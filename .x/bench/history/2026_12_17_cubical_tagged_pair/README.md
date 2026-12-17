# Recovering a tagged pair in sphere cohomology

The [additional roots](additions.txt) raise the cumulative lower bound from
[975](../2026_12_17_cubical_endpoint_instances/checked.txt) to [976 of 1,257](checked.txt)
(77.65%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

[Decision 2356](../../../decisions/2356_tagged_pair.md) describes
the projection inverse. The Sn module checked 90 definitions after
leaving an unresolved motive at line 97 on 985601ef5.

[Controls](controls.tsv) used ABBA order with identical output on
985601ef5 (pm2) and the new solver (sn1). For Prelims, mean elapsed
time moved −5.49%, peak RSS +0.23% and retired instructions −0.18%.
For GroupPath, mean elapsed time was unchanged and both peak RSS
and retired instruction deltas stayed below 0.01%. Concurrent work
makes the elapsed times noisy.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
