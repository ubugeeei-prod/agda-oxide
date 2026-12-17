# Reflecting paths under binary transport and congruence

The [additional roots](additions.txt) raise the cumulative lower bound from
[982](../2026_12_17_cubical_path_instances/checked.txt) to [984 of 1,257](checked.txt)
(78.28%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

[Decision 2370](../../../decisions/2370_path_macro_images.md) describes
the change. Both roots passed on the working tree based on 18a8a46b8
before integration of the concurrent interval endpoint change.

[Process controls](controls.tsv) use fresh release processes in ABBA
order, before (red18x) and after (ord18y), on that same baseline.
Output matched on both. On HITs.Torus.Base the two-run means changed
by −22.42% wall, +2.93% user, −2.27% peak RSS and −0.48% instructions.
On Tactics.CommRingSolver they changed by −18.47%, +1.31%, +4.01% and
+0.08%, respectively. The machine was shared with builds and other
checks. Both user means rose and elapsed time varied with load.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
