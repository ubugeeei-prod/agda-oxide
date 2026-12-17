# Deferring a recursive field

[Decision 2416](../../../decisions/2416_recursive_fields.md) explains
the change. Compare the release build of 828f12509 with the change
on top of 1e06e7e29. The intervening commits changed only documentation
and measurements. In a fresh process pass the ten [shift and choice
files](../2026_12_17_pigeon_shifts/additions.txt) in order five times
to `ag2o check --include .x/fixtures/git/type_topology/source --eval-mode reference --jobs 1 --diagnostics compact`
on Darwin arm64. All 50 output lines were identical across eight runs.

The [first batch](controls.tsv) included a 0.80 s candidate run versus
0.17 s for each baseline. In the [repeat](repeat.tsv) all four samples
took 0.17 s. Across both batches user CPU ranged from 0.13 to 0.14 s
in each build. Peak RSS increased from 34,422,784 to 34,521,088 bytes.
This comparison measures already accepted inputs only.

Of the 25 files outstanding before the shift and choice checks,
the original build exhausted resources on 15. The candidate checked
37 of all 40 files in InfinitePigeon in all four modes, retaining
every previous success. J-Examples, ProgramsWithoutSpecification and
index still exhausted resources. Agda 2.8.0 accepted all 40 with
double checking.
