# Infer path endpoints before checking an induction motive

The [two roots](additions.txt) raise cumulative upstream Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f from
[1,036](../2026_12_20_cubical_em_properties/checked.txt) to
[1,038 of 1,257](checked.txt) (82.58%). Earlier entries retain their
original evidence. The pinned inventory is unchanged.

With the [motive change](../../../decisions/2826_path_motive.md) on f9d2542df, fresh release processes
checked 83 and 4 definitions in [all four modes](integration.tsv)
on the Apple M5 Pro using the pinned compiler and the default
100 million steps per module. Agda 2.8.0 accepted the
[identical sources](sources.sha256) from a separate export with
`--no-default-libraries -i .`.

    ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include . FILE

The [reference control](controls.tsv) checked all 163 definitions of
Cubical/HITs/Truncation/Properties.agda. Mean user time was 2.380 s
on f9d2542df (A) and 2.373 s with the change (B). Peak RSS was
319,455,232 and 319,848,448 bytes respectively.
