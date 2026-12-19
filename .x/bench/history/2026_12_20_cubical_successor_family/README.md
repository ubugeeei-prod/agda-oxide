# Infer the universe of a transported family

The [new file](additions.txt) raises cumulative upstream Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f from
[1,040](../2026_12_20_cubical_path_constructor_fields/checked.txt) to
[1,041 of 1,257](checked.txt) (82.82%). Earlier entries retain their
original evidence. The pinned inventory is unchanged.

The [successor rule](../../../decisions/2840_successor_family.md) on b3721afd7 checked 60 definitions in
[all four modes](integration.tsv). Each ran in a fresh release process
on the Apple M5 Pro using pinned OxCaml and 100 million steps per module.
Agda 2.8.0 accepted the [same source](sources.sha256) in a separate
export with `--no-default-libraries -i .`. It agreed with all four
modes on fixed and polymorphic levels, a conflicting level and an
underdetermined level.

    ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include . FILE

[Fresh reference runs](controls.tsv) checked 59 definitions of
Cubical/Relation/Binary/Properties.agda. The earlier constructor build
on 316ad2704 (A) averaged 0.378 user seconds with 87638016 bytes peak RSS.
B averaged 0.370 seconds with 87392256 bytes and includes the independent
pattern change in 0a986c2d5. Structures.Pointed retained all 12 definitions.
