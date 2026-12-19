# Keep named predicates in generalized parameter types

The [two roots](additions.txt) increase upstream Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f from
[1,034](../2026_12_20_cubical_univariate_lists/checked.txt) to
[1,036 of 1,257](checked.txt) (82.42%). Earlier entries retain their
original evidence. The pinned inventory is unchanged.

The [telescope change](../../../decisions/2824_generalized_pair_predicates.md) on aae715670 checks 230 and 26 definitions
in [fresh release processes](integration.tsv) on the Apple M5 Pro with
the pinned compiler and the default 100 million steps per module.
Agda 2.8.0 accepted the [same sources](sources.sha256) from a separate
export with `--no-default-libraries -i .`.

    ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include . FILE

The [reference control](controls.tsv) checked all 163 definitions of
Cubical/HITs/Truncation/Properties.agda. Mean user time was 2.455 s
on b25b39c6d (A) and 2.458 s with the change (B). Peak RSS was
321,470,464 and 320,503,808 bytes respectively.
