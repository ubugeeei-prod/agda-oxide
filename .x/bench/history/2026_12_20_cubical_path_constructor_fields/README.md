# Compare path constructors under blocked recursors

The [new file](additions.txt) raises cumulative upstream Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f from
[1,039](../2026_12_20_cubical_sphere_product/checked.txt) to
[1,040 of 1,257](checked.txt) (82.74%). Earlier entries retain their
original evidence. The pinned inventory is unchanged.

With the [constructor comparison](../../../decisions/2839_path_constructor_fields.md) on 316ad2704, fresh
release processes checked 22 definitions in [all four modes](integration.tsv)
on the Apple M5 Pro with pinned OxCaml and 100 million steps per module.
Agda 2.8.0 accepted the [identical file](sources.sha256) from a separate
export with `--no-default-libraries -i .`. It agreed with all modes on
the smaller example and two negative controls.

    ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include . FILE

[Reference controls](controls.tsv) checked 74 definitions in
Cubical/HITs/SetTruncation/Properties.agda. The baseline 54ca4073f (A)
used 0.368 seconds mean user time and 87998464 bytes peak RSS.
The comparison build (B) used 0.365 seconds and 87162880 bytes.
B also includes the independent decoded pattern change in 316ad2704.

A separate reference run on A checked 28 definitions in
Categories.Instances.Groups in 136.87 user seconds, though that import
exhausted its budget under Serre.LastMinuteLemmas.FinLemmas.
