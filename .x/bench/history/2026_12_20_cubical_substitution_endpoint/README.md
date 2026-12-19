# Wait for a substitution endpoint before reflecting a path

The [new file](additions.txt) raises cumulative upstream Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f from
[1,041](../2026_12_20_cubical_successor_family/checked.txt) to
[1,042 of 1,257](checked.txt) (82.90%). Previous entries retain
their original evidence. The pinned inventory is unchanged.

The [operand change](../../../decisions/2848_substitution_endpoint.md) on 8daa7682b checked all 84 definitions
in [four fresh release processes](integration.tsv) with pinned OxCaml
on Apple M5 Pro and 100 million steps per module. Agda 2.8.0
accepted the [same source](sources.sha256) in a separate export
using `--no-default-libraries -i .`.

    ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include . FILE

[Reference controls](controls.tsv) checked 74 definitions in
Cubical/HITs/SetTruncation/Properties.agda. The earlier build on
f2f3e66eb (A) averaged 1.210 user seconds with 87,539,712 bytes
peak RSS. B averaged 1.173 seconds with 87,146,496 bytes peak RSS.
The builds include intervening elaboration changes and ran alongside
other checks. Treat the difference as descriptive.
