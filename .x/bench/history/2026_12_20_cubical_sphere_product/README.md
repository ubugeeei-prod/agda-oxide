# Follow recursive captures across both copattern fields

The [sphere product](additions.txt) raises cumulative upstream Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f from
[1,038](../2026_12_20_cubical_path_motive/checked.txt) to
[1,039 of 1,257](checked.txt) (82.66%). Earlier entries retain their
original evidence. The pinned inventory is unchanged.

With the [recursive pair change](../../../decisions/2832_recursive_pair_captures.md) on f35ee6f7f,
fresh release processes checked 45 definitions in
[all four modes](integration.tsv) on the Apple M5 Pro with the
pinned compiler and default 100 million steps per module. Agda
2.8.0 accepted the [identical source](sources.sha256) from a separate
export with `--no-default-libraries -i .`. It also double-checked the
variance specification. All four modes checked those 48 definitions.

    ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include . FILE

[Eight reference controls](controls.tsv) checked 86 definitions of
Cubical/HITs/S1/Base.agda. Mean user time was 2.455 seconds on
f35ee6f7f (A) and 2.368 with this change (B). Peak RSS increased
from 298811392 to 302743552 bytes. The first A run overlapped
other checks.
