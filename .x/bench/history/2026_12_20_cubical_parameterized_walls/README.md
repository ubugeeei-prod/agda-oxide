# Transport boxes of parameterized higher inductive types

On d8aa43cbb with the [box rule](../../../decisions/2836_parameterized_walls.md), Agda 2.8.0 and all four
release modes agree on the six-definition hub example and its two
invalid variants. All modes check 120 definitions in
Cubical/HITs/Join/Properties.agda at upstream f92da774dd687f717fd0db4e095768e1b73c7a8f.
PinSn and ZCohomologyOld.Properties still fail at 271 and 206.
Coverage is unchanged.

[Fresh reference runs](controls.tsv) on the Apple M5 Pro with the pinned
compiler checked 163 definitions each under the default step limit.
Mean user time increased from 2.400 seconds (A) to 2.530 (B) including
a slow third run. Peak RSS was 311525376 and 311508992 bytes.

    ag2o check --jobs 1 --diagnostics compact --eval-mode reference --include . Cubical/HITs/Truncation/Properties.agda
