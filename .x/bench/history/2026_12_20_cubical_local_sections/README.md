# Restore local instances when replaying a section

The [scope fix](../../../decisions/2825_local_section_instances.md) on e2a1172ba restores 234 definitions in
Cubical/Algebra/CommAlgebra/Base.agda at upstream f92da774. The file
was [already counted](../2026_12_20_cubical_em_properties/checked.txt).
Agda 2.8.0 accepted the [identical export](sources.sha256) with
`--no-default-libraries -i .`. The [four fresh processes](integration.tsv)
used the pinned release build on the Apple M5 Pro and the default
100 million steps per module.

    ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include . FILE

The [reference control](controls.tsv) returned 163 definitions of
Cubical/HITs/Truncation/Properties.agda throughout. Mean user time
was 2.465 s on e2a1172ba (A) and 2.428 s with the change (B).
Peak RSS was 319,373,312 and 319,651,840 bytes respectively.
