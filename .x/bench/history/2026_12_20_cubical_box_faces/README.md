# Transport higher inductive boxes along a boundary face

The [change](../../../decisions/2853_box_faces.md) checks both orientations of a literal transport
face in the hub example. Agda 2.8.0 and all four release modes
agree on both successes and both failures with a changed value or
extent. All 741 focused cases passed. On Cubical commit
f92da774dd687f717fd0db4e095768e1b73c7a8f, Join/Properties retains
120 definitions in all four modes. No package entry added.

[Alternating controls](controls.tsv) checked 86 definitions in
Cubical/HITs/S1/Base.agda with pinned OxCaml, release, reference
mode, compact diagnostics and one job. Mean user CPU rose from
2.465 seconds on 8f48b5a5a to 2.505 on B. Maximum RSS rose from
306970624 to 307642368 bytes. Other checks ran concurrently.
