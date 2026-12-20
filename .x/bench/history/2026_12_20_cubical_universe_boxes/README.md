# Eliminate boxes in a partial universe

The [box rules](../../../decisions/2854_universe_boxes.md) agree with Agda 2.8.0 in all four release
modes on four examples and four changed endpoints. The examples
exercise elimination, transport at zero, transport on a variable
and returning through Glue at zero. Lint and 743 focused native
cases passed. KleinBottle.Properties still stops at line 205 and
PinSn at 271. No new package credit.

[Alternating controls](controls.tsv) checked 86 definitions in
Cubical/HITs/S1/Base.agda at f92da774dd687f717fd0db4e095768e1b73c7a8f
on pinned OxCaml in release reference mode with one job and compact
diagnostics. Mean user CPU rose from 2.490 seconds on ec8c7945d to
2.510 on B. Peak RSS rose from 306823168 to 308543488 bytes.
Builds and other checks ran concurrently.
