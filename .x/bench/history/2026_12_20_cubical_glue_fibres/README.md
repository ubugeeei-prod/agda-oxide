# Extend adjacent Glue transports on a common coordinate

The [extension](../../../decisions/2852_glue_fibres.md) preserves zero and one through two nested
Glue transports on Nat and rejects a swapped result. Agda 2.8.0
and the four release modes agree on those three examples and on
the six partial universe transport controls. The focused suites
passed 741 named cases. No new package entry.

[Fresh alternating runs](controls.tsv) checked 86 definitions of
Cubical/HITs/S1/Base.agda at f92da774dd687f717fd0db4e095768e1b73c7a8f,
using pinned OxCaml, release, one job, reference mode and compact
diagnostics. Mean user CPU rose from 2.510 seconds on 0d1976fa1
to 2.605 seconds on B. Peak RSS fell from 308969472 to 307724288
bytes. Other jobs ran concurrently. PinSn at the default budget
stopped on the same line with 1952612352 bytes peak RSS.
