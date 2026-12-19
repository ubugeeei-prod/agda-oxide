# Retain uniform walls in universe transport

The [uniform wall rule](../../../decisions/2830_uniform_universe.md) checks both the constant circle
system (seven definitions) and a varying side given by a path in
Set (eight). Both failed at the first endpoint on 821ef8f14. Agda
2.8.0 and all four release modes accept both and reject reversing
the uniform literal in the varying example. PinSn still fails at
271 and BrunerieExperiments at 328. No ledger change.

The [control](controls.tsv) checked 86 definitions of upstream
f92da774d Cubical/HITs/S1/Base.agda in eight fresh single-job
reference runs. Mean user time increased from 2.4475 seconds
on 821ef8f14 (A) to 2.5700 with this rule (B), including a slow
first B run. Peak RSS fell from 322895872 to 300072960 bytes.
Concurrent work makes the timing noisy.
