# Extend a Glue fibre from a box over parameterized data

The [box rule](../../../decisions/2862_parameterized_fibre.md) accepts eight definitions with an
arbitrary equivalence and rejects the opposite point in the target
box. Agda 2.8.0 and the four release modes agree. All four modes
previously rejected the positive case. No ledger change.

[Alternating controls](controls.tsv) checked the same 34 definitions of
Cubical/HITs/KleinBottle/Properties.agda at
f92da774dd687f717fd0db4e095768e1b73c7a8f. The release builds used
pinned OxCaml, reference mode, one job and compact diagnostics.
A was built before the independent termination change ffdb3334c,
which B includes. Mean user time was 2.2475 seconds on A and
2.2325 on B. Peak RSS was 318750720 and 318636032 bytes. Other
checks ran concurrently. These figures do not isolate a speedup.
