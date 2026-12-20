# Reuse retained call comparisons inside one equation

The [change](../../../decisions/2885_retained_call_checks.md) extends the
[composition check](../2026_12_20_cubical_homology_fields/README.md)
through `finChainComplexMap→HomologyMapId`. Take the first 130 lines of
`Cubical/Algebra/ChainComplex/Homology.agda` in Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f and rename the last module
component to `HomologyIdentity`. Agda 2.8.0 accepted this prefix.

Release build 06abcd7ea exhausted the default budget in reference mode
after 25.25 user seconds at 1,431,486,464 bytes maximum RSS.
[All four modes](integration.tsv) now check 37 definitions. Runs used
one job, compact diagnostics, `--include .` and default limits. The
full file still exhausts the budget. No prefix enters the coverage list.

[Two ABBA sequences](controls.tsv) on KleinBottle.Properties in reference
mode compared 06abcd7ea (A) with this change (B). All checked the same
34 definitions. Mean user CPU was 3.663 and 3.550 seconds. Peak RSS rose
from 331,448,320 to 331,972,608 bytes. Concurrent checks and the slower
first sample limit the timing comparison. The native suites passed
1,392 named cases and `@lint`.
