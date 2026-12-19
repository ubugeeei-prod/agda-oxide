# Reconstruct nested pairs under a unary constructor

The [nested pair rule](../../../decisions/2769_wrapped_nested_pairs.md)
solves the equation for the endpoint of the path in
Structures.FinSet:139. A local trace before and after showed that
the endpoint went from three projected arguments of an unsolved
metavariable to a constructor applied to the rebuilt pair. Instance
selection for the elimination method is still blocked at 139:36.
There is no package count change.

[ABBA ABBA](controls.tsv) ran Structures.FinOrd in fresh release
reference processes with one job and default limits. A is ee1430c3e
and B adds nested reconstruction. All eight runs agreed on 55
definitions. Mean user time was 8.263 and 8.143 seconds respectively.
Maximum peak RSS was 547,405,824 and 545,652,736 bytes. Local
compilation and focused tests overlapped some of the measurements.
