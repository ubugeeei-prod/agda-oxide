# Generalized size bounds

Release A (`55c6a3d57`) and B (the [bound change](../../../decisions/2580_generalized_size_bounds.md))
checked all 34 standard library files under Codata/Sized with identical
definition counts. The [alternating controls](controls.tsv) used pinned
Equality's Conat.agda with both manifest roots, reference mode, compact
diagnostics, one job and default limits.

All eight fresh processes reported 821 definitions. Mean user CPU rose
from 2.9425 to 2.9625 seconds. Peak resident size rose from 355,909,632
to 356,728,832 bytes. The samples overlap and other checks ran concurrently.
