# Resolve a blocked index before postfix field selection

The [ABBA controls](postfix.tsv) add one equation retry
to the [qualified let build](../2026_12_21_qualified_record_let/README.md).
Explicit indices checked 236 definitions at 0.01 s mean user
time in both builds. Peak RSS moved from 26,279,936 to
26,247,168 bytes. Both rejected the mixed indices at 476:13,
taking 0.015 to 0.010 s with peak RSS of 26,247,168 to
26,214,400 bytes. [PerfectMaps](controls.tsv) checked 399
definitions. Mean user time moved from 1.315 to 1.320 s
and peak RSS from 149,979,136 to 150,487,040 bytes.

Agda 2.8.0 with double checking and the checker agreed on
21 examples including unresolved, ambiguous and mismatched
indices. The combined build passed lint and 2,561 native cases.
Definition.Typed.Decidable.Internal checked 3,850 definitions
in reference mode on the isolated candidate, taking 128.89 s
user time with peak RSS of 3,593,420,800 bytes at runtime
setting `OCAMLRUNPARAM=o=10`. This is an individual probe.
