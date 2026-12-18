# Quantities in record methods

Under safe mode, erasure and warning errors, Agda 2.8.0 and release B
accept a record method taking `(@0 Nat → Nat)` and applying it to a
natural field. Both reject applying it to itself. The warning tests
cover the nested quantity and an unresolved pattern. Both suites
passed (six and five cases). Data.Vec.Interface now reaches a separate
failure inferring the function type of a motive at line 20. No count changes.

[Alternating runs](controls.tsv) on Foundations/Equiv/Fibrewise.agda
used the release checker with the src root, one job, compact diagnostics
and reference mode. A (4c226a0a0) and B each reported 34 definitions
and averaged 0.710 seconds user CPU at 0.01 second resolution. Peak
resident sizes were 71,647,232 and 71,581,696 bytes. Other checks ran
concurrently.
