# Sealed signature sizes

The [signature and projection changes](../../../decisions/2582_sealed_signature_sizes.md)
restore the 716 definitions in Equality's M.agda in four fresh
reference, cached, native and projection runs. Release A (7265f84c7)
had failed at line 94. This restores an existing path in the
[inventory](../2026_12_19_equality_colist/current.txt).
All 65 recorded Equality paths checked in reference mode with B.

Release B also matched all 34 per-file definition counts for the
standard library's Codata/Sized files. The [alternating controls](controls.tsv)
used Equality's Conat.agda with both manifest roots, one job,
reference mode, compact diagnostics and the default limits.
Every process reported 821 definitions. Mean user CPU time was
3.0750 seconds for A and 3.0475 seconds for B. Maximum resident size
was 356,007,936 and 355,221,504 bytes respectively. Other checks
ran concurrently.
