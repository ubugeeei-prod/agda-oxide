# Invert an independent parameter beside a repeated pair

In agda-unimath, transport along an application leaves an equation
of the form `?B Γ (a , x) = A`. Agda 2.8.0 accepts the original
module with `--double-check`. Writing the constant family explicitly
also let agx at 68cc7ec9 check the 73 definitions. Giving only the
source or target type did not.

Reuse the postponed family rule for an eta record of variables when
the result is a bare parameter. Remove every field variable from
the inverse. The remaining arguments must supply the result uniquely.
Reject repeated and out-of-scope parameters, both fields and frozen
metas. The original file now checks without annotations. More general
non-pattern inversions remain open.

Repeat the [equal-output control](../bench/history/2026_12_13_dependent_fibers/README.md#equal-output-control)
against 68cc7ec9. Across [eight alternating pairs](../bench/history/2026_12_13_dependent_fibers/family.csv)
median wall time was 0.900 and 0.895 seconds, user time 0.860 and
0.850 seconds, peak RSS 131,997,696 and 132,005,888 bytes, and retired
instructions 7.6004 and 7.5997 billion. This is a compatibility change.
