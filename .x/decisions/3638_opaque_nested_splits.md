# Compile nested record splits inside the opaque body

The [local lambda check](3637_opaque_record_patterns.md) still let
a split on a field of a pair enter the enclosing clause's retry
queue. The inner clause then lost the unfolding permission of its
own block. A reduced nested pair reproduces this on 0ebc0d691.

Use the same final attempt as a postponed definition when checking
these pattern lambdas. Restore the outer queue on every exit. The
normal deferral for unrelated local types and equations still applies.

Agda 2.8.0 with double checking and all four release modes agreed on
14 probes. Five valid uses passed. Nine invalid ones failed, including
wrong equalities, inaccessible definitions, open goals and recursion
without a decrease. Both tactic roots still check in reference mode.
The Equality structure identity application now checks 1,087 definitions
in all four modes. Can any other split escape its unfolding scope?

The workspace check passed 8,821 tests and 476 specifications.
Substitution used 4.2% and 4.5% more user CPU with mean instruction
counts within 0.2%. Function-universe used 1.1% less CPU and then
0.9% more. The timings include concurrent work.

See the [control measurements](../bench/history/2026_12_23_opaque_nested_splits/README.md).
