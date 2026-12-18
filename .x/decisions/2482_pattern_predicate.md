# Recovering a proof predicate from a pattern field

A constructor can store a function that consumes a proof of P k.
Identify its field by the fresh variables in the split and read P from
the generated with-function telescope. Require a datatype head that
agrees with the inferred goal. Keep its arguments opaque. A transparent
arrow wrapper must put its last parameter directly in domain position.

The split itself can refine a variable and reduce an alias to equality.
Using the resulting value would report equality where Agda still reports
the alias. The pre-split predicate keeps that case withheld.

Agda 2.8.0 with double checking and the native checker accept the fixed
predicate and reject both the changed index and the late refinement.
All 108 metaprogram cases and the reflection differential pass.
Numeric.Nat.Sqrt advances from line 26 to its last clause at line 42.

See the [control measurements](../bench/history/2026_12_18_pattern_predicate/README.md).
