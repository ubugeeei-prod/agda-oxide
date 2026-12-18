# Counting generated parameters before a split

A with-clause can add constructor fields and pattern aliases to its
context. Those slots are absent from the generated function signature.
If walking to the full context depth yields no head, require the exposed
parameters to cover a contiguous prefix exactly once. Use that prefix
length to read the fixed head and keep the argument list opaque.

Agda 2.8.0 with double checking and the native checker accept the
equality goal and reject both a wrong head and a changed endpoint.
All 109 metaprogram cases and the reflection differential pass.
Numeric.Nat.Prime advances from less-inv to cmp-leq at line 92.

See the [control measurements](../bench/history/2026_12_18_with_pattern_slots/README.md).
