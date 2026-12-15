# Separate interval normal forms and assignments from unification

Move interval normal forms, face assignments, rigid clause inclusion,
and interval syntax inspection into one module with the same Term and Eval
dependencies. Conversion keeps the recursive interval comparison and its
generic fallback. The existing Unify paths still expose the same operations
and types for current callers.

Pinned native verification exercised normal forms, sparse and dense
assignments, exhausted budgets, and the complete focused conversion
suite. All 252 named cases matched. Interleaved measurements preserved
the checksums, fuel charges and allocations of the three extracted
operations. The colocated Agda specification records properties of
interval values and normal forms.

[Measurements](../bench/history/2026_12_15_unify_interval/README.md)
