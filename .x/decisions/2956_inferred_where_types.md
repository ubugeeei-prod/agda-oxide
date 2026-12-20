# 2956. Keep completed calls in inferred local signatures

In `Rationals.Multiplication`, a local definition without a signature
expanded the fields of a proof during readback. The surrounding clause
then had to compare that expansion with the original call. Use the
existing let readback for deferred local signatures lifted over a
nonempty clause prefix in unique inference. Keep the guards for
Cubical paths, line reading, capture and scope.

A reduced case now fits 3,500 steps across all four modes. A wrong
index and an out-of-scope reference are rejected. At 100 steps the
valid case still reports a resource error. Lint and 1,400 native cases
passed. Which comparisons in `Rationals.Negation` line 213 exhaust
the budget for the dependent order and Dedekind proofs? See the
[measurements](../bench/history/2026_12_21_inferred_where_types/README.md).
