# Open a module by joining its names

Opening a module looked up and inserted each of its names, in the scope and
again in the exports. A chain of `open import … public` repeats that for every
name below it, and most files begin by opening a few large modules.

The maps are now joined in one pass (`Map.union`), which visits a small map
against a large one, and takes the other whole when one is empty. Blelloch,
Ferizovic and Sun, "Just Join for Parallel Ordered Sets" (SPAA 2016), show
that joining is optimal, O(m log(n/m + 1)) for sizes m ≤ n.

Only names that both sides have need Agda's rules for overloads. They are
combined afterwards in increasing order, in the scope before the exports, so
that ambiguous operators are recorded in the same order as before. The operator
index is extended in increasing order too, which keeps the order of candidates.
If the exports have an incompatible name, the names are brought in one by one
as before, so the state at the error is the same.

A randomized test compares the joined scope with adding the names one by one.
[Measurements](../bench/history/2026_12_23_joined_names/README.md).
