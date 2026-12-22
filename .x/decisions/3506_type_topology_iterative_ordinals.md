# 3506. Check iterative ordinals and their importers

The [iterative ordinal changes](3505_iterative_ordinal_calls.md)
at `f1c168659` let Iterative.Ordinals and three importers
finish under the standard limits. Check each root against
the same Agda source. Iterative.index has no declarations
of its own and checks the imports together.

Do the remaining ordinal constructions spend their budget
in the same comparisons? See the
[measurements](../bench/history/2026_12_22_type_topology_iterative_ordinals/README.md).
