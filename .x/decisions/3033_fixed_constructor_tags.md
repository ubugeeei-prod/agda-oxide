# 3033. Retain free fields after matching a constructor tag

The four equality patterns after the
[adjacent index refinements](3024_adjacent_indices.md) determine
a strength tag in each product. A closed nullary constructor
cannot capture the pair. Permit this as well as a bound variable
in a fixed constructor's arguments. Keep the owner, projection,
eta, scope and witness checks intact.

Which argument of the following substitution remains blocked? See the
[measurements](../bench/history/2026_12_21_fixed_constructor_tags/README.md).
