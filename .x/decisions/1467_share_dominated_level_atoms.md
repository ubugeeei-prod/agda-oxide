# 1467 Share dominated universe level atoms

Keep an existing maximum's list when inserting an atom already covered by
an equal or higher offset. If an insertion grows or updates the list, copy
only changed list cells and keep the existing prefix entries. The
unchanged suffix, first atom representative, and order remain intact.

The evaluator walks the same comparisons in the same order and charges
the same steps. Each recursive call still consumes one list cell. The
evaluator test checks retained identity, offset replacement, and
comparison fuel. The Agda fixture checks representative equalities.

The [paired benchmark and CLI controls](../bench/history/2026_12_15_level_atom_sharing/README.md)
record the managed allocation savings and the small instruction increase on
`Algebra.Bundles`. The existing comparison work still scales quadratically
with the width of two overlapping lists.
