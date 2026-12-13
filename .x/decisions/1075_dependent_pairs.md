# Infer projected families and transport dependent pairs

Cubical.Categories.Instances.Discrete needs a family argument of
a field of a non-eta category. On a rigid receiver, the applications
after that projection can determine the scope of a metavariable.
Require the exact relevant field of a defined record, an unsealed
head and a fully applied telescope of relevant arguments ending in
a universe. Keep the non-eta case disabled during rewriting. Never
reconstruct a record from its projections.

Instances.TotalCategory.Base needs the second component of a
transported dependent pair. Mark the dependency while checking the
record. Require the first field to be a direct parameter and the
second to apply a family parameter to exactly the first projection.
Capture the first field's universe in the parameter context.

At empty extent transport the second field at its own universe.
At point i, apply its family to the first field transported along
j ↦ A (i ∧ j) at extent ~ i. Close the lines before capturing
the base, which can mention later variables. Use the existing bounded
readback table separately on each line. Rebuilding the same subterms
without sharing exceeds the default budget. Keep the earlier rule for
constant families and leave dependent transport at other extents open.

See the [source checks and comparison](../bench/history/2026_12_13_dependent_pairs/README.md).
