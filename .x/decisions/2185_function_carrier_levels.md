# Recover the levels of function carriers during instance trials

In Cubical Mini's accessibility recursor, a pointwise implication
instance fits the two function arguments. The trial knows their
types, yet it compared only the joins of the levels. Generalization
then discarded the waiting candidate. A different candidate using one
level for both endpoints could survive because its total level matched
immediately.

Remember the implicit carrier arguments whose universe is a fresh
level of this bound trial. Once comparing the result makes progress,
read the known sorts of bare variables, generalized carriers and
universes. Equate each level with its own sort before retrying the
trial's equations, even when the total level already matched. A
cumulative universe would require an inequality, so leave such trials
alone. Keep only a trial-local list bounded by the number of hidden
binders and charge one step per visit.

The trial rolls assignments back. Committing a chosen candidate still
creates typed obligations and searches for its instance premises.
The existing requirement that all new bound equations settle remains
in force. Merely retaining unfinished trials also retained the wrong
membership candidate in `Foundations/Notation/Membership.agda`.

The colocated `CarrierLevels` specification assumes correct sort
readback. It proves that a shared-level candidate requires equal
endpoint levels. Its two-element example shows that equality of joins
alone does not suffice. It does not prove the implementation.

[Verification and costs](../bench/history/2026_12_16_function_carrier_levels/README.md)
