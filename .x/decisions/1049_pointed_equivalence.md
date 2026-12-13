# Preserve path and field structure in pointed equivalences

In Homotopy.Loopspace the argument of a loop map can still have
an unknown type when an inner path uses it at the bound interval
variable. Inferring an ordinary function for that argument loses
the path endpoints.

When checking a path lambda, use the existing direct interval
argument check to wait for an unknown local applied to the point.
On retry, check the original lambda and both endpoints. This
also covers paths whose family is a type other than a sort.

For the iteration of the equivalence, a zero branch returns the
whole pair. The successor branch defines its nested projections.
Lower a chain with no intervening patterns into the same dotted
sequence used by the copattern lambda. Resolve each field with
the original scope checks and retain arguments of the final field.
Leave chains with intermediate binders unsupported.

[Tests and timings](../bench/history/2026_12_13_pointed_equivalence/README.md)
cover both steps. Homogeneous composition at a path type remains
open as described in [decision 0608](0608_homogeneous_composition.md).
