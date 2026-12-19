# Resolve pattern family levels in the enclosing declaration

In Equality's `Magma-unfolded`, a postponed pattern lambda returns
a type in a known universe. The universe of the whole function
does not determine each lift level in its body. Comparing the
endpoints of the surrounding equality does.

When replaying a nested pattern family outside generalization,
leave its metavariables to the enclosing declaration as for a
flexible codomain. Check every branch and install the helper
before the enclosing conversion. Keep the final obligation checks.

Agda 2.8.0 with double checking and the regression agree on the
unfolding, a wrong level, a missing proof and an unconstrained
lift inside an ignored argument. The pinned More.Examples check
moves from line 40 to the blocked pattern domain at line 71.
No credit is recorded. The controls isolate the change on
`c9358c708`.

See the [control measurements](../bench/history/2026_12_20_pattern_family_levels/README.md).
