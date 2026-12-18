# Distinguish a level join from a shifted atom

The [open join check](2613_variadic_levels.md) also matched a single
level under successor. In the negative Neg example from the
generalization suite this deferred a trial that could already
rule out the monomorphic instance. CI reported an unsolved
constraint where Agda 2.8.0 reports no candidate.

Require two or more atoms before testing for an open member of
a join. A shifted level alone uses the existing generalization
rule. The negative test still requires the missing instance
diagnostic. The composition chain continues to use the later
premises to solve the result level. The [original package](../bench/history/2026_12_19_single_level_atoms/README.md)
also passes in all four evaluation modes.
