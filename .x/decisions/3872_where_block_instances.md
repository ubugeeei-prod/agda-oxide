# Use the instances of a where block in its later definitions

A signature in an instance block of a where clause registered its instance only at
the end of the block, so a later definition of the same block could not use it. Agda
registers it with the signature. Do the same, and keep the instances of a let in
source order ([2700](2700_sequential_let_instances.md)).

An instance can then be a candidate in its own body. In
`Graded.Modify-box-cong-or-J.Configuration`, `ω-ok′ = with-ω` needs an argument that
unification reads off the type, and the search finds a function of `ω-ok′` itself.
The two agree once `ω-ok′` has its clause. Agda blocks that comparison on the
definition. We keep the instance that the search found with its obligation, and
compare it when the declaration ends. The solution comes from unification alone, so
the definition does not become recursive. An instance that uses itself still fails
the termination check.

Tests cover a sibling, a function of the instance itself, a comparison that fails
after the definition, a wrong sibling, no candidate, and an instance found by its own
search. Agda 2.8.0 agrees on each of the nine programs that we compared.

[Measurements](../bench/history/2026_12_25_where_block_instances/README.md).
