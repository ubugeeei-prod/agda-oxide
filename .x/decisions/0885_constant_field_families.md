# Project transport through a constant field family

At `07bd2078`, `Cubical.Structures.Product` stopped at 49:63.
The second projection of the transported product stayed neutral.
The declaration of Σ makes its second field depend on its first,
but this application supplies a family that ignores its argument.

Extend [projected transport](0869_projected_transport.md) to record
the position of a type parameter applied to an earlier projection.
When projecting, inspect the parameter telescope. For a function
parameter require a lambda whose body ignores its argument and a
codomain whose universe is independent of that argument. The field
can then move at its own level with the original extent. The same
record, projection and visibility checks apply as for a direct
parameter. Genuinely dependent fields still need a filler and stay
neutral.

In the face model, `ProjectedTransport.ConstantFamily.omit-filler`
shows that an arbitrary first-field filler gives the same transport
for a constant second family. Agda 2.8.0 with double checking and
agx check the specification. The source tests cover differing levels,
a varying line, a symbolic extent and two invalid claims that drop
transport. All four evaluators agree with upstream.

The pinned and corrected copies of Structures.Product check all five
definitions in all four evaluators. Structures.Transfer advances
to a separate match at 26:20. See the
[paired checks](../bench/history/2026_12_13_constant_field_families/README.md).
