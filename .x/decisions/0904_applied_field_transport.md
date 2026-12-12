# Project transport through an applied field type

At `d895efd9`, `Categories.Constructions.Slice.Base` stopped at
264:22. Transport of a slice morphism should compute when observed
at its underlying morphism. The type of this field applies a hom
family to two objects. The inverse at 274:22 also projects through
the dependent second component of an isomorphism.

Extend [record transport](0869_projected_transport.md) with the
checked type and level of an application or projection independent
of the record argument. Evaluate both in the parameter environment
at the fresh interval variable. For a second projection, open the
outer field type with a fresh record and require that neither the
final domain nor its level mentions that record. This leaves genuine
dependencies on an unknown filler neutral. Retain the original face,
project the base in order and use the existing transport primitive.
Both records must pass the full spine, eta, visibility, relevance and
projection checks. Longer projection chains remain outside this rule.

Finding a fresh interval variable repeatedly traversed identical
closures. After 256 visits within a single rigid bound calculation,
remember completed subtrees by identity in 256 slots. The running
maximum cannot decrease. A hit therefore contributes no new level.
A collision only replaces the entry after a full visit. Each visit
still pays a step and checks depth. A shared binary tree of depth
20 followed by a larger variable fits a 4096-step control.

The safe selection proof in `eval.agda` now covers the independent
entry and its projection identity. Agda 2.8.0 with double checking
and agx check the proof. Both accept direct and nested examples with
two levels and reject dropping either transport and using the wrong
dependent index. All four evaluators check the 126 definitions of
the pinned Slice.Base with the default budget. Upstream accepts the
same root under its library flags. Slice, Slice.Properties,
Slice.Functor and SubObject reach Equiv.Properties at 195:74.
See the [paired checks](../bench/history/2026_12_13_applied_field_transport/README.md).
