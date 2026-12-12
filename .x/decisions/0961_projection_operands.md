# Let a later operand determine a projection's record

[Overloaded projection resolution](0493_overloaded_projections.md) needs
a known principal record type. Standard-library v2.4 passes a bare field
to `cong head eq` and `iterate tail as n`. The proof and stream supply
the missing type. Refusing the name before checking them rejected both
Codata.Guarded.Stream.Relation.Binary.Pointwise and its client Properties.

Use the existing operand planner. In a dependent application, carry a
typed placeholder for the overloaded field and require its checked value
to agree with that placeholder. In an independent application, let other
operands refine an unknown function domain before resolving the field.
Keep local shadowing and candidate selection at the original scope.
No deferred value can escape the application unchecked.

Agda 2.8.0 double-checked Stream.Properties with its imports. All four
agx evaluators checked Pointwise (84 definitions) and Properties (106).
On eight reduced cases, both checkers accept both record choices, a
dependent result and a shadowing local. Both reject a non-record argument,
an unknown record, an incompatible qualified field and a conflicting
equality. An unresolved principal type still fails after this application.
Postponing a projection across declarations remains open.

[Paired measurements](../bench/history/2026_12_13_projection_operands/README.md)
cover the common stream dependency.
