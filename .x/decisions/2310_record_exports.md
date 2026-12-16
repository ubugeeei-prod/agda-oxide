# Preserve projections when the record exports another field of the same name

In Cubical f92da774 `Algebra/Algebra/Base.agda`, IsAlgebra declares
`·IsMonoid` and publicly opens IsRing on a computed value. Both supply
a field of that name. Installing the body exports used to replace the
original projection. The checker then mistook a dotted clause for an
ordinary argument and reported a missing field at line 130.

Use the same compatible export and overlay operations as a public
opening when both scopes supply a name. Preserve unrelated entries and
the existing handling of modules. In a copattern the projection must
still be a field of the record being defined. Reading a field can admit
both candidates, so preferring the local field unconditionally would
accept ambiguous expressions.

The [regression](../../agda-oxide/semantics/elab/datatypes/records_levels_and_applied_fields_test.ml)
failed before this change. In a separate tiny record an ordinary read
was wrongly accepted. Agda 2.8.0 and all four evaluator modes now agree
on direct clauses, three ambiguous reads and two controls using hiding
and renaming. The original Algebra.Base checks 537 definitions in
reference mode. The 3,084 focused cases include the record eta generator.
See [measurements](../bench/history/2026_12_16_cubical_field_overloads/README.md).
