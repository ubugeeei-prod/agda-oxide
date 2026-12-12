# Keep enclosing module arguments in postfix record inference

At `0f4954c2`, `Cubical.Categories.Constructions.Slice.Base` stopped
at 100:36. Inferring the record type of `a .S-ob` created fresh
metavariables for the enclosing category and object. The field type
only mentions the category through a projection, so the equations
could not recover the original arguments.

When a postfix field determines an unknown principal type, use the
same shared module slots as constructor inference. Instantiate the
record telescope in order. Each remaining parameter still gets a
typed metavariable, and the principal type still has to unify with
the resulting record type.

Agda 2.8.0 with double checking and all four agx evaluators accept a
safe record with module parameters `A` and `x : A` and a separate field
type parameter inferred from a natural number. All reject a result
of type `A` in place of a natural number, and an unconstrained field
type parameter. [Paired checks](../bench/history/2026_12_12_postfix_record_parameters/README.md)
cover the cost of reconstructing a record from a field.

Upstream Agda accepts the unchanged Slice.Base. The six roots that
failed at 100:36 now reach 157:54, where an implicit path in the
dependent pair equality is still unsolved. This adds no passing root.
