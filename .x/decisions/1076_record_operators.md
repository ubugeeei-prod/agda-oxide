# Match parenthesized names in definitions between fields

In Cubical.Categories.Adjoint, a record defines two postfix
operators between fields. The head of each defining clause is the
parenthesized name from the preceding signature. Compare that name
directly. Check every argument with the existing variable-pattern
rule, including inside hidden binders. Keep the one-clause and
no-local-declarations restrictions.

Agda 2.8.0 with double checking and agx agree on a record whose
later field uses the operator. Both reject a different name and
a constructor pattern under braces. The original module checks
101 definitions with agx. See the [comparison](../bench/history/2026_12_13_record_operators/README.md).
