# Admit anonymous definitions in a record prefix

Cubical.Algebra.CommAlgebra.Base opens the parameterized CommRingStr
module and supplies its receiver with an anonymous instance before the
fields of CommAlgebraStr. Agda 2.8.0 accepts this. We rejected the
signature because the following definition had an underscore head.

Accept a single underscore token alongside an identifier in the existing
simple definition check. Keep the restrictions on patterns, rewrites
and local declarations. The ordinary declaration checker still checks
the body, registers the instance and checks each dependent field.

The reduced Class example failed before the change. Agda and all four
evaluators now agree on a signed and an inferred anonymous instance,
an ordinary anonymous definition, a missing body, a mismatched name
and an ill-typed body. The adjoining Agda example constructs a fixed
point record from evidence about the explicit action. All four modes
and Agda with double checking accepted the specification.

[Timing controls](../bench/history/2026_12_16_record_prefix_instances/README.md)
cover named instances and public openings. This does not generalize
the prefix to arbitrary pattern matching definitions.
