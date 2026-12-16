# Recover the principal argument of a reexported field

BooleanRing.Base opens a structure on a module variable. Both it and the
target record expose isCommRing. The field in the source is reexported
through another record. When the module application consumed the record
variable, the copy lost its association with the outer structure. Agda
2.8.0 still accepts an explicit principal argument in this overload set.

Keep the association for a direct anonymous opening outside a record.
Require the final slot to be the supplied record, applied to exactly the
preceding module variables in order. Charge each argument inspected.
When overload resolution picks this copy, let the written principal fill
the final slot. Ordinary references retain the enclosing variable. The
regular erasure, projection option and application checks still run.

Two wider variants failed existing cases. An unrelated section parameter
must not create a second match for Equiv.sym. A named nested module in a
record must not compete with that record's own dinatural field. Retain
the original rules for those openings. Extending this to arbitrary
module aliases needs separate qualification and ambiguity tests.

The reduced cases check a different explicitly supplied value by
reflexivity and reject an extra module parameter, an omitted or invalid
receiver, a non-overloaded use and disabled projection-like inference.
See [package results](../bench/history/2026_12_17_reexported_fields/README.md)
for the original inputs and unchanged controls.
