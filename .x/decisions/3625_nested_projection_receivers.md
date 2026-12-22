# Preserve operands under nested projections

The [opened field check](3624_opened_field_receivers.md) required
a bare receiver. A record can also come from applying a variable
or projecting another field. Align each projection with its checked
field name and number of arguments back to the same rigid variable.
Keep the arguments of the receiver and of the final projection as
written. If reduction unfolded an alias, reconstruct a receiver
only when the entire remaining spine consists of projections.

Group these operations with the projection queries in
Reflection_definitions to keep the check and its new cases together.
Agda 2.8.0 with double checking and all four release modes agree on
nine probes. They distinguish addition from its literal result inside
the receiver and after it, including through two projections, and
observe the projection through an alias. All probes previously stopped
on withheld syntax.

The pinned Propositional root checks 236 definitions. The parametrised
suite still stops at 52:13. Can it inspect the trailing operands
independently when an alias also applies the receiver? No file is
credited.

See the [control measurements](../bench/history/2026_12_23_nested_projection_receivers/README.md).
