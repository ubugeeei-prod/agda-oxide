# Check record values at the field quantity

A record field can be erased even though its constructor and adjacent
fields are available at runtime. Check the supplied field value in
the quantity of the corresponding constructor binder. Use the same
scope for written and module-supplied values and restore it before
checking the following field. Keep irrelevance and erasure separate.

Agda 2.8 accepts projecting an erased argument into an erased field.
It rejects using the same projection in the next runtime field,
leaving a hole or supplying the wrong type. The tests cover all four
outcomes. Equality's `Equivalence/Erased` previously failed at 620:18
and now checks all 1,675 definitions in each of the four modes.

See the [control measurements](../bench/history/2026_12_21_erased_record_field_values/README.md).
