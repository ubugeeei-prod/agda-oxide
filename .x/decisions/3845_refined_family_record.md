# Pass the same refined record to a type family

In Graded Type Theory a split fixes the strictness field of the
assumptions record. The natural-number relation takes that same record
as an argument. Reconstructing it one field at a time can fail on a
later projection that depends on strictness.

Use the inverse's record slot for the identical constructor value in a
definition spine, as for a nested metavariable. The refined read is
still restricted to a fixed refinement, a definition result and a
context outside face restrictions. No additional projections enter the
inverse. A separately allocated record must still be read field by field.

The direct family case previously raised `Exit`. The regression checks
the resulting binder and rejects a copied record, a changed dependent
field and independent reads outside the inverse. All 61 rename cases,
464 unification cases and 9,602 tests under `./x check` passed.

See the [control measurements](../bench/history/2026_12_24_refined_family_record/README.md).
