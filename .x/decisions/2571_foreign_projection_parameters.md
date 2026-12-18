# Keep record parameters independent of a re-exporting section

A parameterless module can publicly export a record module unchanged.
Applying an unrelated section that re-exports it used to pass section
arguments to the field. For example, applying `Outer X` changed
`R.get` to a projection for `R X` even when the receiver was `R Y`.

For a direct field inside its own record module, compare the applied
section with the sections containing the record declaration. Leave
foreign fields unchanged. Keep the existing handling for copied fields,
aliases and records declared inside the applied section.

Agda 2.8.0 and the release build accept `R Y → Y` and reject `R Y → X`
for independent parameters. All 47 applied module cases and the module
differential suite pass. The three Equality transformers now check in
all four modes. Control mean user CPU changed from 1.3850 to 1.3575
seconds with equal peak RSS. Wall times varied under parallel load.

See the [control measurements](../bench/history/2026_12_19_foreign_projection_parameters/README.md).
