# Check projected path endpoints inside with-branches

In Codata.Conat.Bounded the proof of equality observes both conaturals
and matches the observations. Comparing the resulting field function
at a generic endpoint gets stuck on the neutral observations. A branch
that knows both observations can compare its result to the projected
endpoint directly.

For one path dimension immediately before the projection and one
variable-only parent with a with-expression, pass the two projected
endpoints to clause compilation. The parent pattern telescope preserves
the original interval slot. With-abstraction already checks that both
abstracted endpoints instantiate back to their originals, renumbers the
interval slot and checks both faces of each branch. Do not postpone this
helper across the enclosing record check. Only record the field as
checked after its helper succeeds.

Keep the existing checks for other fields, multiple dimensions and
constructor patterns in the parent. The constructor telescope still
advances over every field. Termination and guardedness still check the
compiled group. Generalizing to constructor patterns would need to
track interval slots through earlier field splits.

See the [tests and measurements](../bench/history/2026_12_13_conatural_bounds/README.md).
