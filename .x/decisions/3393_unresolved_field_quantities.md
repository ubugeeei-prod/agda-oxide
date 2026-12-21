# Keep constructor quantities when parameters are unresolved

A local helper can use its argument before its caller fixes that
argument's type. In an inferred solution this leaves a constructor
without the expected parameter values. The previous fallback checked
all fields as runtime uses, including an erased field containing the
outer function.

Read quantities from the constructor's declared telescope, skipping
the parameter prefix and pairing fields in declaration order. No
parameter values are invented. Check every runtime field conservatively
and retain that fallback if the telescope runs out. Charge each step.

The reduced example passes Agda 2.8 with the function in the erased
field. Both checkers reject its use in the next runtime field.
Equality's `Erased/Level-2` advances from 110:7 to a blocked function
application at 237:18. This path remains uncounted.

See the [control measurements](../bench/history/2026_12_21_unresolved_field_quantities/README.md).
