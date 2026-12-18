# Use record targets for pattern lambdas after instance insertion

A law written as `λ i (x , q) → q i` can project a path from a
dependent pair. Checking the law before the record parameters were
known assigned an ordinary function type to the field.

Continue planning across an instance for a cubical record target with a
pattern lambda. For a surrounding binary application with such a builder
as its last argument, apply the first argument and resolve the blocked
index. Compare the result early only for an ordinary explicit input
whose value is absent from the instantiated result. Dependent applications
retain their argument. All operands and the instance still need checking.
Extending the record rule to arbitrary lambdas broke the pinned
`Foundations/Pi/Properties.agda` and was discarded.

The release elaboration suite passed. The direct and wrapped examples
agree with Agda 2.8.0 under `--double-check` on interval application
and reject a Boolean coordinate. All four modes check the 35 definitions
in `Functions/Fibration.agda`. The control spans intervening changes on
main and used 49,152 more bytes at peak.

See the [control measurements](../bench/history/2026_12_19_instance_pattern_laws/README.md).

The colocated `PatternLaw.computes` proves that applying the law to a
pair retains both the selected instance and the second component. It
uses a Boolean function to isolate computation. The cubical obligation
is checked separately by the executable tests. The `head_instances`
basename avoids the Agda keyword `instance` in the module name.
