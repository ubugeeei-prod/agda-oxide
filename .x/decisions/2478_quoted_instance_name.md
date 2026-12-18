# Quoting a named instance with numeric fields

An instance argument can have a recorded name even if evaluating it
exposes a record containing numbers. Before reading back a solution,
use the stored definition when the context arity matches and conversion
confirms the value. Leave the existing rejection of ambiguous numeral
syntax in place for solutions without a usable name.

A reduced macro observes the instance under its own name in Agda 2.8.0
and the native checker. Both reject a different name. The 104 macro
tests and the differential pass. The agda-prelude scan retains all 121
previous successes and adds three modules.

See the [control measurements](../bench/history/2026_12_18_quoted_instance_name/README.md).
