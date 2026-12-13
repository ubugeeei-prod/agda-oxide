# Numeral instances in lambda domains

On upstream Cubical `f92da774`, Data.Nat.Mod now gets past the
lambda at line 34. Copy lines 1 through 74 to Quotient106.agda
and change the module name accordingly. Agda 2.8.0 with the library
flags and all four agx modes check the prefix, including
`isPropQuotRemℕ` (47 definitions). The complete file reaches a local
interval function at line 85. This partial check adds no module to
[the 382 successes](../2026_12_13_localization/README.md), which all
passed again in one three-worker run.

Follow the [matched procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
on Data.Nat.Order and Data.Nat.Order.Inductive. Each dev build
produced identical stdout with 189 and 84 definitions. Medians over
[eight pairs](pairs.csv) changed from 760 to 765 ms wall, 730 to
725 ms user and 101,343,232 to 101,187,584 bytes peak RSS between
91bc241d and [the candidate](../../../decisions/1018_lambda_instance.md).
The 5 ms wall increase is within the spread of the samples.
