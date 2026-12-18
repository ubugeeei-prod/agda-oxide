# Constraining a proof passed through dependent application

Checking a partial constructor through dependent application can reveal
that its result family ignores the final proof. The applied datatype
then fixes indices needed to inspect that proof. Use the existing
independence check and retain the final application check.

Agda 2.8.0 and the native checker accept the reduced constructor
example and reject a successor at the wrong index. The 103 macro
tests and the differential pass. Numeric.Nat.Divide.Properties now
reaches quotation of a congruence on line 39.

See the [control measurements](../bench/history/2026_12_18_dependent_relation_goal/README.md).
