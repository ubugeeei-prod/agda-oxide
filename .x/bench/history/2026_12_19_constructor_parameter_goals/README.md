# Restricted reduction in a constructor field

[Eight fresh reference processes](controls.tsv) checked 38 definitions
each in Numeric.Rational.Properties on one worker. A at `dc3f7e489`
and B with [field goal recovery](../../../decisions/2706_constructor_parameter_goals.md) averaged 4.045 and 4.010 seconds
of user CPU with peak RSS of 104,316,928 and 104,169,472 bytes.
Other checks ran concurrently.

Quotation (30), metaprograms (135), instances (150), elaboration (151)
and both differential tests passed. The erased example in
Structures.n-Type passes. The next proof at line 350 blocks coverage.
