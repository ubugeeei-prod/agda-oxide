# Compare singleton indices inside function type arguments

The [typed comparison](3605_singleton_neutrals_at_postulates.md)
can compare P x and P y when x and y inhabit an eta record of
proofs. It still failed on the same indices under a function type
inside a dependent pair. The telescope supplies a universe as the
domain of that parameter. Compare two Pi types there using the
existing type conversion, including its queue rollback on failure.
Use the same comparison for domains under matching binders.
Visibility, quantity and relevance checks stay in place.

Agda 2.8.0 double checked the three positive examples. It rejected
the controls with a relevant data field or with eta disabled.
The previous release rejected all six. All four evaluators now
agree with the oracle. The source tests exercise both negative
variants at every position. All 654 focused tests, 9,318 workspace
tests, 477 safe specifications and both Equality tactic roots passed.

The reference check of Squash still stops at 329:9. Its nested
pair also compares an inferred map with a projection. Which typed
argument can resolve that comparison? No package credit.

Mean user CPU fell 7.5% and 3.5% for Substitution and 0.9% and
5.9% for Function-universe. Instruction means varied by less than
0.1% across each pair.

See the [control measurements](../bench/history/2026_12_23_singleton_function_parameters/README.md).
