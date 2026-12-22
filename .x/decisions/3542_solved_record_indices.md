# Preserve record calls at solved indices of inverted proofs

Proof II in `Ordinals.ArithmeticReflection` inverts an equality.
Both indices are already solved but the two calls that construct the
records are hidden behind separate solutions. Inspect one solution per
side under the existing [local relation conditions](3541_mapped_local_records.md).
Require two completed unsealed calls yielding the same eta record
constructor, with no capture or rewriting. Preserve each original
application in its own position. The call heads can differ. Neither
field equality nor equality of the records is inferred by this step.

For the inverted proof the minimum reference budget fell from 31,855
to 19,623 steps. With 24,000 steps all four evaluators exhausted the
budget before the change and checked thirteen definitions afterward.
All rejected the other variable, in agreement with Agda 2.8.0. Keep
the direct witness test at 10,000 steps.

The release checker reached the default step limit on ArithmeticReflection
with 703,922,176 bytes maximum RSS. A diagnostic run had sampled repeated
argument dependence analysis after the local proofs. Which applications
make that analysis expensive? The package ledger stays unchanged.

See the [control measurements](../bench/history/2026_12_22_solved_record_indices/README.md).
