# Keep earlier builders visible in a final record field

The last field of IsGradedRing applies RingEquiv to a ring built from
the parameters and seven fields. Normalizing the constructor type
expanded the multiplication proofs beneath the equivalence before
computing occurrences. A local trace exceeded 6 GiB resident memory.

Extend the [first-field approach](1429_compact_fields.md) to a distinct
case. Under lossy inference, require a final field of a multi-field
record and two function heads older than the open block. Instantiate
solved metas. Check the family arguments are variables or binary joins
of level variables and the builder receives only variables or their eta
expansions. Require the builder to compute to a constructor with fields.
Earlier definitions cannot refer to the block and these arguments
cannot contain a recursive call. The occurrence graph still follows
both functions, including negative uses of parameters.

Normalize every prior field and the target under the original de Bruijn
levels. Keep normal readback for compound arguments, active rewriting,
operand capture and all uncertain cases. Keeping all function calls
during readback would change how selectors over recursive types reduce.

[Measurements and negative controls](../bench/history/2026_12_17_cubical_graded_fields/README.md)
include the extra work for small applications. DirectSumFun still leaves
a path undetermined. Can equivalent heads be recovered under transport?
