# Inspect solved functor arguments before expanding wrapped proofs

In the dinaturality proof, a solved functor argument exposes appˡ
opposite direct composition. The wrapper body applies the same builder
to the bifunctor and a constant functor. Comparing the two record
images repeated large proofs. In a diagnostic run the comparison took
about 17.2 million steps per occurrence. The argument read took about
1.29 million.

After exposing a solution, consider two distinct calls returning the
same constructor with at least three fields. Require completed unsealed
functions and a complete clause of simple binds. Open one wrapper
only if its body directly applies the other head. Evaluate the clause
with the supplied operands and confirm the actual target. Compare all
arguments in the original orientation. The [specification](3825_wrapped_builder_congruence.md)
explains the sufficient equality. On mismatch or replay, leave the
original conversion in charge.

Use lossy inference with retained calls, outside faces, line or endpoint
reads, flexible scrutinees, operand capture and rewriting. Restrict the
attempt to shallow comparisons with four to 32 operands on each side.
Charge the clause walk and evaluation. Give the optional spine read
up to one eighth of the remaining fuel, capped at 2,097,152 steps.

All four modes accepted both orientations of a swapped application and
declined an incomplete definition, a wrong order, a different unused
input and an unresolved argument. The last stayed unsolved with no
postponement or depth leak. The release unifier passed 461 cases and
the combined implementation check passed 804 safe specifications and
9,540 native tests. The new wrapper proof was also checked separately.

The reference run got through 115:33 and reached 105:79 in the same
right-nested reasoning chain. Both runs exhausted the original budget.
What makes the earlier occurrence of composition at 105:79 expensive?

See the [control measurements](../bench/history/2026_12_24_wrapped_builder_arguments/README.md).
