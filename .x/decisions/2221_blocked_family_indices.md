# 2221. Let a proof supply the indices of a blocked family

The monotonicity proof in Equality's `H-level.Closure` has the shape
`lift : R m n → F m A → F n A`. The result can expose implicit
function arguments after reduction. In the clause body the expected
type already lies under those binders. Comparing the unreduced result
too early can fix the output index to the predecessor of its actual
value, before the proof of `R m n` is checked.

Reuse the ordinary left-to-right application path when a rigid relation
contains both blocking metavariables as its last two arguments, the
second operand is a name, its domain and the result are blocked calls
of the same family, and earlier arguments are ready. The proof and
the second operand still have to type check. Ordinary hidden insertion
and conversion then run on the resulting type.

Agda 2.8.0 with `--no-libraries --double-check` and Ag2O agreed on six
valid and eight invalid reductions. These exercise an explicit index,
a local proof, erased binders, a different universe, explicit in place
of implicit inputs, specialized or repeated endpoints, a shifted index
and missing proofs.

[Fixture verification and control](../bench/history/2026_12_16_blocked_family_indices/README.md)
