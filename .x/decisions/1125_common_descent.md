# Skip the common prefix of simultaneous predecessor calls

Cubical.Data.Fast.Int.Order evaluates ¬<ᵇ→≥ᵇ at two copies of
4,294,967,295. The checker reaches depth 20,000 with over 69
million steps left. Its recursive leaf just calls the same function
on both predecessors.

Recognize the original checked function with two binders, a split on
the second natural and a split on the first, each with the successor
alias. Require the current leaf of that tree and the exact two
predecessor slots in order. Both inputs must be positive machine
naturals. Subtract their minimum, evaluate the original terminal
case and only then apply any remaining arguments. Keep the regular
interpreter for rewriting, sealing, operand capture or retained calls.

[CommonDescent.reduce](../../agda-oxide/semantics/core/eval/eval.agda)
proves preservation under the simultaneous predecessor equation.
The model assumes this equation. The [interpreter tests](../../agda-oxide/semantics/core/eval/eval_test.ml)
exercise tree recognition, unequal inputs, terminal arguments,
step exhaustion and near misses that duplicate or swap a slot.
Agda 2.8.0 with `--double-check` and all four Ag2O evaluators
checked the updated specification.

The next depth failure in ≤ᵇ-∸-+-cancel occurs under congruence and
path composition. The recursive result contributes to that proof.
Leave the expression on the ordinary path. The full file still
exhausts the default budget and contributes no coverage.

See [the paired control](../bench/history/2026_12_13_common_descent/README.md).
