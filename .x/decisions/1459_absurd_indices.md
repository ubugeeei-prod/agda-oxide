# Wait for the index of an absurd clause pattern

A function argument can determine whether a later equality has a
constructor. Graded Type Theory applies a partially saturated lemma
through `_$_`. In `λ where z _ → refl; w ()`, splitting the known flag
first left the equation `z ≟ ?tr w` undecidable. The final operand
determines the translation.

Keep the scan for a flexible domain after variable patterns. At a
constructor split, look ahead once for a written `()`. Only when one
exists, follow aligned explicit binders with fresh rigid variables.
Stop at hidden patterns. Defer the lambda when the quoted domain of
the absurd pattern still contains a meta. Each binder visit charges
the core budget. Resumption and the forced final check still run the
ordinary coverage and emptiness checks.

Agda 2.8.0 with `--no-libraries --double-check` and all four evaluator
modes agreed on two positive examples (with and without an accumulator)
and five negative controls (constant map, open map, missing branch,
open branch body and swapped equality target). In
[the executable witness](../../agda-oxide/semantics/elab/expressions/expression.agda),
a tag fixes the identity map. Its proof at zero computes to reflexivity.
Changing the map to constant zero makes the second branch reachable
and all checkers reject it. The complete file passes with 217 definitions.
This exercises the checker but does not prove the OCaml implementation.

[Replay and cost](../bench/history/2026_12_15_absurd_indices/README.md)
cover the package cases. Interleaved implicit patterns would need a
separate argument alignment rule.
