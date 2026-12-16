# Compare captured arguments before extending the environment

Keep one [projected relation rule](../../agda-oxide/semantics/core/unify/unify_spines.ml)
for ordinary conversion and the [EvalJIT family reader](../../agda-oxide/jit/eval/projected_family.mli).
The [previous reader](2238_projection_consumers.md) avoided the outer
datatype on a hit. Its guard still built an inner closure over the
current point. On the [600M Simulation prefix](../bench/history/2026_12_16_family_captures/README.md)
the receiver in every accepted deferred relation came from the same
slot that the reader had already checked. Other openings included
aliases, so requiring two direct projections would lose useful cases.

## Shared judgment

Match the two application bodies together, then check the current
inspection, rigid arguments and projected receivers in the established
order. Reuse the existing alias checks and the 1 through 32 bound.
For an ordinary closure, capture `n` comes from offset `n − 1`.
Use the evaluator's non-demanding operand peek. Two available plain
rigid variables agree only when their levels agree.

## Runtime observation

EvalJIT keeps the same scope, selection and admission rule. After the
other opening, pass its live closure, the deferred body and original
environment, the current point and the receiver checked on this call.
Specialize the shared judgment for each orientation. Only the deferred
side can use the point at slot 1 or the receiver from outer variable
`k` at slot `k + 1`. Read every other eligible capture from offset
`n − 2`. Store no new operands or equality results in the profile.

Charge the original conversion step on a hit. On a miss, construct the
closure with its point and restore the spine for one ordinary comparison.
Preserve argument order, the existing replay flag and failures. This
follows the dependent JIT language specification v0.1, sections 14.5–14.7
and 22.4. The driver remains experimental. RuntimeJIT has no role here.

The [Agda lemma](../../agda-oxide/semantics/core/unify/unify_spines.agda)
proves agreement of the two lookups given a valid receiver. The
[kernel tests](../../agda-oxide/semantics/core/unify/unify_relations_test.ml)
exercise both directions, index boundaries, changed definitions and
mismatches. The [reader tests](../../agda-oxide/jit/eval/projected_family_test.ml)
check the actual calls and recovery. These cover different obligations.

## Cost and next question

On checker `8a4c036e` a joint syntax match alone reduced median
instructions by 0.1305% on the long prefix. The reader saved another
0.0627% and 48 allocated bytes per hit. Peak RSS rose by 1.43% against
the previous reader. Repeating on `0910d75b` saved 0.1839% of instructions
in total and lowered peak RSS by 2.94%. The RSS effect is inconsistent.
Reuse just the checked receiver. Extracting both captures eagerly
raised instruction counts in the earlier trial.

In the initial census every one of 158,625 rejected guards had a capture
beyond 32. Determine how often those conversions can end in one step
and what their longer walks would cost before considering another rule.
A large index alone gives no evidence of equality. Keep the bound.
