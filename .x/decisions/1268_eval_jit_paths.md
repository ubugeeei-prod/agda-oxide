# Compile bounded checker paths from live meta solutions

Keep the experimental evaluator in a [replayable measurement
checkout](../bench/history/2026_12_14_eval_jit_paths/README.md).
The release evaluator, user program compiler and default trust policy
stay unchanged.

## Which work belongs to the evaluator

Follow *Demand-driven checking and JIT language specification v0.1*
(2026-12-12, §§4.3, 9.4, 14.5–14.7 and 22),
[the attribution rule](1014_jit_attribution.md) and the
[previous projection experiment](1019_woset_eval_jit.md).
A solved meta observed during evaluation can expose a variable, a level
operation or a particular residual expression. A hot call tree can expose
the same argument positions in many different environments. Generate
a checker-internal evaluator for those positions. Pass the actual open
values on every invocation. A repeated trace supplies no typing evidence,
solution, conversion decision or right to publish a checked program.

Enter at a saturated case body with unique call inference and a reusable
opening. Require a visible function without a builtin, the same case
tree and body, the expected environment length, no operand capture,
no rewriting and sufficient remaining depth. Guard every inlined
solution against the current meta slot and every specialized helper
against its current visible definition and call plan. A fork starts
with no installed plans. The private artifact serves one evaluator
and expires with the process.

Follow at most eight solved aliases whose lambda closures have empty
environments and whose full variable slice was observed. Preserve
right-to-left argument evaluation and the case body tick. Under the
depth guard the compiled body can read a variable directly. A projection
uses the current argument and the kernel's projection operation. A
partially applied visible helper with binders remaining can return its
neutral spine when rewriting is inactive. Keep level arithmetic in
the evaluator. Use the ordinary evaluator for residual expressions
and generic calls. Preserve fresh binding cells for general solved
leaves. On a guard miss, unsupported entry, incomplete recording or
compiler failure, evaluate normally.

Bound the recorder to 32,768 events, 8,192 global positions and 131,072
meta positions. Consider up to 32 binders, 32 operands per application,
24 nested application levels and 256 operations per body. Emit one batch
of up to 16 bodies and 512 operations. One private compiler invocation
per process bounds the number of artifacts. A production system would
also need cancellation and resource limits for that compiler, a review
of native code loading and an explicit lifetime policy.

## Why result reuse was excluded

An early one-body variant reused four earlier results for structurally
equal solved leaves and charged their previously observed cost. Starting
at 634,585,306 remaining steps, comparison 23 left 634,573,906 in the
generated run and 634,573,881 in ordinary evaluation. Both ended at
depth 34. A repeated expression can interact with the current evaluation
caches. Replaying a prior cost failed to reproduce the budget, regardless
of value equality. Discard that optimization. Share the generated
instructions and recompute the values.

## Trust and evidence

Only the explicit timing modes adopt a proposed value. Under TrustedEval
the recognizer, recording and guards, lowering, compiler, loader and
generated code would join the logical trusted computing base. This
experiment adds no such pipeline to normal checking. It has no user
program artifact, RuntimeJIT entry point or dependency on a RuntimeJIT
implementation plan.

The differential run uses separate copies of the opening tables and
family cache for the interpreter and generated code. Both read the same
current definitions and metas. Check bounded structural equality,
including neutral spines, captured environments and blockers, and compare
fuel, depth and resource failures. Return the ordinary result. This
provides sampled conformance evidence. It supplies no reduction
certificate or proof of implementation refinement.

## What would justify another batch

Across three rounds the generated code saved 2.45 GB of cumulative
allocation. Median elapsed time was 63.912 s against 62.956 s for
ordinary evaluation. It won just one pair. Keep the result experimental.
The differential run compared 104,286 results through a fixed stopping
point. The forced stop leaves Woset incomplete.

The [step attribution](../bench/history/2026_12_14_eval_jit_paths/costs.csv)
puts 20.18% of all steps under admitted paths. Of these, 71.60% pass
through solved leaves, residual syntax and ordinary calls. Investigate
the arguments exposed by solving a meta whose leaf is headed by
`PathP` or `primTransp`. The two heads cover 21,436,644 steps in the
solved-leaf bucket. Which operand paths vary with the actual solutions,
and which demand is independent of them? A reusable rule for all calls
belongs in ordinary evaluation. Only work that can exploit the observed
solutions warrants a new specialization trial. Compare it with the
same interpreted operation, then remeasure full cost before adoption.
