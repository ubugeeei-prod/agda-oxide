# Keep the fixed part of a dependent pair filler

## Observation

[Decision 2455](2455_record_openings.md) left one expensive opening.
In Cubical Woset Simulation the first component of a dependent pair
moves along λ i → f (j ∧ i). Its family f is the third capture under
i. Of 418,792 measured openings, 398,155 have the same f among the
last 64, with matching solve and retraction counts and the same
surrounding Glue map. This is evidence for an experiment. A match on
f alone would lose the value of j.

[The measurements](../bench/history/2026_12_18_line_captures/README.md)
distinguish delayed functions from applications. A comparison of
closure captures resets the next permitted attempt on failure.
A guard using that delay excludes 98.67% of the bound steps for
applied functions. Keep the existing delay on the general walkers.
A dedicated four-entry table can be probed after a solve even during
that interval.

## Before application

[The transport rule](../../agda-oxide/semantics/core/eval/eval_transport.ml)
still selects the base first at the full extent. In unique inference
without capture or rewriting, match the filler body and the actual
meet identifier of the Kan operation. Peek at the function cell.
Only a lambda can supply the checked Pi. Follow at most 96 nodes of
its head spine. Applications add pending operands and lambdas consume
them. A Pi with no pending operand and known transport levels
determines the binder regardless of the substitutions. Use the
existing delayed transport with the original arguments. A missing
level, partial application, extra operand or unsupported head takes
the ordinary path.

## At application

After a solve in the same comparison, look up a preparation with the
same Kan names and transport identifier, identical f and the same
bare rigid level j. Require the two live slots to be the only ones
that affect the opening bound. Exclude a tactic, open levels on the
outer lambda, line and endpoint reads, capture, rewriting and other
inference modes. Face substitution has already produced the current
operands. The physical identity of f and the checked level of j
establish the inputs to the opening. No hash or historical map
decides equality.

[Function transport](../../agda-oxide/semantics/core/eval/eval_function.ml)
publishes a preparation only after completing the current move.
The domain must have a filler. The checked level pair must determine
the universe lines without consulting the supplied level. The
bounded slot analysis must prove that the result ignores the moved
argument. Keep the domain and result lines, their levels and the
filler body. Each reuse pays a step, constructs a filler with the
current extent and argument, applies the current base at the start
and transports the result. Additional arguments are applied as usual.
A dependent result needs the actual filler and takes the full path.

The table has one solution stamp and one retraction stamp. Recheck
both before publishing, including after a nested move. Replacement
shifts at most three entries. A solve or rollback prevents a stale
hit, even if the next trial reaches the same solve count. The
[comparison scope](../../agda-oxide/semantics/core/eval/eval_limits.ml)
drops the table on either exit. Four references to families and their
prepared lines can still retain larger graphs. The implementation
retains no callback, previous face, base or application argument as
an input to replay.

## Evidence and ownership

[DelayedBinder.sound](../../agda-oxide/semantics/core/eval/eval_transport.agda)
proves the head inspection sound in a model with arbitrary operand
values. [TransportFunction.independent-result](../../agda-oxide/semantics/core/eval/eval_function.agda)
specializes the function rule to a result line independent of the
argument. These local lemmas assume the checked levels, liveness
and semantic inputs of the model. Implementation refinement remains
open.

[Evaluator tests](../../agda-oxide/semantics/core/eval/eval_transport_test.ml)
exercise partial, excessive and bounded spines, both kinds of known
levels, endpoints, direct application, step exhaustion and observation
guards. [Unification tests](../../agda-oxide/semantics/core/unify/unify_line_bounds_test.ml)
vary the applied operands, compare the full path, retry different
solutions at the same count and check eviction and cleanup. Both
run in four evaluation modes.

The head inspection follows syntax and the table shares an existing
calculation within one comparison. Both belong in the common evaluator
under sections 9.4, 14.7 and 22.4 of the owner's *Dependent JIT
Language Specification v0.1*. No profile determines correctness or
selects generated code. EvalJIT and RuntimeJIT are unchanged.

## Open question

After this change, 176,636,432 steps still fall between the last
equivalence of one comparison and the first image of the next
in the late interval. How much of that is spent applying the new
filler at zero, moving the base or comparing the resulting spines?
Measure the three separately before keeping more of the argument
graph or proposing a trace.
