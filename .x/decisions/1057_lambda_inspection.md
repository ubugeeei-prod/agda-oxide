# Reuse completed lambda comparisons during one inspection

In the [interval and sharing measurements](1050_interval_products.md)
a few partial applications accounted for much of the repeated comparison
of transport bases. [Argument traces](../bench/history/2026_12_13_lambda_inspection/README.md)
locate two large subtrees inside the explicit equivalences supplied to
the projected functions. No completed comparison of these two partial
heads failed in the observed prefix. The expense came from checking
successful arguments many times.

## Ask about solving only when it can affect the walk

Retain the [inspection protocol](1010_partial_spine_replay.md). Every
operation depending on solving permission must go through `can_solve`.
Two earlier questions have cheaper answers.

* Two occurrences of the erased head can supply evidence only if both
  spines contain exactly one application. Inspect this shape first, both
  at the head and in a nonvariant position. A bare proof token has no
  candidate. Keep the existing forcing, scope and occurs checks for a
  candidate in either orientation.
* Compare the prefix of Glue in order. If both sides and both
  equivalences are lambdas, forcing any of them leaves a lambda.
  Solving and reading therefore use the same face selection. Keep the
  inspection live inside every face, including the last equivalence.
  If any operand has a different shape, keep the permission check.
  A flexible function can be inferred as a whole even on an empty face.

A child can still request a solving walk. Replay from the first argument
only after a successful inspection. An earlier assignment can affect
every later argument. A failed inspection retains the eta fallback.

## Reuse an ordered pair of lambda reads locally

A physical pair table missed the expensive repetitions in the first
large retry. Newly allocated closures can refer to exactly the same
code and captures. Use the existing reflexivity check on each side of a
previously completed read. Require both binder objects, both body
objects and the complete ordered captured graphs. Check all the slots,
including unused captures. The check never opens a closure, forces a
meta or compares modulo erasure.

The table belongs to one read-only inspection of a partial application.
This fixes the equation and the interpretation of the terms. Require
the same binder level and a current runtime depth no greater than the
original depth. The caller still spends the ordinary step and enters
the depth frame. Only use the table under the existing Cubical opening
guard, which requires a stable solution state, no operand capture and
no active rewriting. A standalone read and a solving traversal cannot
consume entries. Nested inspections in a solving traversal start fresh.

A hit says only that this child succeeded in the current inspection.
The shared replay flag is monotone, including across a failed enclosing
branch. A hit cannot clear it. Publish after successful return, never on
mismatch, cancellation or exhaustion. No global invalidation protocol
or long-lived version key is needed.

Wait for 65,536 inspection steps before considering a pair and admit
a successful body costing at least 4,096 steps. Use 32 buckets with four
rotating entries each. Hashing is only a selector. Each captured graph
test has a 512-step allowance and the existing depth bound. After a miss
delay new probes by the number of graph steps spent. This bounds failed
search work even on deliberately colliding inputs. The 128 pairs can
keep their reachable values alive for the rest of this inspection.
The byte count of those values is input-dependent.

## Scope and evidence

The [SpineReplay model](../../agda-oxide/semantics/core/unify/unify.agda)
proves that replacing a completed read in a branch preserves the read
and the requested replay, assuming the same walk at the same state.
[Native tests](../../agda-oxide/semantics/core/unify/unify_test.ml) exercise
different allocations, changed captures, equal depths at different
binder levels, greater depth, fuel, flexible partial functions and
erased evidence. Establishing that all implementation keys identify
the modeled walk remains a refinement obligation.

Dependent JIT Language Specification v0.1 §§6.2, 6.4, 9.4–9.5 and 14.7
motivate retaining the original solving order, separating reuse from
retry and keeping generic evaluation available. These rules use only
the current comparison. They apply in all four evaluation modes.
The two global names occur only in the diagnostic. No hotness policy,
machine-specific code or new EvalJIT trust assumption is involved.

## Open questions

At the end of retry 46, nine new comparisons of PathP.apply blocked
on meta 69261 retained about 4.64 GB together in a diagnostic build.
The observed blocker is a possible wake condition. A replay still
needs both operands, its level, the local scope and its solver context.
Can a shared substitution and a description of the projections keep
those obligations intact without retaining their expanded operands?

Some retries still build fresh bodies and repeat similar checks across
different binder levels. A bounded syntax comparison only recovered
part of that cost. Can construction preserve body sharing or explicitly
weaken a checked substitution before these calls? Check which goals
actually changed between retries before considering any reuse across
equations. Repetition alone cannot justify omitting a solver action.
