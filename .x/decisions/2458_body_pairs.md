# Reuse checked pairs of closure bodies within one comparison

## Why retain syntax

[Decision 2457](2457_copied_bodies.md) left 18,064,772 steps in
direct capture checks across 173 transitions between Glue comparisons
in Cubical Woset Simulation. The [census](../bench/history/2026_12_18_body_pairs/README.md)
finds 14,173,135 steps in 416,382 structural syntax checks. All of
those syntax checks succeed. The surrounding graph check can still
fail. Comparing the same two syntax objects again accounts for
13,013,268 potentially removable steps in a large bounded table,
allowing one tick per hit. Checks costing at least 64 ticks account
for 11,559,434 of those steps.

## Decision

Keep a FIFO of 16 ordered pairs in the current evaluation scope.
[Unify_bodies](../../agda-oxide/semantics/core/unify/unify_bodies.ml)
uses the existing post-solve guards. The caller still checks the
binder. Identical objects take the existing fast path. For distinct
objects with positive remaining depth and work, compare both object
identities in each occupied pair. A hit spends one tick. A miss runs
the same bounded structural walk as before, including the checks on
binder metadata. Publish only a completed success costing at least
64 ticks. Never publish an incomplete walk or a negative result.

The first qualifying success allocates a 32-slot array. A vacant
pair contains two references to the same constant, so distinct inputs
cannot hit it. Lookup checks at most 16 pairs, insertion moves at most
30 references and a hit does not change the order. There are at most
32 additional syntax roots. Their transitive size depends on the
terms. [Eval_limits](../../agda-oxide/semantics/core/eval/eval_limits.ml)
drops the roots on both exits from the outer comparison. Skip writes
to already empty syntax and capture tables.

The evidence is about immutable code alone. Even when a meta occurs
in that code, its index is compared without inspecting its solution.
[Unify_spines](../../agda-oxide/semantics/core/unify/unify_spines.ml)
still compares the current environments. It must recheck any solved
projection after rollback. Neither a saved read key nor a separate
spine check can use this shortcut.

## Admission and retry

Replaying 35 bounded policies on the same input stream favored
protecting expensive matches. A 16-pair FIFO with an eight-tick
threshold admitted 133,270 pairs. Raising the threshold to 64
admitted 19,764 and increased estimated savings from 17.69 to 22.23
million steps. A 512-pair hash table saved more ticks in a live
trial but used more instructions than the small FIFO and could
retain 32 times as many roots.

With the small table, 6,549,860 of the remaining 10,986,139 opening
ticks follow a bypass due to the retry delay. When copies are
eligible and the table has an entry, lower the minimum delay from
256 to 32 ticks. A miss must still wait for at least as many ticks
as it just spent. All other contexts keep their existing policy.
The table provides the signal without additional history. In the
173 gaps the change costs 116,603 extra graph ticks and saves
1,578,244 opening ticks.

This belongs in shared conversion under sections 9.4, 14.7 and
22.4 of the owner's *Dependent JIT Language Specification v0.1*.
The evaluator reuses a checked syntactic fact. The scheduling hint
only determines when to attempt another check. It generates no code
or specialized plan. EvalJIT and RuntimeJIT are unchanged.

## Evidence and limits

At 19,728 image returns the two changes together save 14.437% of
module steps, 1.922% of process instructions and 0.952% of allocated
bytes. Peak RSS rises 0.129%. With the same 1.4 billion steps Woset
reaches 25,675 returns and still exhausts fuel. In this different
comparison, the plain process uses 6.970% more instructions and
5.305% more peak RSS. The five completed controls change by −0.044%
to +0.019% in median instruction count.

The [local Agda model](../../agda-oxide/semantics/core/unify/unify_bodies.agda)
separates the code witness from the current environment comparison.
[Native tests](../../agda-oxide/semantics/core/unify/unify_bodies_test.ml)
cover both object identities, live captures, rollback, the threshold,
eviction, retry cost and cleanup on success and exhaustion. These
checks leave end-to-end refinement open.

## Open question

After the delay change, opening lambdas after a failed graph check
costs 6,132,642 ticks in the 173 gaps. All involve physically identical
outer bodies. Which differing environment slots are actually read?
Before skipping any slot, account for nested closures, binder
annotations, unsolved metas and cases where the bounded slot analysis
cannot determine the answer.
