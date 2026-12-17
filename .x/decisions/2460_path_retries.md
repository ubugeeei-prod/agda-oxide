# Reuse completed path comparisons across argument depths

## What changed

[Decision 1441](1441_conversion_retries.md) left cross-depth
comparison open. After [decision 2459](2459_forwarding_metas.md),
two calls to `≺RespectsEquiv` in Cubical Woset account for 90.73%
of all root steps. In one retry pass each call has ten large
equations repeated with new operands, one argument deeper and
eleven admissions later. The [measurements](../bench/history/2026_12_18_path_retries/README.md)
attribute 190,219,616 steps to these twenty later comparisons.

The [existing eight entries](1187_completed_retries.md) require the
same operand identities and argument depth. Increasing capacity
alone cannot recover these matches. Keep that lookup first and
leave the separate wake operation unchanged.

## What a completed comparison proves

[Unify.retry](../../agda-oxide/semantics/core/unify/unify.ml)
admits a second kind of result for a blocked application of the
path eliminator opposite the same neutral eliminator, in either
orientation. The blocker must now be solved. Require unique
inference, no outer comparison, no rewriting and no operand capture.
Run the guard and blocked path checks first.

A successful retry can depend on argument depth through the
inversion limit or a pending equation. Save the counter at entry.
[Unify_trials](../../agda-oxide/semantics/core/unify/unify_trials.ml)
increments it on semantic reads, including the depth stored in a
postponement, tests of a direct delay or paired endpoints, and
[the inversion guard](../../agda-oxide/semantics/core/unify/unify_injectivity.ml).
Saving, installing, incrementing and restoring the stack counter use
its raw value. Any new semantic consumer must record its read. Failed
branches and nested trials cannot undo a read. Admit only when the
counter stayed unchanged.

Use the existing uninterrupted sequence of completed equations. A
guard, a change in the solution count, meta frontier or pending
queue, or the end of a pass invalidates the sequence. Require the
same retraction counter through the original comparison and at
reuse. Check the level, origin and inversion depth again. Keep
the argument depth separate from the de Bruijn level.

Compare each original operand to the corresponding new one, in
order, using [the bounded graph comparison](../../agda-oxide/semantics/core/unify/unify_spines.ml)
with solutions disabled. Only retry keys additionally recognize
equal small natural literals stored in separate objects. This
uses integer equality and never scans a string or a large natural.
The temporary evaluation scope releases its pairs on both exits.
Hashes from the investigation never authorize reuse.

## Cost and scope

Admit successful checks costing at least 262,144 steps. Keep the
last 16 eligible equations. Limit one search to 8,192 graph steps,
and all searches against each stored equation to 8,192 steps in
total. A hit pays the existing retry tick. A local limit falls
back to ordinary checking. Global exhaustion still interrupts it.
The search bound is independent of the pending queue length.

Sections 9.3 through 9.5 and 14.7 of the owner's *Dependent JIT
Language Specification v0.1* distinguish permission to retry from
evidence for reuse. This is shared conversion. No specialized
evaluation program or runtime result establishes equality.

The [Agda model](../../agda-oxide/semantics/core/unify/unify_spines.agda)
shows that a depth-independent success on equal inputs can be
removed after state-preserving steps. The model assumes those
premises. [Native checks](../../agda-oxide/semantics/core/unify/unify_retry_test.ml)
exercise reconstructed operands, changed arguments and contexts,
rollback, queue changes, limits, mismatch and exhaustion.

## Open questions

The two source locations still cost 253,357,554 steps. How much
comes from the first traversal of each distinct path? Measure
which face restrictions and transport openings recur within those
traversals before considering another cache or EvalJIT plan.
