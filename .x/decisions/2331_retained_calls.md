# 2331. Retain expensive lossy calls across one declaration

Cubical f92da774's `Cubical/Algebra/Ring/Properties.agda` exhausted the
default budget of 100 million steps in `uaCompRingEquiv` (line 302) and
`recPT→Ring` (line 318) at 91dbc2aa5. A per-declaration step count put
87.6 million steps in the first and 36.6 million in the second.
[2305](2305_resumed_spines.md) since brought the module just under the
limit, but Ring.BigOps still ran out in it through another import graph. Counting each global's
unfoldings showed where: `uaRing e` costs about 1.4 million steps every
time it is evaluated, because the strict evaluator builds the whole
structure path of `∫ 𝒮ᴰ-Ring`, and `uaCompRingEquiv` evaluated `uaRing f`,
`uaRing g` and `uaRing (compRingEquiv f g)` 53 times with the same
arguments, plain context variables. Agda keeps such a call as an unevaluated
term and unfolds it lazily, once per demand.

The call tables of [2267](2267_nested_calls.md) and
[2269](2269_solution_scope.md) did not see the repetition. Each lives for
one reduction or one record-line scope, and lossy elaboration assigns a
metavariable between almost every two reductions. Sharing across an
assignment is sound for the same reason as the solution instances of
[2290](2290_solution_instances.md): an assignment only adds a solution,
and consumers force what they read, so a value computed under fewer
solutions forces to the same head. Only a rollback that restores a
solution or discards a metavariable makes it stale.

## Decision

Under lossy call inference, outside line reading, operand capture and
active rewriting, `apply_global` first looks the call up in a table kept in
the evaluation scope for the whole declaration. A miss evaluates as before.
A call that took at least 16,384 steps is saved with the retraction count
at which its evaluation began. It is saved only if no retraction happened
meanwhile, and the table answers only while the count is unchanged. A hit
costs one step. Lookup uses the exact bounded argument comparison and the
depth bound of the existing tables. The table has 128 buckets of four
entries indexed by the callee. With 64 buckets of three, the nested calls
saved while evaluating `uaRing` evicted the `uaRing` entries themselves.
The table is released with the solution instances after each declaration.

Withholding a definition can make a saved reduction unfold what the scope
no longer sees. Sealing (`Session.withhold`) and the temporary withholds of
positivity checking, termination checking and copattern definitions now
call `Term.withhold_definitions`, which advances the retraction count.
This also covers the solution instances of 2290, which could previously
outlive a withheld definition within one declaration. Adding a definition
needs no invalidation: a call stuck on an undefined function is reapplied
when it is forced after the definition arrives. Global identifiers are
never reused.

## Evidence

The [Agda model](../../agda-oxide/semantics/core/eval/eval_limits.agda)
(`RetainedCalls`) proves that a lookup agrees with evaluation at the
current count and that saving keeps every entry valid for its table's
count. It assumes, like 2290, that evaluation is fixed for each count.
The native test covers reuse, a discarded metavariable, a withheld
definition, release, a save refused after a retraction, and unique
inference in all four evaluation modes.

[Measurements](../bench/history/2026_12_16_retained_calls/README.md) on
the Testbox: `uaCompRingEquiv` falls from 87,563,522 to 14,779,178 steps
and `recPT→Ring` from 36,582,333 to 18,711,552. On current main
Ring.Properties checks in 10.0 s and 1.04 GB instead of 14.9 s and
1.54 GB. The 889 modules of the latest accepted Cubical list report
byte-identically. Of the 259 modules that import Ring.Properties, 56
check at the default limit with this change. Ten of them, including
Ring.BigOps and the Matrix and Determinant modules, exhaust the budget
without it.

## Open questions

`uaCompRingEquiv` still evaluates `uaRing` 11 times, once per retraction
epoch or argument shape. A lazy operand for retained calls (decision 1353,
stage 4) would avoid building the structure path at all. Can the table key
ignore retractions that only discard metavariables the entry never read?
