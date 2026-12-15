# Use the same blocker test on both sides of inversion

At 31ed165c, 800 checks in Cubical f92da774 first reached
Data.FinData.Properties line 37. The recursive result has no clauses
available yet. Its first projection is the left operand of addition.
Giving this operand explicitly to +-suc lets the file pass. Giving only
the second operand leaves the first unsolved. Agda 2.8.0 checks both
copies and the original file.

[Calls awaiting clauses](0597_calls_stuck_on_other_missing_clauses.md)
already compare their arguments when both calls are fixed. When one call
waits on a metavariable, inversion checks again whether the opposite
call is fixed. Reuse the same predicate there. Only compare the spines
when the heads match and no candidate can return the function itself.
Retain the ordinary guards on rewriting, eta, the inversion depth and
argument use. Other comparisons still wait for absent clauses.

Agda 2.8.0 with double checking and agx accept PendingSummand in
[unify.agda](../../agda-oxide/semantics/core/unify/unify.agda) and reject
the wrong projection and predecessor controls. All 135 unification and
65 metas cases passed. The original FinData.Properties now checks 96
definitions. Data.List.Properties next reaches pattern matching on a
higher inductive type in HITs.PropositionalTruncation.Properties.

[Equal-output control](../bench/history/2026_12_13_pending_summand/README.md)
