# 3519. Check projected arguments in paired function clauses

HoTT-Intro's proof that an inverse gives an equivalence
builds a pair of functions. The projections in each body infer
large arguments from a composition of two maps with a coherence
proof. Following the [first interruption](3517_hott_intro_descent.md),
two distinct expansions surfaced in turn.

In ordinary unique inference retain a completed builder of three
functions when the same binary constructor pairs the second and
third functions and then joins that pair to the first. Require
a plain body, a completed constructor and an unsealed definition.
Preserve the computed image. The [bounded renamer](2275_unique_retained_calls.md)
can still unfold it and checks every retained argument for scope
and occurrences. Keep the deferral tests beside their only caller
in the sealed evaluator.

For a clause returning two lambdas under a completed constructor,
use the [charged clause traversal](2335_clause_visits.md) with
the earlier of the component and completed boundaries. The short
instance probe fell back to materializing both proof trees.
The clause traversal charges every block of eight visits past
the dense threshold and still reads possible references. Check
both bodies, original instance terms and every cyclic component.
The tests reject a non-decreasing call in either field.

Can the chapters that import this proof finish under the same
limits? See the
[measurements](../bench/history/2026_12_22_paired_function_clauses/README.md).
