# Inspect each ordinary application head once during conversion

A sample of Cubical.Foundations.Cubes.Subtypes showed time in the occurrence
walk and spine decomposition. Both solved-meta instantiation and occurrence
analysis built an argument list for every prefix of an ordinary application.
That copies a quadratic number of list cells even when the call has no metas.

Inspect the head with a tail call. Every prefix has that same head. Read a
solved meta against the full call in the same rigid environment as before.
For ordinary applications visit each argument independently and walk down
the function side without restarting the search. Preserve an immutable
application when its two children are physically unchanged. Count uses in
the terminal head as well as its arguments. Recursive calls keep their
numbered argument list and position-sensitive occurrence rules. There is
no retained cache or change to the evaluation budget.

The [paired checks and allocation measurements](../bench/history/2026_12_12_application_heads/README.md)
support keeping the linear traversal. Subtypes retired 3.07% fewer
instructions and the 512-argument probe allocated 985 bytes per iteration
instead of 6,403,737. Three controls had slower elapsed medians, with
Nat.Properties up 3.98%. Whether recursive calls also benefit from avoiding
their single numbered list remains open.

All 134 Unify cases passed, including prefix sharing under an unsolved head
and ordinary variable-head uses. Both agx builds and Agda 2.8.0 with
`--double-check` rejected the owned nonvariant_argument and nonvariant_alias
fixtures. All three accepted the nonvariant_argument control with
`f (suc n) m = m` in place of `f (suc n) m = zero`.
