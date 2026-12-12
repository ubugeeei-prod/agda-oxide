# Check auxiliary definitions created by macros

The [previous upstream survey](../bench/history/2026_12_13_package_coverage_066084a8/README.md#auxiliary-definitions-in-macros)
found 628 roots reaching Displayed.Auto at the first use of
`freshName`. A tactic now owns a lazy generation table, just as
`unquoteDecl` owns a table. Fresh names have no source binding.
Record the captured parameters, require bodies for declared functions
and restore the enclosing generated terms on exit. Check direct
recursion before a tactic can force the new function. Keep the
enclosing group's mutual termination check.

A later bind can determine a helper's signature and body. Defer the
metavariables to the enclosing declaration. For `checkType unknown unknown`,
infer the type from use and retain the typed hole, since a descriptor
may live in Setω. Only the original environment can replay the hole.
The [per-name model](0925_macro_generation.md) covers the transitions
of the declaration table.

## Trying constructors

A descriptor for a constant family cannot represent `λ X → X`.
Without detecting this during `unify`, the search tries progressively
larger products under a false premise. Wake the current branch's
equations after unification. A rigid variable outside a metavariable's
bare arguments rules out the branch. Share the rigid occurrence check
used to prune neutral arguments. Keep guarded equations asleep.

Nested alternatives can wake enclosing alternatives. Keep the original
declaration's equations separate, retry each branch's own equations
and reject an undecided trial as unsupported. On failure restore the
reflected holes, withheld values and obligations alongside the core
assignment trail. Generation inside a recoverable branch remains
unsupported because the trail cannot undo a global.

## Evidence and limits

Agda 2.8.0 and the four agx evaluators accepted the unmodified
Displayed.Auto on f92da774 (81 definitions in agx), a literal helper,
a delayed solution, two invocations, a captured local and a variable
family after a constant candidate. All rejected missing definitions,
unresolved or wrong solutions and direct recursion. Agda also accepted
repeating the identical `defineFun` in a tactic. agx still refuses
that second definition. Further comparison of repeated definitions
remains open. [Paired control](../bench/history/2026_12_13_macro_auxiliaries/README.md)
