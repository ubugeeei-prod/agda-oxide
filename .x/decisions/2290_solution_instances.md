# 2290. Share the weak head of a solution at its own context

A per-declaration step profile of the first 206 lines of Cubical
GroupPath (Cubical f92da774) put more than a third of their steps in
forcing solved metavariables. Nearly all of these forces apply the
solution to exactly the variables of the metavariable's own context.
Each one evaluated the closed solution body again, and the strict
evaluator repeated every retained call inside it. Obligation settlement
forces each solution once more to check its type. Agda instantiates a
solution once and never evaluates it again for this purpose.
[2269](2269_solution_scope.md) shares such applications inside one
record-line scope. It does not span separate scopes.

Cache the forced weak head in the metavariable cell. Use it only for a
spine that applies the variables `0 .. n - 1` in order and only when its
solution is physically the cached one, the arity and inference mode
match and no retraction has happened since. A retraction is a rollback
that restored a solution or discarded a metavariable. Every rollback
site now goes through `Term.retract`, which counts these events. Assignments
outside a rollback only add solutions, and consumers force the values
they read, so a head computed under fewer solutions stays valid. Marked
inference, operand capture, rewriting and line reading neither read
nor write the cache. A hit costs one step and forces the head again so
that a newly solved blocker still reduces.

Retain only heads that cost at least 256 steps, and release every
instance at the end of each declaration. Without these limits GroupPath
peaked at 1.70 GB instead of 1.05 GB on an earlier
base. A threshold of 4,096 steps saved
fewer steps and did not lower peak memory.

The [Agda model](../../agda-oxide/semantics/core/eval/eval_application.agda)
proves lookup agrees with evaluation given a saved head and matching
solution and key. It assumes evaluation is fixed for each key. The
native tests cover reuse, other spines, a cheap solution, retraction by
restored solution and by discarded metavariable, a new solution, each
inference mode, and release. The GroupPath trial test now reads a
variable other than the metavariable's context, so it still exercises
the scope table of 2269.

[Measurements](../bench/history/2026_12_16_solution_instances/README.md)
on the Testbox show 6.77% fewer steps on GroupPath and identical reports
for 823 accepted Cubical modules.

A cached head can be older than the latest solutions. Like any value
the elaborator retains, it may hold a primitive that stopped on a
metavariable without recording it as a blocker, and forcing does not
retry that primitive. Requiring an unchanged solved count would rule
this out, but then GroupPath took 34.2 million steps instead of 33.7
million, more than before the cache. The accepted modules report the
same results with and without the cache.

Seeding the cache with the value an assignment came from, when renaming
kept the whole value, cut GroupPath to 29.2 million steps. It changed
`Cubical.Categories.Instances.Sets`, which Agda accepts, into a type
error at 140:15 and is not adopted. Keyed on an unchanged solved count,
seeding kept Sets and saved 3.6%. Which retained primitives become
stale, and can forcing retry them once their metavariables are solved?
