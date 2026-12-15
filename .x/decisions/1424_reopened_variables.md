# Reuse completed sparse reads across rebuilt variable bindings

The [solution retention trial](1423_solution_retention.md) found that
sharing leaves can change later work. In [Woset Simulation](../bench/history/2026_12_15_reopened_variables/README.md)
the first difference during assignment 68865 was a new cache hit
on a lambda returning a variable. Reading that variable cost zero
steps. The hit cost one. Sharing leaves throughout the solution
introduced 3,989 such extra hits and 3,989 more steps in that read.

The largest solution, 68902, was opened four times in the original
100M-step run. Each opening made only 42 nested calls to the evaluator
and cost no ticks. Most of the solution remained inside closures.
Opening those closures during a later sparse read can rebuild the
same variable bindings and then read back the same application
repeatedly. Preserve that sharing when the read succeeds.

## Guard one completed opening

Use the existing [sparse table](1186_sparse_solutions.md) and retain
its threshold, hash, replacement, ownership and one-step hit charge.
Keep exact identity of binder and code and equality of the current
source level. For an application body, also accept two environments
with up to eight corresponding bare rigid variables at equal
nonnegative levels followed by the same physical tail. No operand
is forced. Any elimination, different level or unshared remainder
falls back to ordinary reading. Directly shared environments keep
their old treatment for all bodies.

One invocation fixes the inverse, target and solution store. Each
new binder extends the source and destination together. The two
openings supply the same fresh level and the rebuilt prefix has the
same substitution. Check scope and occurrences before publishing a
result. Keep rewriting and operand capture outside this path.
The table never survives the invocation. Searching eight slots
compares at most eight rebuilt cells per candidate. It retains no
additional graph and allocates no search closure.

The [model](../../agda-oxide/semantics/core/rename/rename.agda) derives
environment equality from a shared tail and matching levels, then
transports a successful read across two openings. It assumes the
binder, code, opening and read operations are fixed. Native guard
correctness remains a separate obligation. Tests force collisions,
exercise the bound, replay at different arguments and check failure
and exhaustion.

## Scope and results

This belongs to ordinary evaluation under the owner's *Dependent JIT
Language Specification v0.1* §§14.5–14.7. Everything needed for the
decision is available to the sparse renamer during one traversal.
Generic quotation and the other recent tables keep exact environments.
Neither JIT acquires a new dispatch rule.

The largest installed graph fell from 35,007,950 to 4,459,107 words.
At the same later installation the checker consumed 15.29% fewer
steps and the median retired instruction count fell 21.33%. More
of the reduction in steps occurred between the two recorded
installations than before the first. The old and new step totals
need not match. Each newly reused result pays the existing hit cost.
A fixed budget can still interrupt checking, and a hit can still
exhaust it.

Can cheaper guards distinguish useful openings earlier without
increasing work on small reads? The next measurements should
separate savings in conversion from repeated reads within that
later interval. The current samples do not establish a complexity
bound on arbitrary dependent terms or completion of Woset Simulation.
