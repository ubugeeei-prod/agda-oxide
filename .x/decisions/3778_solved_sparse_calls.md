# Bound pruning and sparse reads of solved arguments

Adopt the [pruning cutoff](3777_pruning_cutoff_trial.md) together
with a bound on what happens next. In Pisano periods, a stuck
Fibonacci call takes an argument supplied by a solved metavariable.
Forcing that input before renaming loses the original call. Applying
the next solution then rebuilds its expanded proof.

In a sparse pattern, expose one solution before reading its head.
If the head is a call, use the same bounded read as for a direct
call. The existing inverse checks the operands, including occurrences
and escapes. Use this path only for retained calls in unique mode
outside Cubical, line and endpoint reads, capture and rewriting.

During optional pruning, check the work spent after charging each
visit. After 8,192 steps keep the argument without a rigid witness.
Restore the entry depth and charge the work. A single forced value
may cost more than the threshold between visits. Full support
queries still look for a witness and exhausting global fuel still
raises a resource error.

The old sparse read copied a depth-13 tree. The new test checks the
retained application and rejects an escaping argument. The pruning
test checks both orders of a shared tree and an outside variable,
the unrestricted query and exhaustion. Both failed before their
respective changes. All four evaluators passed them in the 447-case
unification suite. The 59 renaming cases passed too.

The unmodified root now reaches 194:17 instead of 190:11. Both
runs used all their steps. Can the comparison of two stuck calls
keep the same arguments folded on both sides? Leave the file out
of coverage.

See the [control measurements](../bench/history/2026_12_23_solved_sparse_calls/README.md).
