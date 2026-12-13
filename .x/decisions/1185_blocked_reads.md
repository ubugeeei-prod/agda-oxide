# Postpone a blocked call before reading an expensive prefix

Two calls to the same function may still agree even if one is stuck
on a metavariable. First keep the existing opportunities for path
assignment, absurdity and inversion. If exactly one blocker is fixed,
the remaining test reads the two argument lists without solving.

Read at most eight pairs of trailing applications. Stop at a projection,
the end of either list or the first known obstruction. Charge a step per
pair. An unsolved flexible head cannot read equal to a rigid variable
or a permanently blocked call. Even exposing a copattern record leaves a
constructor opposite the flexible head. At a split, forcing an argument
can reveal a second flexible head through a solution. Keep one such
input by identity in the existing evaluation scope. A different spine
on the same meta has no such evidence. Never force an argument to fill
the probe.

Only the solution state at scope entry can supply or consume the
observation. Rewriting and operand capture disable it. Discard it on
scope exit, including exceptional exit. A hit takes the normal failed
read branch. In solving mode this retains both operands and the retry
context. A miss preserves the original dependent argument order.
No result of this test establishes equality or rejects a declaration.

The conditional lemma in `unify.agda` proves that an obstructed suffix
precludes a successful read given sound per-pair witnesses. The tests
exercise the concrete guards, both orientations, resource failure,
rollback and waking in all evaluation modes. They do not establish an
end-to-end refinement of the unifier.

The [measurements](../bench/history/2026_12_14_blocked_reads/README.md)
show why this belongs to ordinary conversion. No learned input
distribution or generated evaluator is needed. The next question is
how to avoid expanding the same value repeatedly when constructing a
solution under a partial inverse.
