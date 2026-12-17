# Compare copied lambda bodies inside a capture graph

## Where conversion spends its steps

[Decision 2456](2456_line_captures.md) left 176,636,432 steps in the
173 transitions to a new Glue comparison in the late interval of
Cubical Woset Simulation. [Separating nested operations](../bench/history/2026_12_18_copied_bodies/README.md)
attributes 1,369,322 steps to applying a filler at zero. Applying
the base consumes no separately charged steps and transporting the
result takes 172,082. Opening corresponding lambdas under a fresh
point, including these operations, takes 114,254,338 steps.

The same quoted code can occur as distinct syntax trees on the two
sides. A read-only inspection tied to a later solution state changed
the sequence of Glue comparisons. It gave no comparable saving at
the chosen observation boundary. Instead, establish reflexivity
directly on the two input graphs. No result of an earlier evaluation
is needed.

## Decision

[Conversion](../../agda-oxide/semantics/core/unify/unify_conversion.ml)
still requires the same binder object, an active comparison, an
expired delay, no operand capture and no rewriting. Identical body
objects keep the old path. A separate copy is eligible only after
a solve within the comparison, in unique inference, with no flexible
scrutinee, line read or endpoint read. This limits the cost to the
context that justified it. The solve itself proves no equality.

[Unify_bodies](../../agda-oxide/semantics/core/unify/unify_bodies.ml)
shares the structural test formerly private to
[projected transports](../../agda-oxide/semantics/core/unify/unify_faces.ml).
Compare the full observable syntax, including both projection
identifiers, binder quantities, tactics and checked universe levels.
Names on binders do not affect de Bruijn substitution. A transport
can retry on the two quoted images using its original table and
budget. An ordinary closure only compares syntax. Its two captured
environments still have to match.

Use this test at every closure reached by the existing direct
[capture comparison](../../agda-oxide/semantics/core/unify/unify_spines.ml).
Checking only the outer pair increased the cost of the 173 transitions.
A successful subgraph can be retained by the existing bounded table
only when no solution-dependent projection was used under it. Such a
projection may justify the current comparison. It must be examined
again after rollback. Keep the physical body checks for saved lambda
reads and the separate spine probes. No new graph root survives the
comparison.

Each copied body inherits the remaining depth and step allowance of
the graph walk. Stop after at most 4,096 syntax ticks per body, before
the larger transport table can be allocated. A local refusal falls
back to conversion. Actual fuel exhaustion still raises the resource
error. In the eligible context a failed graph probe delays the next
one by the larger of 256 and its measured cost. This also affects
walkers borrowing the existing delay. A fixed delay gave slightly
better process counts on this input, but allowed repeated 4,096-step
misses after as little as 256 steps of ordinary work.

The borrowed comparison function is local to the call. The checked
stack allocation removed about 1.54 GB of cumulative allocation at
the same number of steps in the callback experiment.

## Evidence and ownership

[Match](../../agda-oxide/semantics/core/unify/unify_bodies.agda)
models a finite unfolding of the visited graph. A copied tree
preserves its code given equal observable node tags. Agreement under
the current projections preserves the observed graph. Without any
such projections, agreement survives a change of solutions.
[Native tests](../../agda-oxide/semantics/core/unify/unify_bodies_test.ml)
exercise nested copies in all four modes, distinct live captures,
annotation differences, fallback to solving, rollback, the delay,
depth, local limits and exhaustion. These are local model lemmas and
executable checks. End-to-end refinement of the checker remains open.

This is an ordinary conversion rule under sections 9.4, 14.7 and
22.4 of the owner's *Dependent JIT Language Specification v0.1*.
Current inputs establish the equality. No execution history selects
a compiled plan. EvalJIT and RuntimeJIT are unchanged.

## Open question

Direct capture probes now account for 18,064,772 of the 32,410,268
remaining steps in those transitions. Separate successful syntax
checks, differing environments and budget misses before adding any
retained state. In particular, do the same two syntax objects recur
often enough to justify a small table independent of solutions?
