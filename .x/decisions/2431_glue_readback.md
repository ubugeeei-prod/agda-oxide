# Reuse an open Glue argument within one comparison

## Decision

The [component bound experiment](2415_component_bounds.md) reached
repeated calls of `substitute_faces` at different faces. In the next
three Glue comparisons, nine of 21 completed quotations revisited
the original argument at the same level. Their face environments
differed. Sharing the resulting value would substitute the wrong
coordinates.

Give each of the two sides and two equivalences in `unify_glue` one
local slot. Borrow it only during that traversal of the maps. Try the
existing field selection, projection and restriction first. Reuse only
a completed quotation of the very same argument, never a chosen branch.
Each evaluation still uses the current map and erased evidence.
Preserve the comparison order, mode and request for a solving retry.

A slot belongs to a fixed argument, level and conversion. Globals are
fixed in that comparison. Check both the solve count and the retraction
epoch. An inner trial may undo an assignment, then reach the same count
with a different solution. Bypass the slot on operand capture or active
rewriting. Propagate failures. One hit costs a step. Keep an open term
only if the read cost more than that and another map remains. Clear
the slot on the last map. Nested comparisons have their own slots.
The four-slot bound limits references per comparison. The terms
themselves may still be large.

This extends the idea behind `Unify_faces.compare_faces` to the Glue
fallback. No evidence survives the comparison. The regular evaluator
can do this work from its current inputs and state, including in a
trial. Leave EvalJIT specialization, admission and RuntimeJIT unchanged.
This follows the owner's *Dependent JIT Language Specification v0.1*,
sections 9.4, 14.7 and 22.4.

## Evidence

The [cost study](../bench/history/2026_12_18_glue_readback/README.md)
compares three policies. A 4,096-step minimum lost 1,026,733 steps of
savings before the late assignment. Runs with cheaper reads accounted
for most hits. The retained policy reduced the cost of nine repeated
images from 3,573,292 steps to 74. At the 48th image the process
allocated 2.11 GB less in total. Two of five completed controls had
slightly higher peak RSS. Simulation still exhausts 900 million steps.

[GlueReadback.preserves](../../agda-oxide/semantics/core/unify/unify_faces.agda)
proves the two-counter guard preserves evaluation at the current map
under a stable open readback assumption. It leaves validation of that
assumption in the implementation open. The [tests](../../agda-oxide/semantics/core/unify/unify_faces_test.ml)
cover endpoint changes in four modes, solves, rollback and reassignment,
incomplete reads, observation guards, distinct branches, and a mismatch
on the second face for each pair of arguments.

## Open question

The step difference stops growing between images 56 and 180. At the
later checkpoint the process spent 2.13% fewer instructions. The
longest gap in the trace still costs over 279 million steps in both
builds. Of 66 samples there, 33 show a component test and 31 show
the exact bound needed to open a record line. How often do those walks
revisit the same input under the same solution state?
