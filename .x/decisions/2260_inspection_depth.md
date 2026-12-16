# 2260. Bound the depth of repeated lambda inspections

GroupPath compares the same two closures under several eliminations
during lossy unification. The binder level remains constant while the
stack gets deeper. The old depth key discarded successful reads even
with thousands of frames still available.

Keep the existing key for shallower or equal entries. For a deeper
entry in lossy inference, require room for the previous traversal and
256 extra frames for the bounded capture probes. Preserve binder,
code, level and environment checks. The entry belongs to one read-only
inspection and the enclosing replay flag is monotone. Solving still
does its own walk.

Term.enter checks the hard limit on every frame. At each multiple of
256 it also records the top of the new block in the evaluation scope.
The initial block ends at 255. Because entry advances by one frame,
every visited depth lies below or at this running upper bound.
When saving a read, subtract the starting depth and allow at least
255 frames. When consuming it deeper, propagate the translated bound
to the parent before it can save its own read. Unrelated earlier peaks
can make the bound too large, causing an ordinary cache miss. Restoring
the depth and rolling back a trial must never lower the bound.

The InspectionDepth model proves the arithmetic of translation,
reservation and composition given a valid bound. Executable tests
cover block transitions, transitive reuse with one frame missing,
different captures, the step budget and the hard depth limit.
The [measurements](../bench/history/2026_12_16_inspection_depth/README.md)
include the cost of tracking depth on inputs with little reuse.
The complete GroupPath module still exhausts its default budget.
