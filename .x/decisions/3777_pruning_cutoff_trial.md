# Measure the cost of stopping optional pruning early

A neutral argument can be discarded only after finding a rigid
occurrence of a variable missing from the result. In agda-unimath's
Pisano periods the search itself exhausted the remaining steps at
190:11 after the [sparse pattern change](3776_pending_pattern_calls.md).

Try retaining the argument when this search takes too long. Check the
fuel spent at each visit, immediately after charging the visit. At
8,192 steps restore the entry depth and answer that no witness was
found. Keep the work charged. Apply this only to optional argument
pruning in unique mode with retained calls outside Cubical. Leave
the full occurrence query and global exhaustion unchanged.

A shared binary tree of depth 16 exceeded 10,000 steps on the old
path. The trial stayed below that bound even with a witness after
the tree. It still pruned with a witness before the tree. The full
query found the late witness and a 500-step global budget still
raised exhaustion. All four evaluators passed these checks in the
446-case unification suite.

Do not ship the cutoff alone. The package replay crossed the
external memory guard before returning a verdict. Can the next
renaming keep solved calls in scope without expanding their proofs?
Leave the file out of the checked count.

See the [control measurements](../bench/history/2026_12_23_pruning_cutoff_trial/README.md).
