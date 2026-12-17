# 2363. Rule out pending solutions from the local meta store

In Cubical.Algebra.AbGroup.TensorProduct, deciding whether an obligation
may become decidable later repeatedly expanded a large solved proof.
A pending occurrence in the readback must name an unsolved entry other
than a type kept for generalization. Once every entry is solved or kept,
no solution can contain such an occurrence. Extra assignments preserve
this property for the current store.

Check this sufficient condition only in Cubical settlement after spending
at least 65,536 steps and at least one step per current entry since the
start or the previous survey. Scan backwards, charging one step per
complete block of 64 entries and the final partial block on success.
Stop on the first other entry and use the original occurrence test.
Frozen entries can still be unsolved. Keep the successful stamp within
one call and check both the entry count and the retraction counter
before reuse. The kept set is stable during this pass.

The conform check still runs. Function types retain their separate
retry rule. The proof in metas_checks.agda models the implication and
its preservation under assignment. It assumes that pending occurrences
refer to entries in the store. Executable tests cover fresh and frozen
entries, same-size rollback, reuse and resource exhaustion.

The [measurements](../bench/history/2026_12_17_closed_meta_store/README.md)
include the higher memory cost of the still incomplete TensorProduct
run. Investigate expansion in the termination check separately.
