# 3022. Retry dependent constructor choices after a recursive split

A partially applied constructor can depend on a motive blocked by
a recursive call. For an unguarded equation against a datatype,
look for an explicit function returning that same motive at its
fresh variable. Require a variable in the first scrutinized slot
of the pending call. Follow at most one helper forwarding the
enclosing context in order. Retain every constructor obligation
until the ordinary group checks settle it.

Five positive and nine negative probes matched double-checked
Agda 2.8.0 in every evaluator. Missing or ambiguous arguments,
earlier unsolved branches and nondecreasing recursion still fail.
Can this also handle the remaining modality examples within budget? See the
[measurements](../bench/history/2026_12_21_recursive_motive/README.md).
