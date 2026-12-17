# Avoid rereading fields to retry a stable data constructor

After [the pruning change](2380_constructor_pruning.md), checking
Cubical.Algebra.AbGroup.TensorProduct reached obligation settlement
inside ⨂assocIso-ret. Three open entries prevented the global store
check from certifying closure. Looking for any of them in the two
fields of the tensor sum normalized large eliminator proofs and
exhausted the remaining 28.9 million steps.

After the current type comparison fails to recover a type, ask whether
repeating it could help. Session.type_of always returns None for a
constructor. Solving a field cannot change a stable constructor head.
Only eta records can acquire typed field obligations through this route.
Exclude a defined non-record datatype from this retry scan. Keep the
full scan under operand capture or active rewriting. The erasure
obligation, record adoption and final check for unsolved entries still
run independently. The general solution_has_meta operation is unchanged.

The regression first solves the hidden tree in a witness, then fixes
the height by its second index. All four evaluators now fit a 3,000
step budget that previously failed. An undetermined leaf remains an
error. Agda 2.8.0 and all four modes agree on the positive example,
an undetermined argument, a different constructor and heights 0 and
14. The [model](../../agda-oxide/semantics/elab/constraints/metas_checks.agda)
checks that trimming inert retries preserves the order of informative
visits and erasure checks. It assumes the head classification and does
not establish a refinement theorem for the evaluator.

[Control samples and resource boundaries](../bench/history/2026_12_17_data_constructor_retries/README.md)
cover this change. Record field comparisons in ChainComplex.Homology
still reach the step limit.
