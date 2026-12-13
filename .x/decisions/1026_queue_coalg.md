# Resolve queue descriptions and coalgebra indices

For inferType on a reflected tactic hole, keep the origin of its
withheld type. When unify supplies a sort in that same context, register
the ordinary typed metavariable obligation on the still unknown result.
An incorrect index or a term passed as a type must fail. In catchTC an
abstract head blocked on its own sealed definition cannot start reducing
within the trial. Inspect its arguments as neutral to detect a rigid
variable outside the permitted scope. Leave indirect blockers and
unsettled constraints alone. An experiment carrying nested constraints
out to the enclosing trial still failed on Lattice.Base and was removed.

For a coalgebra chain, the successor equation applies a function that
matches an eta record. Under full application, one irrefutable record
split followed by variable aliases can expose a fixed datatype head.
Follow at most one ordinary transparent alias for notation such as
Σ-syntax. Do not inspect sealed functions or use this rule during
rewriting. A non-eta record or a real choice of constructors keeps the
unknown head. The usual inversion and type comparison still run.

[Results and remaining cases](../bench/history/2026_12_13_queue_coalg/README.md)
include checks of the original roots and of both negative controls.
