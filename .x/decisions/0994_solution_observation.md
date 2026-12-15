# Observe unsolved metas without constructing a solution term

A [projected line](../bench/history/2026_12_13_projected_demand/README.md)
in InducedAbGroupEquiv is opened at its fresh point, but also escapes
in a neutral transport. Later reads include constructing an auxiliary
type and settling a solution. The first needs syntax. The second only
asks if any metavariable still counts as unsolved. A later application
can select a different interval point, so retain the ordinary closures.

Share the value traversal from [0993](0993_transport_parent.md).
Look for a flexible head after quotation forcing. The blocker of a
stuck call is absent from its syntax. Its arguments can still contain
metas. As in Session.term_has_meta, skip binder tactics, open the body
under a fresh rigid and ignore generalizable variables retained by the
session. Only use this path in cached and native evaluation without
rewrites or operand capture. Keep the original conversion, sort,
erasure, adoption and scheduling decisions.

Use the ordinary per-read identity table and level checks to avoid
repeating a traversal on a shared value. A private marker means the
whole visit found no matching meta. Publish it on normal completion
only. A witness returns immediately. No observation survives the
query. The [executable cases](../../agda-oxide/semantics/core/eval/eval_test.ml)
exercise this lifetime, solutions, sharing, binders, spines and levels.
The syntax oracle remains in reference and projection evaluation.
The [conversion loop](0992_conversion_samples.md) in the following
declaration is a separate problem.
