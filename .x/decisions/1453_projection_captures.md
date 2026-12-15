# Compare a solved projection with a captured variable

A solved metavariable can select a single rigid variable from its
application spine. During direct conversion, check for a closed lambda
chain of exactly the supplied arity ending in that variable, with at most
32 binders. Charge the traversal to the local graph budget. Other cases
continue through ordinary comparison.

A trial can roll back the solution. Never publish equality evidence for
the enclosing graph pair after a successful projection, including when
the use was nested. Shared spine probes and the general capture check
remain independent of current solutions.

The 250 native unification cases include rollback. Agda 2.8.0 and all four
Ag2O modes checked the 1,115 definitions in unify.agda, including the
selection specification, and agreed on a small 15-definition example
and its wrong-variable mutation. The specification concerns projection
selection only. The example's minimum successful step budget fell from
86,718 to 29,384. See the [package comparison](../bench/history/2026_12_15_projection_captures/README.md).
