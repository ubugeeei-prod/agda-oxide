# Proof assistance

Use bounded dependent function introduction and assumption search. Expected-type
cursors carry the type checker's typed local context; candidate checks use its
ordinary conversion rules. Completed definitions are checked again before
solutions are published. An arbitrary callback cannot install an unchecked
proof.

Preserve source names for open goals, skip anonymous or shadowed assumptions
that cannot be rendered, and generate fresh lambda names without capture.
Recheck a rendered identity as source in tests. Search, goal count,
type-checking work, depth, and rendered output are bounded. No candidate found
is not a proof of uninhabitedness.

Goals at function bodies, lambda chains, and checked constructor clauses are
guided. General application search, metas, rewriting, equality reasoning,
interactive goal state, and the rest of Agda remain unfinished. The safe
candidate model does not refine the search, renderer, or executable type
checker.

## Hole synthesis

`synth.ml` searches at one goal with Mimer's costs: locals, constructors of
the goal's datatype, record constructors, definitions in scope whose result
has the goal's head, introduction, and absurd lambdas, deepening a cost bound
within a step budget. It proposes source text; `fill.ml` splices each proposal
into the document and keeps only those whose whole edited document checks,
with every other goal an opaque constant. `fill.agda` proves that the filter
publishes only accepted proposals, in order, within its recheck budget.
