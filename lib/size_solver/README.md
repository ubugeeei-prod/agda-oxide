# Size constraint solver

Solve the size constraints of Agda's sized types under the hypotheses of a
typing context, as Agda 2.8.0's `WarshallSolver` does. Sizes are rigid
variables, flexible variables (metavariables), constants, and ∞, each plus an
offset. The library knows nothing about terms: the caller numbers the
variables and turns the solution back into terms.

Constraints and hypotheses become edges of a graph labelled with a
comparison and an offset, which is closed transitively. A flexible variable
with lower bounds is solved to their least upper bound relative to the
hypotheses, otherwise to the greatest lower bound of its upper bounds; one
with neither stays unsolved, and the caller may set it to ∞. Solving
repeats until no flexible variable is solved, which finds constraints that
become unsolvable only once others are solved (Agda issue 2096).

The graph work is bounded. Reaching the bound raises `Resource_exhausted`,
distinct from an unsolvable problem.

The safe model proves the algebra of edge comparisons, the equality of
normalized weights for two forms of a finite bound, and agreement between
forward and reversed collection of simplified comparisons. The collection
proof covers both output order and rejection.

`Labels` gives each edge label its meaning between finite sizes, with
integer weights modelled as differences of naturals. Against that
meaning it proves that `weight` is the non-strict bound of a label,
that `label_leq` decides entailment between labels (sound, with a
counterexample when it answers `false`), that `meet` is conjunction
and that `compose` is sound. `Graphs` models a graph as a list of
edges: `insert` adds exactly the constraint of its edge,
`transitive_closure` keeps exactly the models of the graph for any
list of intermediate nodes, and a negative self-loop after the closure
rules out every assignment of finite sizes.

These are specification proofs over a model, not a refinement of the
compiled code. The model has no machine-integer overflow and no budget,
and it does not give ∞ a meaning, so edges into or out of the `Top`
node are covered only as edges between numbered nodes. `simplify1`,
the reflexive closure, `implies` and the solution strategy remain
outside the model.
