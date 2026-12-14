# Give size-solver edge labels a meaning

[`size_solver.agda`](../../lib/size_solver/size_solver.agda) proved
the comparison algebra and the collection of simplified constraints,
but the label operations of
[`size_solver.ml`](../../lib/size_solver/size_solver.ml) and the graph
had no model. The solver's inconsistency reports rely on both.

## Model integer weights as differences

An edge `X --(R, w)--> Y` means `X R Y + w`. The implementation
computes weights with machine integers, including `w - 1` and
`w + 1`. The model writes a weight as `p ⊖ n` with natural `p` and
`n` and states `x ≤ y + (p - n)` as `x + n ≤ y + p`. The arithmetic
needs only natural-number lemmas, and there is neither truncation
nor overflow. A strict label is the non-strict label of the successor.
`edge-of-constraint` shows that `edge_of_constraint` is exact under this
meaning.

`Labels` follows `weight`, `negative`, `label_leq`, `meet` and
`compose` case by case and proves these statements for all finite sizes.

* `weight-sound`: a label holds exactly when its weight holds as a
  non-strict bound.
* `self-loop`: a self-loop holds exactly when `negative` is `false`.
* `label-leq-weight`: every case of `label_leq` compares weights.
* `label-leq-sound` and `label-leq-complete` give `label-leq-exact`:
  `label_leq l l'` is `true` exactly when `l` entails `l'`. A `false`
  answer comes with sizes that satisfy `l` and violate `l'`.
* `meet-sound`: `meet` is the conjunction of two parallel edges.
* `compose-sound`: following two edges gives an entailed edge,
  including the loss of one unit for two strict edges.

## Model the graph as a list of edges

`Graphs` keeps one edge per pair. `insert` meets an existing label with
the new one, as the Hashtbl version does. `transitive_closure` reads
the node list once and, for each intermediate node, inserts the
composites read from the graph before the step.

* `insert-sat` and `insert-all-sat`: insertion adds exactly the
  constraint of the inserted edges.
* `closure-sat`: the closure has exactly the models of the original
  graph, for any list of intermediate nodes.
* `closure-negative-loop`: a negative self-loop after the closure
  rules out every assignment of finite sizes. This justifies the
  negative-loop errors of `hypothesis_graph` and `constraint_graph`.

## Evidence and gaps

Agda 2.8.0 checks the file with `--safe --without-K --double-check`,
and ag2o checks it with `--safe` in each evaluation mode.
A [native test](../../lib/size_solver/size_solver_test.ml) runs the
strict-composition case of `compose-sound` against the compiled solver:
`X < Y`, `Y < Z` and `Z ≤ X + 1` are inconsistent, and `Z ≤ X + 2` is not.

These are specification proofs over a model, not a refinement of the
compiled code. The valuation assigns finite sizes only, so ∞ and the
`Top` node have no meaning of their own. The model has no work budget.
It also omits machine-integer overflow: the implementation adds
caller-supplied offsets with `int` arithmetic. `simplify1`, the
reflexive closure, `implies` and the solution strategy remain outside
the model.
