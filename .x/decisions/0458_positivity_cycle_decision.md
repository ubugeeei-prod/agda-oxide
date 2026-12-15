# Decide the positivity cycle rule by bounded reachability

[Decision 0444](0444_mutual_positivity_cycles.md) characterizes a bad mutual
block: some ⊖ edge lies on a cycle, so its target reaches its source. A fix
needs a procedure that decides this without depending on the order in which
the definitions are checked. This record gives one and proves it correct on
the model.

[`positivity.agda`](../../agda-oxide/semantics/elab/datatypes/positivity.agda), module
`Decide`, takes a block as a list of arcs `(a , b , o)` over nodes with
decidable equality, each listed in `nodes`. Arcs labelled ∅ are not edges.
`reach? k a b` asks whether b is reachable from a in at most k edges.
`rejects` asks, for each ⊖ arc a → b, whether `reach? (length nodes) b a`
holds. It proves:

- `reach?-sound`: a `true` answer gives a walk.
- `complete`: every reachable node is reached within `length nodes` edges.
  `shorten` cuts every loop out of a walk, and `unique-bound` shows that a
  walk that leaves no node twice has at most `length nodes` edges.
- `rejects-sound`, `rejects-complete`: `rejects` is `true` exactly when some
  definition occurs in itself through a walk labelled ⊖, the property of
  0444. `accepts-sound` restates the accepting direction.
- `Examples`: the block of 0444 is rejected by evaluation, and a block whose
  ⊖ arc leaves the cycle is accepted.

The bounded search is a reference, not a recommended implementation. A
strongly connected component computation decides the same property in
linear time and must agree with `rejects`. The model keeps the omissions
of 0444: parameters and their `info.positive` flags, indices, records, and
how arcs are read off constructor types. This is a specification proof
about the model. It is not a proof about `positivity.ml`, which still uses
the order-dependent check at this commit. Conformance cases belong with the
positivity fix.

## Conformance test

The fix landed in `7419ee6b`
([0492](0492_mutual_strict_positivity.md)). `positivity.ml` now computes
strongly connected components once per mutual group. The
`positivity_test.ml` case "should decide mutual blocks as the reachability
model" runs `Examples`. The block of 0444 is rejected with its two
declarations in either order, and the block whose ⊖ arc leaves the cycle
is accepted. Pinned Agda 2.8.0 gives the same three answers. This is a
conformance test on three blocks, not a proof that the component
computation agrees with `rejects`.

## Agreement with components

`Graph.Components` takes a labelling of the nodes that meets the
specification of strongly connected components: two nodes share a label
exactly when each reaches the other. Its check, `rejects-components`,
rejects a ⊖ arc whose two ends share a label, as `cyclic` does in
`positivity.ml`. `agree` shows that the two checks give the same answer on
every arc: a ⊖ arc a → b already reaches b from a, so a and b share a
component exactly when b reaches a. `components-agree` concludes that
`rejects-components` equals `rejects`.

`Graph.Representative` gives one labelling that meets the specification.
A node's label is the first listed node that it reaches and that reaches
it. `same` and `merged` prove the specification, and
`representative-agrees` instantiates `Components`. `Examples` evaluates the
component check on both example blocks and gets the same answers.

The model does not prove that Tarjan's algorithm in `positivity.ml` meets
the specification. That is the standard correctness result for the
algorithm and is assumed here. The `positivity_test.ml` case "should label
components as the component specification requires" checks the
assumption exhaustively on small graphs. For every directed graph with one
to four nodes, self-loops included (66,066 graphs), `Positivity.components`
gives two nodes the same label exactly when each reaches the other. That is
a bounded conformance test, not a proof. This is a specification proof, not a
refinement proof about `positivity.ml`.
