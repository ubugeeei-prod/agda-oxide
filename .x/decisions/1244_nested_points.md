# 1244. Reduce a nested point in a path boundary

At line 54 of Cubical.Experiments.IsoInt.Base, the left endpoint of
`suc-pred z` is `suc (pred z)`. Applying `toS¹` to that endpoint
runs the completed `suc` clause. Its result `toS¹ (pred z)` remains
blocked because the definition is still being checked. The written
right hand side at the endpoint reduces to `toS¹ z`.

Extend [recursive path splits](0695_recursive_path_splits.md) by
one step in [Clauses.check_boundaries](../../agda-oxide/semantics/elab/clauses/clauses.ml).
Inspect both sides just before ordinary equality checking. Require
a direct unary split for the current owner and a call blocked on
that same unfinished owner. The point must belong to the split
datatype and carry a single bare variable. Consult only the branch
table already populated for that split.

The exact branch binds slot zero, then calls the same owner on
slot zero. The first read fetches the constructor field. The binding
puts that field first again, so the call receives the field. Rebuild
that call once and charge it to the existing budget. Other trees
remain blocked. Skip the rule during rewriting and operand capture
and for sealed definitions. No partial case tree is installed. Both
endpoints still require equality and the original calls must pass
termination checking.

[UnaryPoint](../../agda-oxide/semantics/elab/clauses/clauses.agda) models
the two slot reads and proves the nested equation from a completed
inner clause. The [tests](../../agda-oxide/semantics/elab/clauses/clauses_test.ml)
exercise the compiled tree, both orientations, mismatching point
bodies and termination failures. Verifying that the implementation
selects exactly the modeled branch remains open. The rule handles
one additional point. With three nested constructors the example
`inc (dec (inc x)) ≡ x` still fails while Agda accepts it. A split with
additional owner arguments would also need to preserve their
refinements across the second call.

[Independent checks and measurements](../bench/history/2026_12_14_nested_points/README.md)
