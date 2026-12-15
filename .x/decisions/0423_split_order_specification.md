# Split order specification

[0419](0419_split_fields_in_place.md) fixed agx accepting
`h x (checked false) ≡ false` by `refl` where pinned Agda 2.8.0 leaves
the call stuck. The fix changed where a split constructor's field
patterns go. This record specifies why that choice matters only for
open calls.

[`clauses.agda`](../../agda-oxide/semantics/elab/clauses/clauses.agda), module
`SplitOrder`, models clause compilation as a matrix whose rows are the
remaining clauses, each with its pending (pattern, value) pairs.
Evaluation splits at the leftmost constructor pattern of the first row.
In the `in-place` mode, which is Agda's, the field pairs of a split
constructor take its place. In the `append` mode, which was agx's
earlier behavior, they go to the end of the row. A neutral value at a
record constructor pattern is eta-expanded into neutral fields, and a
neutral value at any other constructor pattern makes the call stuck.

The module proves or computes:

- `closed-first-match`: on closed arguments, evaluation in either mode
  returns the first clause whose patterns all match, unless it runs out
  of fuel. The split order cannot change the result of a closed call.
- `open-stuck`, by computation: the in-place order leaves
  `h x (checked false)` stuck, as pinned Agda does.
- `open-append`, by computation: the append order reaches the last
  clause, which is the reduction agx used to make.
- `known-field`, by computation: once the record field is a
  constructor, both orders reach the last clause.

Assumptions and omissions: constructors are numbers, and every row
carries its own copy of the argument values, which the model assumes
agree across rows. The model omits types, absurd, literal, dot, and
copatterns, `with`, and the case-tree data structure that `clauses.ml`
builds. `closed-first-match` gives no fuel bound, so it does not prove
termination. The worked examples use explicit fuel. This is a
specification of the split order. It is not a refinement proof of
`clauses.ml`. The owned fixtures `split_order_fields.agda` and
`split_order_stuck.agda` are the executable conformance checks against
both checkers.
