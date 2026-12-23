# 1237. Transport a dependent field along a recursive field

In Cubical.Data.DescendingList.Examples, concatenation uses a path
between finite multisets and descending lists. Conversion of the
two reflexivity proofs needs to observe a list constructor under
transport. A fixed element type and order still leave a nontrivial
transport on a variable tail.

Extend the [unary rule](1009_unary_transport.md) in
[PointTransport.transport_constructor](../../agda-oxide/semantics/core/eval/eval_point_transport.ml)
following Agda 2.8.0's `compData` and `defineTranspFun`. For a point
constructor `cons x xs p`, keep the first field when its domain
transports identically. Instantiate the remaining telescope with that
value. Let `D` be the middle domain and `P` the final domain as a
function of the middle field. At extent zero use these two lines.

```agda
fill i = primTransp (λ _ → D) (primINeg i) xs
result = cons x (fill i1) (primTransp (λ i → P (fill i)) i0 p)
```

At i0, the full extent gives back xs, so p has the required initial
type. At i1 the extent is zero and the final domain is indexed by
the transported tail. Capture the actual environment of the last
binder. The two universe levels come from their respective arrows.

The outer parameters must be bare global constants. Require relevant,
unerased fields, closed middle and final domain levels and a direct
result headed by the datatype at its parameter arity. Keep rewriting
and operand capture outside this reduction. The middle domain must
have the same datatype head. Require a saturated indexed datatype
with at most 32 arguments and the tail as its final argument for P.

Only the middle field can recurse through this rule. The transport on
the indexed family stays neutral. The interior filler has symbolic
extent and cannot enter the extent-zero branch. Count the nested
evaluation against the existing depth and step budgets. The
[scaling control](../bench/history/2026_12_14_descending_list/README.md)
still shows superlinear work. Sharing the observations of long tails
without losing freshness or budget accounting remains open.

The [executable tests](../../agda-oxide/semantics/elab/driver/elab_test.ml)
include a cubical proof of the constructor equation for an arbitrary
tail, checked independently with Agda. It specifies the computation.
Refinement of closure capture and evaluator scheduling remains open.
