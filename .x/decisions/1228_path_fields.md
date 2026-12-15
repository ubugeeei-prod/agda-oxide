# Check dependencies of path clauses in CumulativeHierarchy

Two independent checks blocked Cubical's cumulative hierarchy. First,
the path clause for membership names the previously checked point
`A ∈ sett X ix` as an argument of `⇔toPath`. Its first projection is
needed to type the pair pattern in the following do block. Second, a
local recursor passes an interval application of a path field to
`elim`. The endpoints are applications of variables.

## Dependent argument

Reuse the completed branches recorded for a direct, non-indexed path
split. When instantiating the dependent codomain of a written operand,
require a saturated call to the same unsealed owner and a direct
constructor of the same datatype with the exact field count. Evaluate
one completed leaf with the actual parameters, fields and aliases.
Leave a missing branch or another split neutral. The owner's definition
is still absent, so evaluating the leaf cannot unfold that owner again.
Keep the actual argument in the elaborated term. Termination and
with-abstraction retain their restriction to generated with-functions.

The [expression tests](../../agda-oxide/semantics/elab/expressions/expression_test.ml)
compare an abstract field and a natural field. Agda 2.8.0 with
`--double-check` and all four Ag2O evaluation modes accepted the second
projection and rejected the first, a function in place of a natural,
a hole, the wrong constructor and an incompatible point boundary.
A separate cyclic exploratory input stayed blocked in Ag2O. The upstream
run was stopped after 25 seconds and supplies no oracle verdict.

## Termination

For a direct variable `p : f x ≡ g y` with a single ordinary application
on each rigid endpoint, preserve the head of `p i`. The surrounding
constructor is the source of descent. Inspect the interval argument and
both endpoints for calls as before. Leave computed paths opaque.
This extends [the field comparison](1136_projected_descent.md).

Agda and Ag2O agree on three accepted programs and four rejections,
including a recursive call inside the interval argument. The previous
checker rejected all three positive cases. The
[Agda model](../../agda-oxide/semantics/elab/datatypes/termination.agda) proves
a depth decrease for the corresponding tree with propositional endpoint
equations. It does not prove the general termination algorithm.

[Measurements and package results](../bench/history/2026_12_14_cumulative_hierarchy/README.md)
cover both changes. General evaluation of partially checked definitions
remains outside this rule.
