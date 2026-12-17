# Check earlier point equations below path composition

In Cubical.HITs.Bouquet.FundamentalGroupProof the first face of
`looping (invr g i)` compares the right cancellation law with
`looping g ∙ looping (inv g)`. Composition is still waiting for
its interval argument. The inverse clause already says
`looping (inv g) = sym (looping g)`, but the whole definition
must remain opaque until all its clauses have been checked.

Keep [direct point replay](2385_point_endpoints.md) first. After
both ordinary comparisons fail and no direct replay applies, look at
a path with the same defined head on both sides. Only the immediate
application arguments of the expected endpoint can change. Each
replayed call must select the current owner, its exact rigid prefix,
a previously checked constructor of this split and the correct number
of fields. Past bound aliases the tree must already reach a body.
Rebuild the application in the same order and run typed conversion
again. Never invoke this rule recursively or publish a partial tree.
The existing seal, rewriting and operand capture exclusions still apply.

The [small algebra](../../agda-oxide/semantics/elab/clauses/point_endpoints.agda)
shows that interpreting an inverse inside an arbitrary binary operation
preserves that expression. The evaluator and its scope checks are
covered separately by executable tests. Agda 2.8.0 and all four modes
agree on twelve probes, including both orders, a wrong inverse, a
swapped pair and recursive calls, and on the previous 22 point probes.
A second reduction importing the real Prelude and GroupoidLaws passes
with the original composition and rCancel.

[Control measurements and step limits](../bench/history/2026_12_17_composed_endpoints/README.md)
include the CPU increases. A call further below the head can still
require a different conversion rule.

The first full-module trial went past both cancellation clauses but
stopped at the implicit carrier of `base` in `pathover` at line 140.
No coverage entry is claimed for the whole module.
