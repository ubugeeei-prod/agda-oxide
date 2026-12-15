# Abstract simultaneous with-expressions from the result out

Agda's [with-function construction](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/With.hs)
uses a right fold over the expressions. When abstracting `with f x | x`,
replace the later `x` in the goal first. The original `f x` need no
longer occur. Earlier substitutions also transform the types of the
later parameters and their equation witnesses. Keep the expressions
themselves in the parent context until their turn.

This surfaced in a discarded proof draft for the [sealed index
policy](1457_sealed_indices.md). For a function with `f true = false`
and `f false = false`, the goal `f (x < y) ≡ false` was provable
directly by reflexivity in each branch of `with x < y | x` in Ag2O.
Agda rejected that ordering. Reversing the scrutinees and patterns
was accepted by both. The issue is a difference in which subterms are
abstracted. The proposition itself holds for every input.

At 947ea080, 21 reduced inputs covering repeated and nested terms,
equations and dependent parameters matched Agda 2.8.0 with
`--double-check` in all four evaluator modes. This corrects five
false rejections and five false acceptances. Core and elaboration
passed 2,137 named tests. A reference check of 49 standard library and
20 owned semantics files selected by `with .+ \| ` passed.

[Costs and open questions](../bench/history/2026_12_15_with_order/README.md)
