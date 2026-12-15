# Check inverse laws after their maps at singleton domains

The [indexed multicategory](https://github.com/agda/agda-categories/blob/02be9337ad5bf0dedae84cefd58b11f25b18855a/src/Categories/Multi/Category/Indexed.agda#L29-L30)
builds an inverse between a product of units and unit. The two maps
can still be placeholders when the checker encounters the inverse law.
Checking reflexivity then leaves a postponed equation between
`(p .fst , p .fst)` and `p`. Retrying it without the product type loses
the information that both projections inhabit a singleton.

In the [application planner](../../agda-oxide/semantics/elab/expressions/heads.ml),
remember whether a constrained operand precedes a waiting lambda. When
the explicit input of such a lambda is a singleton by the existing
eta test, let it wait for that operand. Keep the original order in the
final application. Every argument still goes through the usual checker.
Neither conversion nor the representation of postponed equations changes.

[Regression tests](../../agda-oxide/semantics/elab/expressions/heads_test.ml) cover
both projections, a two-element type, a record without eta and a missing
proof. [Measurements](../bench/history/2026_12_14_singleton_laws/README.md)
cover the unmodified source and a control with explicit carriers.
Retaining the common type of arbitrary postponed equations remains open.
