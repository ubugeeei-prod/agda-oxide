# Infer the remaining context after matching its partner

[Graded Type Theory](https://github.com/graded-type-theory/graded-type-theory/blob/fbe73619ae020bee2ca5caabf97903d1eef5df7d/Definition/Typed/Size.agda#L40)
uses a pair of contexts. A split determines the second context to be
empty or extended. The first context is still a projection of the
original slot. Passing the whole value to the hidden parameters of
`size-»` or `size-⊢` leaves a constructor inside the argument list.
Inverting this list to solve a metavariable can then fail.

When creating a metavariable, pass just the first projection for
this slot if it still projects the slot itself and its partner is
a constructor. An empty context has no arguments. An extension has
its arguments in the surrounding split. Keep the arguments of existing
metavariables and leave the [opposite orientation](1207_list_refinement.md)
unchanged. No change to matching, eta admission or constraint checking.

[RightRefinement](../../agda-oxide/semantics/elab/scope/context.agda) proves
reconstruction for a pair containing an empty or extended list. This
is a model of the two shapes. Proving the fresh metavariable rule
for arbitrary dependent records remains open. [Slot tests](../../agda-oxide/semantics/elab/scope/context_test.ml)
check existing metavariables and projections of a different slot.
[Source tests](../../agda-oxide/semantics/elab/constraints/indices_test.ml) reject
a forced empty first context. See [checks and costs](../bench/history/2026_12_15_context_pairs/README.md).
