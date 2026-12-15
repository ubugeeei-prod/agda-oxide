# 1216. Check the nested patterns in Poset.Mappings

Two independent failures in Cubical f92da774 blocked
`Relation/Binary/Order/Poset/Mappings.agda`.

At 281:27 the map from one embedding to another takes a point and
a fiber. In `λ x ((a , pre) , fiba) → …` the fiber is a Σ whose
carrier is the first projection of an unknown embedding. The inner
constructor is overloaded. Choosing it before the expected equality
determines the embeddings fails.

In [expression.ml](../../agda-oxide/semantics/elab/expressions/expression.ml),
defer a Cubical lambda whose unannotated pattern has this projected
carrier. Recognize the pattern alone or after one plain explicit
binder. In the grouped case instantiate the codomain at a fresh
variable. The existing postponed lambda check revisits the original
syntax in its scope. It still checks the constructor, relevance and
body, even when the carrier remains unknown at the final attempt.

At 581:13 and 675:13, the clauses for `fst (fun₀ x [ y ])` and
`snd (fun₀ x [ y ])` share a quotient constructor pattern. The
ordinary clauses define the result on paths and squares. The mixed
clause planner could group the projections with parentheses around
`[ y ]`, but the bare mixfix tree failed the capture guard.

In [copatterns.ml](../../agda-oxide/semantics/elab/clauses/copatterns.ml),
compare operator names, the original first part and all arguments
recursively before grouping fields. Visit the first part and every
argument when checking for shadowing. Charge each operator visit to
the existing budget. Keep the complete pattern for the ordinary split
and the projection lambda for field coverage. Applications and sections
remain outside the new grouping rule.

[OperatorPattern](../../agda-oxide/semantics/elab/clauses/copatterns.agda)
proves the computation equations on both branches of a small example.
The proof concerns those equations only. The
[pattern binder tests](../../agda-oxide/semantics/elab/expressions/expression_test.ml)
and [mixed clause tests](../../agda-oxide/semantics/elab/clauses/copatterns_test.ml)
exercise the executable rules. A field name reused as an argument
binder still triggers the conservative capture guard, and grouping
still requires identical binder spellings.

[Oracle checks and costs](../bench/history/2026_12_14_poset_patterns/README.md)
