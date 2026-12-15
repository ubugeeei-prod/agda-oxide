# 1207. Retain the length witness after refining a list

TypeTopology db9692d2 defines a vector as a list paired with a proof
of its length. In `MLTT/List.lagda`, matching `in-head` in `delete`
determines the list to be `y ∷ xs`. The length witness remains free.
At 288:47 the hidden argument of `refl` was stuck on an equation of
the following form, where `v` names the wildcard vector.

```text
?m 𝓤 X y ((y ∷ xs) , pr₂ v) xs = 0
```

Passing this entire pair to a new metavariable makes its argument list
impossible to invert as a pattern. The other arguments already give
the head and tail. Passing `pr₂ v` for this slot retains the dependent
witness and makes the implicit length inferable. The next clause for
`in-tail` needs the same treatment.

Extend [Context.meta_term](../../agda-oxide/semantics/elab/scope/context.ml)
to choose the second projection when the first field is a constructor
with arguments and the second is exactly the second projection of
the same slot. As in [decision 1192](1192_point_refinement.md), only
choose arguments for a fresh metavariable. Keep whole arguments for
existing metavariables, nullary constructors and projections of other
slots. Leave index refinement and its eta and relevance checks intact.

[ListRefinement.rebuild](../../agda-oxide/semantics/elab/scope/context.agda)
proves reconstruction of the dependent pair given the equation for its
first projection. The proof covers a list and an arbitrary family of
witnesses. It leaves the general correctness of metavariable inversion
open. [Context tests](../../agda-oxide/semantics/elab/scope/context_test.ml)
inspect the argument directly. [Index tests](../../agda-oxide/semantics/elab/constraints/indices_test.ml)
exercise inference and rejection after splitting.

[Oracle checks and cost comparison](../bench/history/2026_12_14_list_refinement/README.md)
