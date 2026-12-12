# Check a trailing operator section as a function

The expression `step ∘_` is checked like `λ g → step ∘ g`. For the
standard library's subset relations, the expected type gives both
`g` and the result an implicit argument for the element of the list.
Check the operator application under the section binder so that this
implicit argument can instantiate both functions. The spelling of the
operator remains in scope for the written operands.

This extends the checked section path to the last open hole. It leaves
inference without an expected function type and explicit applications
of `_∘_` unchanged. It refines [decision 0076](0076_operator_grammar_and_sections.md).

Agda 2.8.0 with double checking accepts the section and its expansion,
and rejects the partial application `_∘_ step`, a wrong output index
and an erased section operand used at run time. Native tests agree.
Agda accepted `Data.List.Relation.Binary.Subset.Setoid.Properties` with
`--double-check --ignore-interfaces`. The native checker advanced from
line 83 through both pairs of composition sections to line 174, where
the pattern variable ⊆ is taken as the head of an operator application.

[Paired measurements](../bench/history/2026_12_12_trailing_sections/README.md)
record the additional work of checking a trailing operand.
