# Follow supplied functions through INLINE application

At standard library revision `2a5a0dec0`, the definition of `Tries⁺`
applies `Tree⁺` using `Function.Base._$_`. The generic argument position
of `_$_` has unknown polarity. Inspecting it directly rejected the
recursive field of `Trie⁺` at `Data.Trie.NonEmpty` line 59.

When a saturated INLINE clause applies its final two variables to each
other, inspect the resulting application with the ordinary occurrence
graph. Both variable orders work. No earlier parameter occurs in this
body. Keep the original head's arguments, the operand, trailing arguments
and any pending eta expansion in order. Each expansion removes a call
without duplicating terms. Charge a checker step for every clause node
inspected. Require an accessible definition outside the current group
with no projection role or rewrite rules.

Agda 2.8.0 and agx agree on positive nested boxes, reverse application
and trailing arguments. Both reject negative parameters in either order,
a negative lambda, and application via unmarked or abstract definitions.
The safe `InlineApplication` witness checks a nested field by reflexivity.
Positive lambdas such as `apply (λ X → Box X) D` still require beta
reduction beyond this rule. Agda accepts this case and agx rejects it.

The pinned `Data.Trie.NonEmpty` and `Data.Trie` roots now check 110
and 78 definitions respectively. Both previously stopped at the same
positivity error.

[Paired application checks](../bench/history/2026_12_12_inline_application_positivity/README.md)
