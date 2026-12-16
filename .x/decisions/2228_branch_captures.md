# Follow unchanged captures through one recursive pattern lambda

In graded-type-theory at fbe73619, Agda 2.8.0 accepts
`Graded/Erasure/Extraction/Properties.agda`. At 8d89c4b1c the checker
rejects line 120 because a lifted pattern lambda appears to observe an
outer index. Its only use is to pass that index back to the recursive
helper in the same position.

Extend the [unused capture analysis](0968_unused_captures.md) by one
bounded case. Match the captured prefix against the callee's binders
and require one remaining binder split on the final argument. Inspect
the branch with its caller as the only permitted return edge. Charge
each binder visit. An argument can be ignored only if both edges keep
its slot and neither the clauses nor their type dependencies need it.
Keep sealed definitions, builtins and rewriting outside this rule.
Longer cycles remain conservative.

The [specification](../../agda-oxide/semantics/core/unify/unify_variance.agda)
proves the reduced equality by reflexivity. Pinned Agda double-checked it.
Both reduced positives passed in Agda and all four processor modes.
All five checks rejected four variants reading the capture in the base
case, directly in the branch, under a successor or inside a nested lambda.
A kernel test also swaps each edge separately and seals the branch.
The release core, elaboration and accepted/rejected upstream fixture
aliases passed 3,012 named cases. See the
[paired measurements](../bench/history/2026_12_16_branch_captures/README.md).

The original source now reaches a separate inference failure at 452:109
in `liftSubst _`. It remains outside the package acceptance count.
