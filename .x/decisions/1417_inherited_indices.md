# Generalize indices over the slots left by a split

In [Level.Primitive](https://github.com/graded-type-theory/graded-type-theory/blob/fbe73619ae020bee2ca5caabf97903d1eef5df7d/Definition/Typed/Properties/Admissible/Level/Primitive.agda#L288)
a helper in a where block has a written signature. Its variable Γ
has type `Cons _ _`. Both indices should become implicit parameters
before Γ. A split defined a slot, so neither metavariable was applied
to the entire context. Comparing the argument count to the context
depth missed them and the opaque declaration failed.

When the obligation shares the original bound slots at the same depth,
also recognize the arity used by the generalization telescope. Keep the
existing checks on deeper obligations and reject types that mention a
binder inside the signature. Reapply solved variables through
`Context.meta_term` so that defined slots are skipped consistently.
The checks on signatures of opaque and abstract definitions are unchanged.
Generalization across different captured scopes stays outside this rule.

[Native regressions](../../agda-oxide/semantics/elab/constraints/generalization_test.ml)
instantiate an inherited index at zero and one and reject both crossed
arguments. A separate negative control forbids a local universe level
from escaping. [Replay and costs](../bench/history/2026_12_15_inherited_indices/README.md).
