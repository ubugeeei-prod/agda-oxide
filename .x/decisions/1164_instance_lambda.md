# Wait for an instance that determines a lambda's type

In agda-unimath's composition operations, a proof over four objects
uses another proof over three morphisms. The inner argument has type
`iterated-Π (apply-base-telescope is-prop ?A)`. Its first arrow only
becomes visible once instance search solves the telescope `?A`.

At that point the outer binder domains can still be unknown. They may
later be records with instance fields, so committing to the only
visible global candidate could miss an ambiguity. Rejecting the
lambda then also prevents the enclosing result from constraining
those domains.

[Instance search](../../agda-oxide/semantics/elab/constraints/instances.ml)
reports three outcomes for a blocker. An immediately resolved instance
lets checking proceed, a relevant pending instance can wait, and
unrelated blockers keep their previous behavior. Charge each inspected
obligation and only remove a goal once its search has succeeded.

For a written lambda whose expected type is blocked on such a waiting
instance, [expression checking](../../agda-oxide/semantics/elab/expressions/expression.ml)
retains the existing typed placeholder and suspended lambda. Apply
the same guard during ordinary retries. The final pass must still
settle instance obligations, check the body in the saved scope, and
equate it with the placeholder. An absent candidate still fails at
search, and persistent ambiguity still fails at finalization.

The [regression tests](../../agda-oxide/semantics/elab/constraints/instances_test.ml)
exercise both choices of captured binder, a wrong body, a result with
no second arrow, and missing and ambiguous instances.
[Oracle checks and measurements](../bench/history/2026_12_14_instance_lambda/README.md)
also cover a local instance field that appears after the outer domain
becomes known.
