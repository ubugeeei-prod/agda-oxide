# Check an applied producer before the polymorphic consumer

In standard-library-meta's `Reflection.TCI`, the first operand of
`applyNoConstraints ∘₂ liftTC2 R.unify` has a hidden level and type.
Comparing them directly with the two hidden indices of composition
committed to `Level` and `Set` as the input domains before the producer
could supply `Term` for both.

Extend the existing final-name rule to an application headed by a
name. Keep the requirement that the pending consumer takes a family
on two distinct hidden variables and the producer returns that same
unknown family on its two explicit variables. Require an explicit,
relevant, unerased final argument with no named binder or custom
checker. Check the producer against its domain and instantiate the
result with its checked value. Retain the written argument order in
the term. The separate waiting-operand rule still requires a bare
local name.

The `AppliedProducer` computation in `heads.agda` proves the resulting
map on arbitrary binary natural functions. This is a language-level
example, not a refinement proof for the planner. The
[measurements](../bench/history/2026_12_14_applied_producer/README.md)
include a 4.53% instruction regression on a repeated indexed example
where the old order already worked. Keep the narrower rule for the
real package gain. Parenthesized and anonymous producers need a
separate evaluation of operand order.
