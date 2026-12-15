# Separate head resolution and application checking

Keep constructor selection in Heads. Its private modules resolve names,
eliminate hidden arguments and projections, classify operands, identify
dependencies between arguments, plan applications and check records. The
longest implementation has 627 lines. The original inferred signature
still accepts Heads as an implementation, including the operand variants
and the stack-allocated preparation chain. Pass the session and context
to the predicates that need them. Give the search for an absurd argument
its list explicitly to preserve portability.

Preserve the order of planning, forcing, comparisons and callbacks. The
[measurement](../bench/history/2026_12_15_head_resolution/README.md) found
less allocation in every existing case. The timing samples varied with
machine load.

Keep the original specification names through public imports. Add a
projection law for the hidden record carrier. The seven safe specifications
pass upstream Agda with double checking and all four ag2o evaluation modes.
These models and executable checks do not establish implementation refinement.

The original 82 cases produced identical progress traces. Each new module
has a test with matching positive and negative outcomes in upstream Agda.
The expression and pattern suites passed too, for 232 cases in total.
The remaining test-file split is independent of this implementation.
