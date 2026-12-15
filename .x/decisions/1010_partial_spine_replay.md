# Skip a second argument walk only when the first ignored solving

The [partial application rule](0865_partial_comparisons.md) tests
the arguments of a checked function without solving. A mismatch can
lead to eta expansion. On success a solving caller used to walk every
argument again. The [Woset profile](1006_woset_conversion.md) showed
both how expensive that walk can be and why a success alone cannot
justify skipping it.

Use a local inspection during the initial test in the cached and native
evaluators. A comparison with permission to solve can make assignments,
postpone equations or run speculative trials. Each branch depending on
this permission calls can_solve. During inspection the answer is false
and the call sets a monotone flag. Nested partial applications inspecting
their arguments share the same flag. Always check a path head or the
presence of an erased argument before consulting the mode where these
tests alone rule out the action.

* If the test fails, restore the comparison depth and take the existing
  eta path. A prefix cannot authorize an assignment.
* If it succeeds and a mode query occurred, replay the **whole** spine
  in order. An earlier assignment can change later comparisons. This
  includes [erased evidence](0253_reuse_checked_irrelevant_evidence.md)
  under a [nonvariant position](0516_reuse_nonvariant_erased_evidence.md).
* If it succeeds without a query, a solving walk would follow the same
  branches. The result applies only at this return point. No operands,
  environments, judgments or permissions survive the inspection.

A check that always runs read-only in both modes can still use Read.
Only the nested partial application test needs to propagate inspection
into what could become a second solving walk. New operations with
solver effects must consult the mode first. In particular, the Glue
branches decide before passing the ordinary mode into a callback.
The reference and projection evaluators, operand capture and active
rewrite rules retain the original solving walk. Resource exceptions
still escape. A successful traversal spends its ordinary steps and
checks actual depth. No successful prefix is reused at another depth.

The Dependent JIT Language Specification v0.1 §§6.4, 9.4 and 14.7
motivate preserving dependent order and limiting the lifetime of
evidence. The [SpineReplay model](../../agda-oxide/semantics/core/unify/unify.agda)
proves that an inspected result agrees with either mode and leaves
the state unchanged on success. Its assumption is that all effects
and mode observations occur at queries. This is a specification
proof. The [native tests](../../agda-oxide/semantics/core/unify/unify_test.ml)
exercise that boundary in the implementation without proving refinement.

[Measurements](../bench/history/2026_12_13_partial_spine_replay/README.md)
favor one stack-local flag. Retaining up to eight previous value pairs
further reduced work on four roots but raised allocation on 134
roots relative to the flag alone. Keep the smaller implementation.
The open problem in ordinary Woset is still the construction of the
first implicit type. Separately, the experimental later conversion
still reaches erased evidence. Further work on it must preserve that
opportunity to solve.
