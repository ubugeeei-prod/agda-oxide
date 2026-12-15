# Leave applied record families suspended during transport

In Woset, a partial application of a local function repeatedly opens
to the record `isEquiv`. Discovering a fresh point for the application
accounts for 23,989,448 steps through one retry. The [existing
bound table](0984_operand_bounds.md) sees many freshly built values.
An applied record cannot reduce transport at the head, regardless of
the parameter values. Only a later observation such as a projection can
use those parameters.

In [Eval.transport](../../agda-oxide/semantics/core/eval/eval.ml), keep
the face-one reduction first. Check the forced family for a lambda
or an unsealed function with a current case tree and no builtin. For
the latter, match each existing application to a plain binder and
require exactly one final binder followed by a body. Refuse projections,
local bindings, splits and surplus arguments. Inspect at most 32 binders
including the point and at most 32 applications in the body.

Require a visible, defined record with a positive, exactly supplied
parameter count. Exclude the registered path head. In particular a
constant empty record can transport directly to the base. Keep rewriting
and operand capture on the original path. Recheck the tree on each
request. No argument is evaluated by the guard. The usual stuck result
retains the full spine and any face blocker. A projection still opens
the original family, checks its field plan and obtains the parameters
at a fresh level.

The [inspection table](1057_lambda_inspection.md) admits completed
comparisons by cost. After reducing the work inside one comparison,
the old thresholds increased cumulative allocation on Woset. Start
probing after 4,096 steps and save a returned body costing at least
2,048 steps. Keep the same 32 buckets of four entries, exact capture
checks, per-probe budgets, backoff, replay flag and inspection lifetime.
This uses the common evaluator in all modes. The guard needs no
profile or target-specific assumption. Dependent JIT Language
Specification v0.1 §§9.4 and 14.7 motivate checking open terms and
preserving the ordinary fallback.

[RecordTransport](../../agda-oxide/semantics/core/eval/eval.agda) proves
that the supplied arguments and fresh point consume exactly the
binder prefix and preserve a fixed stuck outcome, assuming the
applied record body has that outcome in every environment. The
[transport tests](../../agda-oxide/semantics/core/eval/eval_test.ml) exercise
the concrete guard, face, projection, capture, budget and rewriting.
The [inspection tests](../../agda-oxide/semantics/core/unify/unify_test.ml)
cover shorter reads and changed captures. Establishing the head premise
for the entire evaluator remains a refinement obligation.

[Measurements and replay](../bench/history/2026_12_14_suspended_record_families/README.md)
include the regression with unchanged inspection thresholds. Woset
still exhausts its budget. A remaining question is whether the parameters
of neutral path applications can be left suspended until the path head
is observed without losing endpoint or blocker information.
