# Resume a projection in the ordinary evaluator

The [Woset experiment](1019_woset_eval_jit.md) identified a field
partially applied to implicit parameters. Its caller supplied the record
as the first surplus argument. Eliminate the intermediate neutral, its
spine and the subsequent argument reconstruction whenever the checked
case tree already proves that the only operation is projecting this
record. This decision uses no call counts, generated code or target CPU
details. It belongs in the [shared evaluator](1021_common_evaluation.md).

Check at most 31 applications before the record. Match the exact number
of parameters of the installed field, the current tree after its first
binder, visibility and the absence of a builtin. Keep the full path for
operand capture, rewriting and any failed guard. Evaluate every parameter
from right to left before the projection. This retains errors, solver
dependencies and resource charges even for discarded values.

The partial entry has no body tick and cannot rewrite here. It returns
immediately, so the resumed entry tests the same depth without any
intervening work. One depth check suffices. Charge the projection body
and release the depth slot before applying any remaining arguments. The
[FieldCall model](../../agda-oxide/semantics/core/eval/eval.agda) shows the
missing receiver and the result after saturation for evaluated operands.
[Native tests](../../agda-oxide/semantics/core/eval/eval_test.ml) compare
execution with and without the plan, including depth and step failures.
These are distinct from proving that the implementation refines the model.

Three other changes avoid constructing intermediates on the same checks.

* Read a single supplied or captured variable directly for a unary global
  call or universe sort at a solved meta leaf. Escaping closures still
  receive fresh binding cells. Always read the current solution.
* Construct the reversed field list of an ordinary constructor once.
  The natural number builtins still follow their existing forcing rules.
* Consume exact-arity level operations in the application collector.
  Use unboxed components when taking a maximum. Shifting a single atom by
  a nonzero offset already dominates the shifted zero constant. Keep
  forcing, merging, atom comparison and the order of the level terms.

The [measurements](../bench/history/2026_12_13_resumed_fields/README.md)
support the simpler resumption. Extra branches for deeper expressions,
a lower table threshold and excluding leaves from the activation count
did not give consistent time improvements. The Woset renamer still
retains a large dependent term. How to represent it compactly with
checked scope and occurrence evidence remains
[open](1004_woset_solution_demand.md).
