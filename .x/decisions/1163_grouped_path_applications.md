# Check grouped interval binders and expose path constructors

In `Cubical.Homotopy.EilenbergMacLane.GroupStructure`, the argument
`λ p i → f (p i)` has a path as its result. A later operand fixes the
domain of `p`. Treating it immediately as a function from the interval
prevents the later operand from establishing that it is a path.

Let the final explicit, unannotated binder wait under the same
conditions as a separately written path lambda. Look for the application
of a flexible variable to this interval in the body itself as well as
in a direct operand. Reuse the existing postponed lambda check. Its
final pass still rejects invalid binders, missing inference and either
incorrect boundary. The [expression tests](../../agda-oxide/semantics/elab/expressions/expression_test.ml)
compare grouped, nested and direct applications.

A second failure occurs in the interior of a path returned by a
function. In lossy mode the evaluated function call wraps the path
constructor. The interval eliminator forces the call, but previously
stored the wrapper again when the point selected neither endpoint.
A case split then saw no constructor and left a congruence stuck.

Retain the exposed constructor in that operand, as in general path
application. Leave other neutral inputs intact and keep the endpoint
shortcuts. The [evaluator test](../../agda-oxide/semantics/core/eval/eval_test.ml)
checks the payload and both faces. The expression tests distinguish
a different constructor argument, a constant point and a reversed
coordinate.

[Measurements](../bench/history/2026_12_14_group_structure/README.md)
cover both changes. Inference in the abstract local signature later
in the same module remains a separate problem.
