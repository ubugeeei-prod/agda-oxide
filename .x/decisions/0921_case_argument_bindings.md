# Hand collected arguments to case-tree binders

In the earlier profile of Data.Rational.Solver, collecting application
arguments and running a case tree accounted for a third of the samples.
Looking ahead from the application to classify the eventual function reduced
allocation but added enough traversal to slow down the check. Inspect the
definition at the point where the collector already has its head and its
fully evaluated arguments. [Profile and trials](../bench/history/2026_12_13_case_bindings/README.md)

For an ordinary function starting with a Bind, the default evaluator passes
the first collected argument straight into its environment. The cached and
native family modes use this entry when two or more arguments are present.
Their type-family plans accept only a single Boolean. A one-argument
call uses one fresh singleton for the binding and for possible recovery of the
call. With more arguments, consume consecutive Bind nodes. A Body needs only the
environment and the surplus, so that path skips the temporary head cell.
Pass the full original call to every other residual node for blocking or
rewriting. Charge the body once and apply the surplus inside the function's
depth slot.

All evaluator modes use the same binder traversal once they enter the generic
case tree. Existing builtin reductions and the cached, native and projection
plans keep their dispatch points. Grouping two consecutive Bind nodes adds
two values in de Bruijn order without evaluating a term between them. The
[Agda model](../../agda-oxide/semantics/core/eval/eval.agda) relates the residual
binder count, environment, size and surplus to one-at-a-time consumption.
The evaluator tests cover order of failure, blocking, and exact resources.

Only the collector creates the singleton it shares. The generic evaluator can
receive an argument list from a caller whose environment cells already identify
quoted operands. Reusing that list as a new binder environment allowed a global
function's returned closure to inherit a different binding's syntax. A
regression test reproduces the alias in the rejected generic-sharing trial.

On Data.Rational.Solver this saved 508 MB per reference check and 336 MB
per native-mode check. The median paired wall-time reductions were 2.31%
and 3.72%, respectively. Cubical.Foundations.Cubes.Subtypes took 5.67% less
time in native mode. Data.Bool.Solver took 1.10% longer in reference mode
despite executing 0.41% fewer instructions.

The implementation retains no call plans or caller environments across
applications. Building the remaining environment still costs one cell per
binder. Skipping more of that work would require a cheaper eligibility check
than rescanning application syntax.
