# Decide operand demand after solving the result family

During elaboration of a checked application, the codomain may be B x even
when checking the arguments has solved B to a function that ignores x.
In a native Data.Rational.Solver profile on cb36110e, 26 such operand
evaluations each used at least 4,000 steps. They took 44.7% of process
CPU time in the median of three runs. The expensive applications came
through Function.Base._$_.

Keep checking the operand and retain its term in the application. For
the immediate instantiation only, use the existing erased placeholder
when a captured lambda, or the current lambda solution of a captured meta,
ignores its final argument. Follow up to 32 supplied applications, each
requiring another lambda. Inspect at most 256 nodes of the binder-free
body. A reference to the newest variable, an unknown body, a projection in
the spine or active operand capture keeps ordinary evaluation. Recheck
the solution at each use so rollback cannot leave a stale conclusion.

This changes which reductions elaboration requests in all modes. Each
requested reduction still pays its ordinary step and depth costs. A check
can now finish at a smaller budget. The four modes agree at the new limit.
The source tests also keep dependent and ill-typed operands observable.
This follows the open-term and cost-model guidance of Dependent JIT
Language Specification v0.1 §§14.7 and 22.
[Model of the accepted bodies](../../agda-oxide/semantics/core/term/term.agda) · [Measurements](../bench/history/2026_12_13_evaluator_demand/README.md)
