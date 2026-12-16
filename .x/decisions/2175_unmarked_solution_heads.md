# Recognize unmarked constructors in solved clauses

In [Cubical Mini's dependent singleton](https://github.com/cmcmA20/cubical-mini/blob/fba95bc9622375fa5920851f13e7492f1adaf36e/src/Foundations/Base.agda#L502-L504)
the first projection is written as a hole. Eta expansion assigns it
a pair of fresh goals abstracted over three context variables. The
second projection constrains those goals. By the time the checker
installs the first clause the outer constructor is already known.

Agda 2.8.0 instantiates clauses in `Agda.TypeChecking.Rules.Def`
before `Agda.TypeChecking.RecordPatterns.recordRHSToCopatterns`
checks whether the result constructor carries an inline mark. For an
unmarked constructor it keeps the original clause. A non-eta mark on
a different constructor has no bearing on this one.

Handle a direct constructor value or the fixed head of a lambda
solution. Follow only lambda bodies and application functions, charging
each node to the ordinary budget. Substituting arguments cannot change
a constructor found this way. Read the mark through the current
interface and leave all field goals to the ordinary checker.

Stop at variables and projections. Keep the conservative refusal for
marked heads reached through solutions. Even a marked eta wrapper may
expose a nested non-eta constructor on a field. Extending that case
requires inspecting the actual field solutions under the same bounds.

[Regression controls, package progress and equal-output measurements](../bench/history/2026_12_16_unmarked_solution_heads/README.md)
