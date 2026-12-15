# Specialize checked evaluator calls that select a record field

In a native-mode Data.Rational.Solver check, 3,869,070 solved meta bodies
selected a field of a variable. Another 5,689,718 direct entries into named
case trees reached a body of this form. Every one of the latter selected
the most recently bound argument. In both cases the evaluator already has
the record value before it builds the binder environment.
[Counts and performance comparisons](../bench/history/2026_12_13_record_field_calls/README.md)

A solved meta applied to a consecutive run of caller variables can obtain the
record from the supplied interval or from its closure's captures. Pass that
value to the existing projection operation. This preserves the behavior of
open records, including a projection that waits for a meta to be solved.
The general evaluator can also read a syntactically variable receiver directly.

When the elaborator installs a visible function tree in cached or native mode,
recognize one to 32 leading Bind nodes ending in Body (Proj (Var 0, field,
projection)). Keep the remaining binder count, field, projection name and
tree identity together. The direct entry checks that the current tree after
the first Bind is the one that was classified and that the function has no
builtin. Temporarily withholding, replacing or restoring a tree therefore
cannot apply the plan to a different body. Case trees installed through
other paths can use the ordinary evaluator.

All operands are evaluated in the original order. Consume the compiled binder
count, keep the last argument as the record, and keep the remaining list for
surplus application. Charge the body before projecting and apply the surplus
within the original call depth. A partial application supplies the complete
call to the existing stuck/rewrite operation. Reference mode uses the
ordinary case tree for this reduction.

The distinction between a kernel evaluator optimization and user-program
code generation follows §14.7 of Dependent JIT Language Specification v0.1.
The specialization uses syntax and the current definition. Its plan contains
no caller values. The field-call model proves that consuming the binders
selects the same record and surplus as reading slot zero in the final
environment. Executable tests cover mutation, blockers and budget boundaries.
[Model](../../agda-oxide/semantics/core/eval/eval.agda) · [Tests](../../agda-oxide/semantics/core/eval/eval_test.ml)
