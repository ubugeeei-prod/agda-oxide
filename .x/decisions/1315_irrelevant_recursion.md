# Recurse through irrelevant arguments

[Decision 1308](1308_irrelevant_arguments.md) admitted irrelevant
arguments only in non-recursive helpers. Every recursive reader still
read each argument term, so a call such as `count (suc a) tt n` failed
on the irrelevant `tt`.

Skip irrelevant positions wherever the [unary compiler](../../agda-oxide/semantics/jit/runtime/nat_jit.ml)
reads recursive call arguments: tail calls, the recurrence checker, the
stride lookahead and unary and binary calls. Each skipped argument costs
one visit and becomes the literal zero placeholder. A recursive call may
pass any irrelevant term, because Agda forbids its relevant use. The
recursion position is always a natural split, so it is never skipped.

Tail loops leave irrelevant positions out of their state. The body reads
the placeholder instead of a state word. A first version carried the
placeholder and retired 4.32% more instructions on a tight tail loop.
Folds already kept fixed arguments out of their state.

## Evidence and scope

[Backend tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) cover a tail call
passing a new irrelevant term, primitive recursion passing the bound
variable, an advancing parameter and two preceding answers, in both
evaluators. A [command test](../../agda-oxide/bin/agx_test.ml) compares
`ag2o run`, a linked executable and a C host through the step limit.
The [measurements](../bench/history/2026_12_14_irrelevant_recursion/README.md)
show objects identical to the programs without the argument.
