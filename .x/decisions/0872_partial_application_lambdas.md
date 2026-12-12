# Infer nested lambda inputs from later operands

At `e8189882`, `Cubical.Data.List.Properties` failed at 301:30.
The two functions passed to the sum map are partial applications
of `map-fst`. Its lambda applies a path to an interval variable.
Checking the lambda before the sum argument gave the path an
ordinary function type and lost its endpoints.

When a written application contains a lambda argument and must
produce a function with an unknown input type, let it wait for
the other operands. Reuse the existing operand planner. It checks
each argument once and builds the application in source order.
This also preserves hidden arguments in ordinary functions.

The safe `NestedLambda` example in `heads.agda` proves the computed
result of applying a boxed function with a hidden natural argument.
The baseline rejects that application. Agda 2.8.0 with double checking
and agx accept the extended specification. All four evaluators agree
with Agda on both positive examples, the wrong hidden argument, the
unresolved argument and each wrong path endpoint.

Agda accepts the unchanged List.Properties module. All four agx
evaluators accept its first 320 lines with the module renamed,
including `split++` and 67 definitions in total. The full module
then imports set truncation, which reaches a separate inference
failure at `Cubical.Data.Nat.Order` 162:47. That root also fails
standalone on the baseline. See the
[paired measurements](../bench/history/2026_12_12_partial_application_lambdas/README.md).
