# Retain the target datatype for a grouped constructor application

In `Cubical/Homotopy/Hopf.agda` at 123:19, both the join and the
pushout export a path constructor named `push`. The outer application
expects a pushout. Inferring the head of `(push x) i` separately loses
that information when choosing the constructor. In the same context
`push x i` already works.

Keep the resolved prefix application with its final operand when
checking against a known datatype in Cubical mode. Require one trailing
identifier or parenthesized expression. The grouped head must start
with an unqualified overloaded constructor name that no local variable
shadows. Operator resolution must return the very same atom as the
head of a prefix application. This preserves grouping within the
operands and leaves sections and infix expressions alone. Peeling
nested parentheses costs one checking step per layer.

The ordinary constructor check still selects the constructor, checks
its fields and checks any path application at an interval. The
[regression tests](../../agda-oxide/semantics/elab/expressions/expression_test.ml)
include a reversed interval, a shadowing lambda, a missing field value,
a wrong field type, a non-interval point and mismatched endpoints.
The [replay](../bench/history/2026_12_14_hopf/README.md) includes
the original and two equal-output controls.

Should a parenthesized bare overloaded constructor also inherit the
target when it has several trailing operands? That separate case
remains open.
