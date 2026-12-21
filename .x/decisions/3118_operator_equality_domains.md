# 3118. Preserve equality domains for operator macros

An infix macro starts at its operator token. For the first unsolved
hole of the resolved root operator in an unsplit clause, recover the
written result only with the original environment, direct slots and
a convertible target. An unchanged variable slot can independently
supply its equality domain. A completed proof name without arguments
can supply the checked equality directly. Verify conversion before
reflecting these terms. Keep normalisation and nested operands separate.

Can operand capture preserve a family passed through an inferred
implicit argument without inventing syntax from its evaluated value? See the
[measurements](../bench/history/2026_12_21_operator_equality_domains/README.md).
