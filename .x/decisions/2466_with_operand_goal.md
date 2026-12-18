# Reflecting a local proof domain under with

The local contradiction in Numeric.Nat.Properties takes a proof
whose type is fixed by a split. Agda 2.8.0 reports the head LessNat
inside the generated helper. Its telescope moves the comparison
argument before the local function.

Retain a sole waiting macro argument's application while checking it.
For a bare variable in a generated with-function, locate its binder by
level in the closed auxiliary telescope. Require the slot to remain a
variable and the function to start with an explicit binder. Check the
fixed datatype against the inferred domain and withhold its arguments.

A reduced split on zero and successor accepts equality and rejects
a tactic expecting Nat in both checkers. The 92 metaprogramming cases
and the reflection differential pass. The original module reaches
the transitivity proof at line 47.

See the [control measurements](../bench/history/2026_12_18_with_operand_goal/README.md).

The production I/O audit reserves the name `input`. Naming the local
lookup `parameter_domain` keeps its purpose clear and passes `@lint`.
