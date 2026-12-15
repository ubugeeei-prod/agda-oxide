# Project variables from the supplied arguments of a curried lambda

The type checker often applies a closure whose body is a chain of lambdas
ending in a variable. For example, applying `λ x y z → y` to three values
used to allocate two environment cells to look up the middle value. A check
of Data.Rational.Solver reached a multi-argument variable body 27,111,702
times. The former evaluator built 184,533,917 cells for those applications.

Scan consecutive binders while a supplied argument is available. Select the
existing argument or captured value by de Bruijn index. A residual lambda or
computed body needs its environment, so replay the consumed prefix and
evaluate it with the original captures. Keep one binder depth slot until the
body returns and release it before applying surplus arguments. Both walks
are tail recursive and bounded by the supplied prefix. The checker keeps
no additional state across calls.

This is a syntactic beta reduction in the evaluator shared by the checker
modes. It needs neither a type assignment for the open body nor a forced
value for any argument. The distinction between kernel evaluation and
user-program artifacts follows §14.7 of *Dependent JIT Language Specification
v0.1*. The [Agda model](../../agda-oxide/semantics/core/eval/eval.agda) proves the
lookup equations for supplied arguments and captured variables. The OCaml
tests exercise the actual evaluator, its resource limits and allocation.

The [paired checks and samples](../bench/history/2026_12_13_curried_projection/README.md)
show 6.18–16.37% less cumulative allocation across four modules. Elapsed
time moved by less than 1% on each. A one-entry cache of lambda shape made the
two most reduction-heavy checks roughly 10% slower than scanning directly.
Keep the scan. Partial applications and computed bodies pay for a second walk
when they need an environment. The next open question is whether collecting
arguments and consuming them in a case tree can share work while preserving
evaluation order, blocking and fuel.
