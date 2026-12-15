# Select fields without intermediate bindings

The previous record projection plan identified its record after collecting
the arguments. A native Data.Rational.Solver check reached such a plan
2,553,305 times with exactly its arity and a contiguous interval of caller
variables. The validated interval starts with the rightmost argument. A
saturated plan projects that record and has no surplus. Read it directly,
after checking that the installed tree is still current and has no builtin.
Enter the original depth slot and charge the body before projection. The
ordinary collector handles overapplication, missing variables and changed
definitions. Operand capture retains its original entry point.
[Counts and paired measurements](../bench/history/2026_12_13_field_observations/README.md)

Scan the run using just the residual syntax, environment cursor and next slot.
Compute the count from the starting and ending slots. Two consecutive reads
can share a loop iteration. Each still requires both its syntax and its
environment cell. The lambda-prefix walk likewise checks a second binder
only when a second argument is available. Neither scan stores a result
between calls.

A selected constructor branch often binds slot zero again and immediately
returns a body. Read that alias before charging the body. The bound alias
and the original newest value occupy slots zero and one, so both select the
same value. A bare constructor, definition, literal or meta can evaluate in
an empty environment. Other bodies receive all the original fields and a
fresh alias cell. Empty-field branches read the previous environment, and
all bodies apply their surplus within the original depth slot. This
reduction is common to the four evaluator modes.

Section 14.7 of Dependent JIT Language Specification v0.1 calls for
checking evaluation on open terms. A neutral or blocked field projection
still uses the existing projector. Following §22, we compared module checks
and individual reductions with fixed step accounting. The model identifies the
rightmost saturated argument and both alias positions. The executable tests
check actual value identity, stale and restored plans, failure order, fresh
closures, fuel, depth and allocation.
[Agda model](../../agda-oxide/semantics/core/eval/eval.agda) · [Evaluator tests](../../agda-oxide/semantics/core/eval/eval_test.ml)
