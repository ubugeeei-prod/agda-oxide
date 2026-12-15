# Evaluate meta applications over consecutive caller variables

Elaboration applies a fresh meta to bound variables in scope. In core syntax
the arguments often occupy consecutive caller slots. The ordinary evaluator
visits the variables from right to left, builds an argument list in the
opposite order, and then selects a variable or binds the arguments to evaluate
the solution. Two native-mode profiles of Data.Rational.Solver identified
argument collection as the most frequent top frame. A separate instrumented
check counted 22,770,992 calls with consecutive arguments and a lambda solution
returning a variable at the supplied arity.
[Sampling, counts and experiments](../bench/history/2026_12_13_meta_argument_runs/README.md)

Start at the rightmost pair of consecutive variables, look them up in the
caller's environment, and advance the evaluator's existing cursor while the
next operand names its next valid cell. At a meta head, the interval between
the original and current cursors contains the arguments in de Bruijn order.
Inspect the current solution for this application. An unsolved meta needs just
its neutral spine. A lambda returning a variable selects the supplied value
or a capture from the closure's own environment. A partial application or a
computed body receives fresh binding cells above the original captures.
Constants and global heads can evaluate in an empty environment.

A missing slot, a gap, a non-meta head or a surplus argument can still lead
to evaluation, effects or an error. Drive the ordinary collector from the
validated operands at a miss and preserve right-to-left lookup. The lambda
body runs inside its original depth slot. Unresolved applications spend no
reduction steps. When operand capture is active, use the existing evaluator
entry so the type-checking metaprogram gets the source of its argument.
The [Agda model](../../agda-oxide/semantics/core/eval/eval.agda) relates the order
of the collected values to the binder environment and identifies selected
arguments and captures. The [evaluator tests](../../agda-oxide/semantics/core/eval/eval_test.ml)
exercise mutable solutions, fresh bindings, capture and failure order.

This applies the open-evaluation and observable-result requirements of
Dependent JIT Language Specification v0.1 §§14.7 and 22 at the shared kernel
entry. Reference, cached, native and projection modes use the same reduction.
The implementation retains no additional state between calls and emits no
code for individual solutions. A bounded solution-shape cache and extending
the shortcut to named case trees both took more instructions on the two
reduction-heavy roots than handling meta applications alone.

Native-mode checks saved 4.19 GB of cumulative allocation on Rational and
670 MB on Subtypes. Their median paired elapsed-time changes were −3.57% and
−6.65%. Rational's peak resident size grew 3.18%. At arity eight, the
single-call probe for a computed body took 41.30 ns after the change and
37.51 ns before it, despite allocating 168 fewer bytes. Partial and gapped
calls also took longer in isolation. The four package checks cover these
costs in their measured call mixes.
