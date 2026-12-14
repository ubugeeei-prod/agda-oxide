# Roll two preceding answers through one natural loop

Direct Fibonacci has an exponential call tree. The checked case tree
already identifies the input and both predecessor binders, so a small
class of second-order recurrences can use the existing loop ABI.

Require two consecutive zero/successor splits on the decreasing input,
two nonrecursive seeds and an expression using **both** predecessor
results. Match every fixed argument. Keep tail calls in any of the
three leaves on the existing tail path. A call skipping a predecessor
could otherwise overflow at an answer the source never requests.

For zero or one, run just the selected seed. For n ≥ 2, initialize
in ascending index order and carry remaining steps, k, f(k+1) and f(k).
Replace the last two values simultaneously with f(k+2) and f(k+1).
Charge n − 1 iterations plus all nested work. The portable evaluator,
Cranelift JIT and object emitter use the same lowering. No extra
runtime stack or table grows with n.

[Rolling](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) proves the model's
agreement with the recurrence, successful cost and exhaustion behavior
for traces without inner calls. Agda 2.8 and all four Ag2O modes
checked 322 definitions. They rejected each of four mutations that
read the wrong seed, forced an unused seed, kept the wrong register or
charged exhaustion unconditionally. Machine code is tested separately.

[Tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) check asymmetric weights,
aliases, fixed arguments, budget boundaries and inactive seeds.
[CLI tests](../../agda-oxide/bin/agx_test.ml) include overflow and
C calls after failure. [Measurements](../bench/history/2026_12_14_second_order/README.md)
compare equal outputs. Supporting a step that ignores one predecessor
would require a different execution schedule.
