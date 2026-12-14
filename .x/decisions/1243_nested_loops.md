# Share the backedge budget across nested natural loops

Previously only an entry expression and a [fold initializer](1235_recursive_seeds.md)
could suspend. A recursive helper in a successor clause now suspends the
iteration itself. A tail call can likewise run a helper to compute an
argument, provided the original structural descent check still succeeds.

Keep the outer loop state in its own slots. Compile its body as a sequence
of inner loops followed by a block returning either a value or the next
outer state. Lift each prefix through every enclosing branch, including
the activation test of the parent. This keeps a skipped call from charging
fuel or raising an arithmetic error. The portable evaluator returns the
result and remaining fuel together. Only the repeat marker consumes a
step. An exhausted child propagates its error without retrying the parent.

The [native code generator](../../agda-oxide/semantics/jit/runtime/nat_jit.ml) splits the
outer header before the first inner jump. Its last child's success block
contains the outer guard. The [reader](../../lib/cranelift/bridge.rs)
consumes this layout recursively in block order, requiring the same fuel
operand for the final guard and its decrement. No interior jump can
reset the counter. All descendants and siblings share the existing
eight static sites and all 4,096 dynamic backedges. Rust tests change
the control transfers and fuel operands independently in all three modes.

The [Agda model](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) accounts for inner
and outer charges on both success and failure. Agda 2.8.0 with double
checking and all four Ag2O evaluators checked 259 definitions and
rejected four changes to exhaustion order, charging or predecessor
selection. The proof does not connect the model to the emitted machine
code. General recursion and a runtime call stack remain outside this
lowering.

[Matched measurements and CLI checks](../bench/history/2026_12_14_nested_loops/README.md)
