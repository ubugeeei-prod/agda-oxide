# Reconstruct decreasing arguments in a natural fold

A [runtime stride](1275_runtime_stride.md) can decrease a parameter
by builtin truncated subtraction. Accept `a ∸ d` for a positive literal
or fixed argument d, including a runtime zero. Check the direction,
step and original binder at every recursive occurrence. Reject reversed
subtraction, a changing step or an update using the predecessor.
The same step can increase one argument and decrease another.

The [lowering](../../agda-oxide/semantics/jit/runtime/nat_jit.ml) processes a fold of
length n from the seed back toward its caller. The seed sees a ∸ d·n.
With k results already computed and t = n − k calls remaining, a live
iteration sees a ∸ d·(t − 1). Recover it from the original register.
Adding back a step to a saturated result loses information.

Only the synthetic distance uses `Capped_product`. The interpreter
compares the depth with the quotient of max_int by the nonzero step
before multiplying. Cranelift forms both halves of the product. When
the high half is nonzero it fills the low word with ones. This internal
unsigned value feeds only the right side of truncated subtraction.
Either cap is at least the original argument. Source arithmetic and
increasing distances still reject overflow. The descending distance is
total, so a skipped branch can compute it without consuming fuel or
setting an error flag.

[Decreasing](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) proves reconstruction
for any cap covering a, restoration at each selected iteration, agreement
with the source recurrence given sufficient fuel and the step count on
success. The model assumes the slot mapping and arithmetic operations.
It does not verify Cranelift or the machine multiplication instructions.

Agda 2.8.0 with safe double checking and all four Ag2O modes checked
578 definitions and rejected four mutations. The mutations removed
the zero-limit cap, shifted the return depth by one, reversed subtraction
or passed the original argument to the seed. The [measurements](../bench/history/2026_12_14_decreasing/README.md)
compare three lowerings and include the control regression.
