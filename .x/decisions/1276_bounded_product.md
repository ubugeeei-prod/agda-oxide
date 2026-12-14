# Emit the low product for a selected fold step

The shared [JIT and AOT code generator](../../agda-oxide/semantics/jit/runtime/nat_jit.ml)
checks both halves of d × n before the seed, then checks the terminal
sum a + d × n. An iteration selected with k < n reconstructs a parameter
by subtracting d × (k + 1) from that sum. The product fits, and the
subtraction cannot borrow. See `RuntimeStride.selected-product` and
`no-borrow` in the [Agda model](../../agda-oxide/semantics/jit/runtime/nat_jit.agda).
The model covers d = 0 and arbitrary fixed natural d.

Mark only that second product as `Bounded_product`. Cranelift emits
the ordinary low multiplication. A speculative result on a skipped
arm may wrap, but its value and repeat state are discarded by the split.
Setup overflow is still sticky. Source multiplication remains checked,
even with the same operands or inside a loop. Like the
[exact difference](1262_exact_difference.md), the optimization depends
on branch selection and the mapping from source terms to operations
which are not part of the arithmetic proof.

The [test](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) uses two iterations with
a runtime stride and multiplies the restored parameter by that stride.
Steps of 2³¹ and 2³² keep setup representable while making the source
product exceed the host range or the entire word. Both must overflow.
Of three low products in the emitted IR, only the two for setup and
user arithmetic need high halves.

The [measurements](../bench/history/2026_12_14_bounded_product/README.md)
favor ordinary checked multiplication in the portable interpreter.
