# Select native branch words directly

Eight tail stages can carry two records of 30 fields, a countdown, a
counter, and a Boolean. The portable plan accepted this 63-word state.
The JIT and AOT rejected it because representing each branch choice with
three bitwise operations exceeded the bridge's value limit.

Add a bounded builder command for an I64 choice on an integer condition.
Keep the existing ownership, operand and dominance checks. Lower the
command to the [Cranelift select instruction](https://docs.wasmtime.dev/api/cranelift_codegen/ir/trait.InstBuilder.html#method.select).
Keep one test for adjacent fields of the same split and reuse identical
operands. Use the choice for branch results, failure flags and next-state
words without raising the bridge's value or command limits.

The portable, JIT and linked AOT results agree with Agda 2.8.0. The native
commands accept the 63-word eight-loop program through input 512.
Input 513 exhausts the common fuel and leaves standard output empty.
The corresponding 64-word program reports the existing state bound.
The bridge tests cover zero and nonzero signed conditions and both ends
of the signed I64 range in linked objects.

The [paired benchmark](../bench/history/2026_12_15_native_branch_select/README.md)
records smaller objects, fewer emitted values, and lower compilation and
execution CPU time on both wide controls.
