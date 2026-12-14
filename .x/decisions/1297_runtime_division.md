# Divide by a runtime value without a trap site

[Decision 1290](1290_literal_division.md) admitted `div-helper` and
`mod-helper` only for a literal divisor. Cranelift lowers `udiv` and
`urem` by any other value behind a zero test that records a trap site.
Executable unary mappings forbid trap sites, because a trap would end
the host process.

## Options

1. Let the bridge admit a division trap site when its own guard makes
   the divisor nonzero. This keeps the hardware instruction. The mapping
   check would then trust an argument about Cranelift's lowering and the
   bridge's guard. A later change to either could make a reachable trap
   publishable. The check could no longer tell such code apart from safe
   code by looking at the compiled buffer.
2. Emit a trap-free sequence for a divisor that is not a constant. The
   existing rule stays unchanged: no published mapping contains a trap
   site. The cost is a longer sequence and more time per division.

Choose option 2. It leaves the safety check exact and independent of
the reasoning about guards.

## Sequence

For a divisor without a nonzero constant definition, the bridge emits
64 unrolled steps of restoring division. Each step shifts the remainder
left, brings in the next dividend bit and subtracts the divisor when the
shifted remainder, including the bit shifted out, is at least the
divisor. The result is exact for every pair of 64-bit unsigned words.
A zero divisor keeps the total results of decision 1290: a zero quotient
and the dividend as the remainder. A nonzero constant divisor keeps the
hardware instruction, which compiles without a trap site.

The natural lowering passes m and divides by m + 1. For m = 2⁶² − 1 the
divisor is 2⁶², which fits in a machine word, so the quotient of a
natural is zero. The portable evaluator handles that divisor explicitly.

Each sequence emits several hundred instructions. Limit each unary
program to eight divisions by a runtime value. A quotient and a
remainder of the same operands count separately. The limit bounds the
code that one program can request and keeps the native body below the
64 KiB mapping limit.

## Evidence and scope

[Division](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) already proves the closed
forms for every m, assuming a Euclidean machine division. The bridge
tests compare the software sequence with OCaml's unsigned division on
boundary words. The backend and command tests compare every builtin form
with a runtime divisor against the clauses. The
[measurements](../bench/history/2026_12_14_runtime_division/README.md)
compare literal and runtime divisors with the copied tail loops.
