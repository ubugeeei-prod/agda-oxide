# Cranelift builder

`agx-cranelift` exposes the `Cranelift` module to native OxCaml callers.
Create a module, declare functions and blocks, then append I64 instructions.
Terminate each block and select a zero-argument entry for the default ABI.
`Cranelift.dump` returns verified CLIF text and `Cranelift.object_code`
returns host object bytes exporting `agx_entry`. [Builder interface](cranelift.mli)

`Cranelift.unary_object` emits a host object exporting `agx_entry_nat` with
one I64 input. It accepts the same bounded instruction sequence as the
unary native compiler. `Cranelift.unary_dump` renders the verified CLIF.
Neither unary destination requires an executable mapping.

`Cranelift.unary` materializes one verified call-free I64 function
with one argument on supported Unix x86-64 and AArch64 hosts. The handle
owns its immutable executable mapping. Traps and external relocations
are forbidden. Unsigned division and remainder are total: a zero divisor
gives a zero quotient and keeps the dividend. A nonzero constant
divisor uses the hardware instruction, which then has no trap site.
Any other divisor uses [64 unrolled steps](../../.x/decisions/1297_runtime_division.md)
of restoring division. `Natural_div` and `Natural_rem` divide a dividend
below 2⁶² by a divisor from 1 to 2⁶² from a
[corrected floating estimate](../../.x/decisions/1306_estimated_division.md).
Other operands give unspecified words but never trap. An unavailable mapping returns
`None`. Builder and verification errors raise `Cranelift.Error`.

All three unary targets accept a single block ending in return or up to
eight sequential or nested [loops](../../.x/decisions/1190_bounded_unary_loops.md).
The first start passes a constant fuel in 1 to 4,096 as the first header
argument. The header branches on `keep & (fuel != 0)` with the body
as the true target and the exit as the false target. The body passes
`fuel - 1` back in the first slot. The header and body must define
their own comparison, decrement and respective constants.

An exit returns a caller-chosen value or branches to [two parameterless
blocks](../../.x/decisions/1215_loop_result.md). The first must return,
so callers can stop on exhaustion or arithmetic failure. The second either
returns, starts the next loop or tests an enclosing loop's backedge.

A [nested loop](../../.x/decisions/1243_nested_loops.md) splits its
parent's header from its guard. The header jumps to the first child
with its current fuel. Each child passes its remaining fuel unchanged
to the next one. The last child's success block tests the parent's
backedge with the final remaining fuel. The parent must decrement
that same value before jumping back. The verifier checks these operands
and edges across the entire function. All loops together can take at
most 4,096 backedges per input.

An [arena entry](../../.x/decisions/1338_native_inductive_data.md) takes
a second argument, the base of an arena of 16 bytes to 1 GiB, a power of
two. `load` and `store` must address that base. The bridge masks every
offset to an aligned word inside the arena, so no access can leave it,
and a `store` under a false condition writes only the scratch word at
offset 0. `arena_object` exports `agx_entry_data(n, arena)`, and
`invoke_arena` checks the caller's buffer against the handle's size
before calling. The verifier refuses memory access anywhere else.

The builder records a bounded command buffer. The C stub copies the buffer
before releasing the domain lock. The Rust bridge builds and verifies each
function through Cranelift's in-memory API. Cargo pins the five direct
Cranelift crates to 0.134.0. [Cargo manifest](Cargo.toml) · [Third-party notices](notices.md)

The Agda model covers buffer reservation, branching, loop fuel, bounded dump
publication and the bounds of masked arena access. The native suite builds functions directly, checks CLIF snapshots
and links and executes the emitted objects. [Model](cranelift.agda) · [Tests](cranelift_test.ml)
