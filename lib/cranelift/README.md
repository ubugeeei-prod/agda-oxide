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

`Cranelift.unary` materializes one verified straight-line I64 function
with one argument on supported Unix x86-64 and AArch64 hosts. The handle
owns its immutable executable mapping. No calls, branches, jumps, traps
or external relocations are admitted. An unavailable mapping returns
`None`. Builder and verification errors raise `Cranelift.Error`.

The builder records a bounded command buffer. The C stub copies the buffer
before releasing the domain lock. The Rust bridge builds and verifies each
function through Cranelift's in-memory API. Cargo pins the five direct
Cranelift crates to 0.134.0. [Cargo manifest](Cargo.toml) · [Third-party notices](notices.md)

The Agda model covers buffer reservation, branching and bounded dump
publication. The native suite builds functions directly, checks CLIF snapshots
and links and executes the emitted objects. [Model](cranelift.agda) · [Tests](cranelift_test.ml)
