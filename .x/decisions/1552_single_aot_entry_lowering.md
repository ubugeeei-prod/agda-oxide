# Lower a unary AOT entry once

The host-object command lowered the checked entry to find whether its
object takes an arena. It lowered the same entry again to emit the
object. The emitted plan already determines the entry symbol and arena
argument.

Return the object bytes and the arena capacity together from the same
plan. A scalar object reports zero arena bytes. The CLI passes a positive
capacity from an allocating plan to its existing linker wrapper. The
native object and disassembly entry points use the same emitter and byte
limits.

The test counts one call to the front end for each scalar and allocating
object. On the command line, both binaries emit byte-identical objects and
CLIF, export the same entry symbols, and agree in JIT and linked AOT
execution with Agda 2.8.0. Invalid arguments, arithmetic overflow,
exhausted recursion and exhausted arenas keep their statuses and publish
no partial results.

The [paired CLI measurement](../bench/history/2026_12_15_aot_entry_lowering/README.md)
records a median CPU saving of 156 µs on eight wide loops and 104 µs in
a module with 512 preceding definitions.
