# Compile checked unary natural programs for runtime inputs

Extend the [RuntimeJIT experiment](1014_jit_attribution.md) through
`ag2o run --nat 0,2,7 sample.agda`. Check the module before preparation.
Keep ordinary closed and Boolean execution independent of Cargo in the
existing JIT library. The new agx-jit.natural sublibrary uses the
[verified builder](0112_programmable_cranelift.md) for an entry with one
runtime word. The command buffers at most 4,096 results and publishes
only when all inputs succeed.

Validate the builtin layout, explicit relevant arguments, definitions
and rewrite guards with the shared scalar admission. Each of the 256
visits consumes a case-tree node or a term in one checked expression.
Restrict calls to earlier straight-line unary or binary helpers and
closed definitions. Preserve argument evaluation in registers, including
discarded arguments. Recursion, hidden arguments and control flow remain
out of scope. The portable interpreter reads the same plan.

Until any check fails, both operands are nonnegative machine integers.
Their sum fits in I64. Check products with an unsigned high-half multiply
and a separate unsigned comparison of the low half with max_int. Truncate
subtraction at zero. OR all failure bits together, including unused
intermediates, then force the result to −1 on failure. The [Agda
model](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) proves equivalence between
this accumulated flag and early exit for an arbitrary trace of guard
outcomes. Agda 2.8.0 with double checking and ag2o in safe mode both
checked it. Instruction selection, inputs to those guards, foreign calls
and executable mappings still require implementation tests.

Use the same pinned Cranelift crates as object generation. The unary
bridge accepts at most 16,384 command words, 2,048 values, one function
and one block. Forbid calls, jumps, branches, external relocations,
traps and code beyond 64 KiB. The C stub copies the verified body to a
private writable mapping, makes it read-execute before publication,
and accounts for page rounding on its OCaml owner. The finalizer
releases the mapping. The call takes a rooted handle and runs without
allocating or releasing the domain lock. Hosts without mappings
interpret the plan. Compiler failures remain explicit errors.

The Rust, Cranelift, JIT and CLI suites covered control transfer
rejection, live handles across garbage collection, scalar admission,
budget edges, overflow, subtraction, unsupported syntax and atomic
batch output. [Paired measurements](../bench/history/2026_12_14_unary_jit/README.md)
show that preparation dominates a single run. Whether to select a
backend by estimated work for small batches remains open.
