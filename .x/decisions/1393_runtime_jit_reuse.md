# Price a prepared program over its expected lifetime

Keep the backend choice explicit on [checked unary handles](../../agda-oxide/semantics/jit/runtime/nat_jit.mli).
The [instruction measurements](../bench/history/2026_12_15_runtime_jit_calls/README.md)
separate preparation and first use from steady calls and count real
batches. Follow [the split between JIT consumers](1390_jit_responsibilities.md)
and the amortization criterion in `dependent-jit-language-spec-v0.1.md`
§22. Handle lifetime and branch demand belong to RuntimeJIT.

The current erased arithmetic entry reached parity around 3,328 inputs
in a fresh batch. With a split, a full batch of successors paid for
native preparation immediately. A half-zero batch needed one reuse.
An all-zero stream approached parity at five full batches. Even though
all three streams use the same code and batch size, the portable
evaluator executes very different amounts of work. A single promotion
threshold based on input count would regress the cheap branch.

A future promotion decision should price the remaining work given a
retained portable handle. Exclude sunk costs and charge repeated
lowering, new preparation, recording and initial dispatch where they
are still outstanding. The experiments start from a checked snapshot
and include fresh or retained handles. They do not measure a live
backend switch. Can a bounded per-entry sample predict subsequent
branch demand cheaply enough to pay for promotion?

The [revision test](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml)
checks that a helper edit leaves the original prepared computation
intact even when the next snapshot reuses the entry number. An entry
index alone cannot identify the program in a cache. General publication
still needs validated dependency, layout, ABI and lifetime evidence.
Neither the experiment nor the test installs a shared cache.
