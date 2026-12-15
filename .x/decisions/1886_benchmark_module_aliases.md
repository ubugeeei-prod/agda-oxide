# Name the benchmark module origins at their call sites

The benchmark executable names the runtime JIT, LSP I/O, and JSON-RPC
modules in the consuming source. The functions in the LSP benchmark
library use an RPC alias scoped to each function. The word selector has
a local name inside its existing test. The corresponding snake_case
paths remain visible in these bindings.

The compiler printed identical inferred interfaces for the LSP
benchmark library. All 76 named benchmark cases, formatting, and the
strict source line audit passed. Three JIT controls retained their
outputs and allocations. The LSP controls retained each request and
response size and the counts for disk imports. The warmed instruction
means are within one percent in all five workloads.

[Measurements](../bench/history/2026_12_15_benchmark_module_aliases/README.md)
