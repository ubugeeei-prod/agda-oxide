# Compiling a runtime natural argument

The [driver](unary.ml) checks a module once, including a unary helper
and a binary helper. Input n evaluates to max(0, 3n(n+1) + 2(n+1) − 7).
Compile from the same checked snapshot in both modes. Only the native
path emits machine code. Before timing, require all 4,096 individual
outputs to match an independent formula, require rejection at max_int,
and require a nonempty native body. Compare each measured checksum too.

The [Agda specification](unary.agda) proves the zero-input and repeated
batch equations over natural numbers. The [test](unary_test.ml) computes
the checksums of the recorded samples from successive differences and
checks the paired run order. The driver checks the executable paths.

Run `dune exec -j 2 .x/bench/history/2026_12_14_unary_jit/unary.exe`
with the workspace compiler and Cargo setup. Measurements use Apple
Silicon macOS, OxCaml 5.4.0+ox and Cranelift 0.134.0, based on d944ba1f
with the shared scalar admission and unary runtime changes. The driver
alternates execution order for [five pairs](results.csv). Times are
median process CPU milliseconds. Byte columns use Gc.allocated_bytes
over the same timed loops. They exclude Rust allocations and executable
pages. Each live native handle holds a 184-byte body in one page.

| Work per sample | Portable ms | Native ms | Portable OCaml bytes | Native OCaml bytes |
| --- | ---: | ---: | ---: | ---: |
| 128 fresh preparations with one call each | 0.124 | 16.849 | 229,456 | 1,444,944 |
| 64 fresh preparations with 4,096 calls each | 19.921 | 10.751 | 44,144,208 | 4,915,792 |
| One retained handle, 2,097,152 calls | 159.271 | 18.597 | 352,321,616 | 33,554,512 |

A single native preparation with one call cost about 132 µs, compared
with 0.97 µs for the portable evaluator. The batch including preparation
ran 1.85 times as fast and retained calls ran 8.56 times as fast.
The portable evaluator allocates its register array per invocation.
Native calls still allocate the successful OCaml result. These timings
exclude source checking, process startup, CLI parsing and output.
There was no earlier equivalent dynamic Nat entry for a before/after
CLI comparison. Small batches remain a case for the portable evaluator.
