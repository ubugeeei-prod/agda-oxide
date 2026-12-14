# Price preparation and reuse at the checked unary entry

The [driver patch](compare.patch) extends the [unary workload](../2026_12_14_unary_jit/README.md)
in a disposable archive of `9ce658e9`. It measures
[RuntimeJIT](../../../../agda-oxide/semantics/jit/runtime/README.md)
on macOS arm64, OxCaml 5.4.0+ox release and Cranelift 0.134.0.
Both backends start from the same checked snapshot through
`Nat_erased.front_end`. Checking, imports, CLI startup and printing
are outside every counter interval. EvalJIT is absent.

## Account for the whole call

Use five rounds with the first backend alternating each round.
Each row gives total retired instructions and managed bytes over
`iterations`. Divide by that count, then take the median per backend.
The process counter uses Darwin's `proc_pid_rusage`. Force a major
collection before each sample. Include result storage, counter and
loop overhead. Validate values after measurement. Managed bytes from
`Gc.allocated_bytes` exclude Rust allocations and executable pages.
Code bytes count the native function body.

| Scope | One measured iteration |
| --- | --- |
| prepare | Prepare a handle, including lowering and optional compilation. Keep all 128 handles alive. |
| first | Call each of those handles exactly once after preparation. Libraries have already been exercised. |
| scalar | Call a retained handle once, cycling over 4,096 inputs for 65,536 calls. |
| fresh | Prepare a handle and invoke one real `Nat_jit.batch`. Retain the handle for verification. |
| retained | Invoke one batch on a previously prepared handle. |
| repeat_N | Prepare once and invoke N complete batches of 4,096 inputs. Keep every result for verification. |

Fresh and repeated samples retain handles until the end of the sample.
They measure construction and use. They exclude subsequent teardown.
Collections inside a sample can affect the totals. Compare the two
backends within a scope. The measured repeated batches need not equal
a sum of separate preparation and invocation medians.

## Arithmetic with no split

The [straight-line entry](arithmetic.csv) computes
max(0, 3n(n+1) + 2(n+1) − 7) on consecutive inputs starting at zero.
The native body is 184 bytes. Figures are median instructions per
iteration rounded to the nearest integer.

| Scope | Inputs | Portable | Native |
| --- | ---: | ---: | ---: |
| prepare | 0 | 53,262 | 1,511,505 |
| first | 1 | 900 | 12,071 |
| scalar | 1 | 884 | 214 |
| fresh | 1 | 54,440 | 1,523,769 |
| fresh | 1,024 | 613,381 | 1,636,182 |
| fresh | 3,200 | 1,801,746 | 1,865,627 |
| fresh | 3,328 | 1,877,251 | 1,879,164 |
| fresh | 3,456 | 1,941,520 | 1,888,031 |
| fresh | 4,096 | 2,293,401 | 1,956,991 |
| retained | 1 | 1,117 | 443 |
| retained | 4,096 | 2,239,627 | 437,154 |

At 3,328 inputs the observed ranges overlap. At 3,200 every portable
sample was cheaper. At 3,456 every native sample was cheaper. A fresh
native batch of 4,096 saved 14.7% of instructions while allocating
58,267 managed bytes against 47,995 portable. Reuse saved 80.5% of
instructions with similar managed allocation (32,803 vs 32,899 bytes).
The first-call and retained-scalar rows also show why a retained call
alone is a poor estimate for the first invocation.

## Hold the branch program fixed

The 200-byte function returns 7 at zero and applies the arithmetic
above to the predecessor otherwise. Use [all zeroes](zero.csv),
[alternating zeroes and successors](mixed.csv) or [all successors](successor.csv).
At position i, a successor input is i + 1. The mixed stream chooses
zero on even positions. Each stream has its own process. Each process
checks the same source and exercises both backends.

| Input stream | Batches per preparation | Portable | Native | Native / portable |
| --- | ---: | ---: | ---: | ---: |
| Successor | 1 | 2,368,269 | 2,055,419 | 0.868 |
| Mixed | 1 | 1,594,924 | 2,055,056 | 1.288 |
| Mixed | 2 | 3,132,226 | 2,509,689 | 0.801 |
| Zero | 1 | 823,085 | 2,052,992 | 2.494 |
| Zero | 4 | 3,294,727 | 3,585,424 | 1.088 |
| Zero | 5 | 4,058,548 | 4,038,616 | 0.995 |
| Zero | 6 | 4,821,663 | 4,493,553 | 0.932 |

Each row includes preparation and all 4,096-input batches listed.
The fifth all-zero batch is close to parity. Removing preparation
changes the comparison. One retained all-zero batch costs 765,119
portable and 453,583 native. The corresponding all-successor counts
are 2,309,385 and 453,584. These observations are specific to this
entry, compiler and machine. Input count alone would price the
two paths incorrectly.

## Check outcomes and reproduce

Before recording, check the 4,096 individual results against the formula
on each backend. Compare exact failures on negative input, overflow,
empty and oversized batches, negative elements, overflow after a valid
prefix and a batch with both overflow and negative input. Check every
measured successful result, input array and backend selection. Refuse
a missing hardware counter or a portable fallback in a native sample.

Set `BENCH` to this directory's absolute path. Use the pinned compiler,
Cargo setup and a clean disposable archive of the revision above.
The temporary C binding is confined to the development executable.

```sh
git apply "$BENCH/compare.patch"
dune build --root . --profile release -j 3 .x/bench/history/2026_12_14_unary_jit/unary.exe
cp _build/default/.x/bench/history/2026_12_14_unary_jit/unary.exe entry.exe
./entry.exe arithmetic > arithmetic.csv
./entry.exe zero > zero.csv
./entry.exe successor > successor.csv
./entry.exe mixed > mixed.csv
```
