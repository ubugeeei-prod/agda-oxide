# Avoid repeated high products in generated folds

[Decision 1276](../../../decisions/1276_bounded_product.md) · [First comparison](samples.csv) · [Portable alternatives](alternatives.csv)

Use the [runtime stride driver and inputs](../2026_12_14_runtime_stride/README.md)
on Apple M2 Max with OxCaml 5.4.0+ox and Cranelift 0.134.0. Compare
`--strided` and `--runtime-stride` against the compiler from 3b46a30d.
For each input, run each variant with `--check`. The portable and
native results agreed across all builds for both sets of 4,096 inputs.

The first version used a separate portable multiplication with no
overflow check. Median CPU time with a reused handle rose from 116.166
to 118.445 ms for the constant case and from 115.415 to 117.849 ms for
the runtime case. Both native loops shrank by 32 bytes.

Repeat with two portable alternatives. Exact uses plain multiplication
and subtraction for both proven operations. Checked shares the ordinary
portable multiplication and subtraction cases. Both variants use the
same optimized native code. Run constant control, exact, checked, then
runtime control, exact, checked, then reverse the entire sequence.
Each row reports the median of ten samples of four batches. Fresh
includes a preparation per batch. Reused excludes preparation. Exclude
source checking and Rust allocation.

| Build | Backend | Preparation | Body bytes | CPU ms | OCaml bytes |
| --- | --- | --- | ---: | ---: | ---: |
| Constant control | Native | Fresh | 216 | 6.103 | 213424 |
| Constant control | Native | Reused | 216 | 5.194 | 131248 |
| Constant control | Portable | Fresh | 0 | 115.901 | 156464 |
| Constant control | Portable | Reused | 0 | 116.167 | 131760 |
| Constant exact | Native | Fresh | 184 | 4.831 | 209168 |
| Constant exact | Native | Reused | 184 | 3.942 | 131248 |
| Constant exact | Portable | Fresh | 0 | 117.795 | 156464 |
| Constant exact | Portable | Reused | 0 | 117.678 | 131760 |
| Constant checked | Native | Fresh | 184 | 4.787 | 209168 |
| Constant checked | Native | Reused | 184 | 3.952 | 131248 |
| Constant checked | Portable | Fresh | 0 | 116.248 | 156464 |
| Constant checked | Portable | Reused | 0 | 116.29 | 131760 |
| Runtime control | Native | Fresh | 212 | 6.169 | 214928 |
| Runtime control | Native | Reused | 212 | 5.239 | 131248 |
| Runtime control | Portable | Fresh | 0 | 115.591 | 159312 |
| Runtime control | Portable | Reused | 0 | 115.231 | 131760 |
| Runtime exact | Native | Fresh | 180 | 4.839 | 210672 |
| Runtime exact | Native | Reused | 180 | 3.936 | 131248 |
| Runtime exact | Portable | Fresh | 0 | 116.867 | 159312 |
| Runtime exact | Portable | Reused | 0 | 117.196 | 131760 |
| Runtime checked | Native | Fresh | 180 | 4.859 | 210672 |
| Runtime checked | Native | Reused | 180 | 3.952 | 131248 |
| Runtime checked | Portable | Fresh | 0 | 115.456 | 159312 |
| Runtime checked | Portable | Reused | 0 | 115.053 | 131760 |

Keep Checked. Reused native CPU fell 23.9% for the constant case and
24.6% for the runtime case. Each native preparation allocated 1,064
fewer OCaml bytes. Reused portable CPU rose 0.11% for the constant case
and fell 0.15% for the runtime case. These small portable differences
do not establish an improvement.

## Linked executable

Build the [runtime series](../../../../agda-oxide/semantics/jit/runtime/README.md#advancing-parameters)
with `main n = series 2 n n` using `ag2o build --nat -o series runtime.agda`
before and after the same code generation change. Pass a single
comma-separated argument containing 0 through 4,095 in order. Every
process printed the expected (n + 1)(4 + n²)/2 for all 4,096 inputs.
A separate `ag2o run --nat` on each build gave identical output.
The SHA-256 of the newline-terminated decimal output was
`047e8dc56b9e2f8b3de5628825b8aedae0de9469da00f69af364e4a270477cd3`.

On the same M2 Max, run before, after, after, before with
`/usr/bin/time -lp` and redirect stdout to a regular file. Discard one
warmup round and take medians over [five rounds](linked.csv), ten
processes per build. This includes startup, parsing and printing.
Compilation and linking are excluded.

| Median | Before | After |
| --- | ---: | ---: |
| Retired instructions | 311,107,287.5 | 244,040,432.5 |
| Cycles | 55,619,096.5 | 43,285,336.5 |
| Peak RSS bytes | 1,409,024 | 1,392,640 |

Retired instructions fell by 21.6%. The 10 ms timer resolution is too
coarse to estimate a wall time speedup on this workload.
