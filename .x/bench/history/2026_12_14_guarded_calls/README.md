# Choosing between recursive helpers

Run the [tail call driver](../2026_12_14_tail_calls/tail_calls.ml)
on an Apple M2 Max, OxCaml 5.4.0+ox and Cranelift 0.134.0. Compare
`--chain` at 1701a99b and with [guarded calls](../../../decisions/1229_guarded_calls.md).
Run the new `--guarded` workload between them. All three `--check`
outputs agreed byte for byte on 4,096 inputs cycling from 1 to 256.

The control adds two recursive results, taking 2n − 1 steps. The
guarded program selects one of two sums at 128, taking n steps up
to 128 and n − 1 above. Both compute n(n + 1)/2. Their work differs,
so only the control measures the effect on existing programs.

Each median covers five samples of four checked batches. Report
process CPU milliseconds and OCaml bytes, excluding mapped pages
and Rust allocations. Other jobs ran on this machine.

| Backend | Preparation | [Before](before.csv) | [After](after.csv) | [Guarded](guarded.csv) |
| --- | --- | ---: | ---: | ---: |
| Portable | Fresh | 157.033 / 165,168 | 160.458 / 169,488 | 76.888 / 167,856 |
| Portable | Reused | 156.350 / 132,048 | 160.479 / 132,048 | 76.479 / 132,144 |
| Native | Fresh | 14.663 / 267,888 | 14.530 / 272,208 | 9.441 / 302,896 |
| Native | Reused | 13.243 / 131,248 | 13.044 / 131,248 | 7.721 / 131,248 |

The control stayed at 396 native bytes. Preparation added 1,080 OCaml
bytes per program on both paths. Reuse allocations stayed fixed. The
portable reuse median rose 2.64%. The guarded program used 504 native bytes.
