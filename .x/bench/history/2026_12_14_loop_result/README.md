# Use a loop result in the entry

Run the [driver](../2026_12_14_tail_calls/tail_calls.ml) at e55ef9fa
and with [decision 1215](../../../decisions/1215_loop_result.md).
The control computes the triangular sum with `sum 0 n`.
The two additional versions use the same number of loop iterations.
`--seed` computes `sum n (n ∸ 1)` and `--resume` computes
`n + sum 0 (n ∸ 1)`. All modes compare each result to n(n + 1)/2.
The latter version was outside the previous direct-call restriction.

Use Apple Silicon, OxCaml 5.4.0+ox and Cranelift 0.134.0. Each sample
runs four batches of 4,096 inputs cycling through 1 to 256. Alternate
the order of the backends across five pairs per program. Medians give
process CPU milliseconds and OCaml bytes excluding Rust allocations
and executable mappings.

| Backend | Preparation | [Before](before.csv) | [Direct](direct.csv) | [Seed](seed.csv) | [Resume](resume.csv) |
| --- | --- | ---: | ---: | ---: | ---: |
| Portable | Fresh | 93.609 / 148,016 | 91.011 / 148,528 | 90.385 / 149,744 | 84.951 / 150,864 |
| Portable | Reused | 93.968 / 131,568 | 91.061 / 131,568 | 87.674 / 131,600 | 85.269 / 131,664 |
| Native | Fresh | 9.308 / 191,408 | 9.757 / 191,920 | 9.030 / 196,464 | 8.905 / 210,064 |
| Native | Reused | 8.466 / 131,248 | 8.608 / 131,248 | 7.903 / 131,248 | 8.205 / 131,248 |

The direct loop still emits 152 bytes. Preparation allocates 128
additional OCaml bytes per program. Direct native time rose 4.8%
with fresh preparation and 1.7% on reuse. Seed emits 172 bytes and
resume emits 228. Native reuse allocations stayed constant. Timings on
this shared host include concurrent checker runs.
