# Constant strides in a natural fold

[Decision 1266](../../../decisions/1266_constant_strides.md) · [Samples](samples.csv)

Build the [driver](../2026_12_14_tail_calls/tail_calls.ml) using
`dune build .x/bench/history/2026_12_14_tail_calls/tail_calls.exe`.
Relink the same driver with nat_jit.ml from 84dbc21c for the old
control. Compare the two `--changing --check` runs byte for byte.
Check `--strided --check` against 3n(n + 1)/2 on the same inputs
1 through 256 repeated 16 times. Both backends agreed on all 4,096
inputs. The new case starts at zero and adds three each call.

On Apple M2 Max with OxCaml 5.4.0+ox and Cranelift 0.134.0, run
before, after, stride, then the reverse order. Use `--changing`
for both controls and `--strided` for stride. Report ten-sample
medians of four batches, with or without preparation per batch.
Exclude source checking. OCaml allocation excludes Rust memory.

| Build | Backend | Preparation | Body bytes | CPU ms | OCaml bytes |
| --- | --- | --- | ---: | ---: | ---: |
| before | Native | Fresh | 160 | 4.517 | 198704 |
| before | Native | Reused | 160 | 3.788 | 131248 |
| before | Portable | Fresh | 0 | 95.086 | 153200 |
| before | Portable | Reused | 0 | 94.913 | 131696 |
| after | Native | Fresh | 160 | 4.532 | 200496 |
| after | Native | Reused | 160 | 3.799 | 131248 |
| after | Portable | Fresh | 0 | 95.261 | 154992 |
| after | Portable | Reused | 0 | 95.159 | 131696 |
| stride | Native | Fresh | 216 | 6.169 | 212848 |
| stride | Native | Reused | 216 | 5.201 | 131248 |
| stride | Portable | Fresh | 0 | 115.841 | 155888 |
| stride | Portable | Reused | 0 | 116.216 | 131760 |

The control uses 448 more bytes per preparation. Reuse allocation
and native size are unchanged. All four control CPU medians rose by
less than 0.4%. The larger stride costs an additional checked product
in setup and in each iteration.

## End-to-end checks

The [CLI tests](../../../../agda-oxide/bin/agx_test.ml) sum a progression
starting at 2 with stride 3. For 0 through 4,096 the runtime and
executable match (n + 1)(4 + 3n)/2. The C object caller accumulates
each successive term independently. The last valid answer is 25,180,162.
The next input exhausts the budget. Maximum input reports overflow.

Seven additional Agda-checked programs including a mixed stride and
a 35-argument function matched independent formulas on a total of 12,391 inputs
per backend across JIT and linked AOT. Two C hosts also exercised
0 through 4,096 and the failure boundaries. Eight unsupported shapes
were refused. In a successor chain surrounding a recursive addition,
three successors on the parameter and addition of three each reduced
the maximum outer chain from 236 to 233. Both spellings charge four
visits for the update.
