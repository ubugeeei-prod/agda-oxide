# Two recursive results in one expression

Use the [driver](../2026_12_14_tail_calls/tail_calls.ml) on Apple Silicon,
OxCaml 5.4.0+ox and Cranelift 0.134.0. Compare `--resume` at 79203728
and with [shared fuel](../../../decisions/1225_sequential_calls.md).
The additional `--chain` case replaces the input addend with a primitive
recursion that counts up from zero. It executes 2n − 1 steps instead of
n − 1, using both a tail loop and a fold. Both compute n(n + 1)/2.
The previous backend rejected this expression.

As in the [earlier measurements](../2026_12_14_loop_result/README.md),
each sample checks every output across four batches of 4,096 inputs
cycling from 1 to 256. Report median process CPU milliseconds and OCaml
bytes over five samples, excluding Rust allocations and mapped pages.
Run before, chain and after sequentially, alternating backend order
within each process. Other tests were running on the same host.

| Backend | Preparation | [Before](before.csv) | [After](after.csv) | [Chain](chain.csv) |
| --- | --- | ---: | ---: | ---: |
| Portable | Fresh | 73.029 / 150,800 | 72.982 / 151,216 | 156.512 / 165,168 |
| Portable | Reused | 72.806 / 131,664 | 72.965 / 131,664 | 156.628 / 132,048 |
| Native | Fresh | 8.194 / 210,000 | 8.291 / 210,480 | 14.691 / 267,888 |
| Native | Reused | 7.238 / 131,248 | 7.213 / 131,248 | 13.055 / 131,248 |

The one-loop control stayed at 228 native bytes. Preparation grew by
104 OCaml bytes per portable plan and 120 per native program. Fresh
native time rose 1.18%. Both reuse allocations were unchanged. The
two-loop program occupies 396 native bytes. The extra portable scratch
for the second loop costs 96 bytes per batch on reuse.
