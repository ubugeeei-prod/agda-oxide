# Native branch word selection

Compare `19926b81b` with [native word selection](../../../decisions/1566_native_branch_word_selection.md)
on Apple M5 Pro, OxCaml 5.4.0+ox and Cranelift 0.134.0. Build the native CLI
with Dune's default profile. The [runtime test](../../../../agda-oxide/jit/runtime/nat_jit_test.ml)
generates the wide cases. The controls return a Boolean for zero or
successor and build and sum the countdown list
[in the runtime guide](../../../../agda-oxide/jit/runtime/README.md#lists-and-other-data).

Inspect `ag2o dump clif --nat --max-dump-bytes 1048576 SOURCE` and
`ag2o build object --nat SOURCE`. Count each printed value assignment once.
The table includes two smaller branch schedules that the baseline compiles.
The 63-word schedule now emits an object. Its 513 block parameters include
the input and eight headers carrying their fuel and state.

| Program | Assignments before → after | Object bytes before → after |
| --- | ---: | ---: |
| Boolean | 17 → 14 | 400 → 392 |
| Countdown list | 144 → 136 | 824 → 800 |
| Seven calls, 58 state words | 1,663 → 830 | 15,128 → 13,864 |
| Eight calls, 42 state words | 1,451 → 755 | 12,336 → 11,264 |
| Eight calls, 63 state words | refusal → 1,051 | refusal → 17,656 |

For compilation, run the object command in a fresh process. For execution,
link once with `ag2o build --nat` and run with 512 comma-separated inputs
`73 * i mod 385` for indices 0 through 511. Check every linked output
against the corresponding natural or Boolean result and compare each
emitted object with its compiler's first object. Warm each command six
times and collect 41 pairs. Rotate workload order and alternate the
compiler order within each pair.

[Raw samples](samples.csv) retain whole-process CPU and elapsed times.
Savings are medians of paired CPU differences with 95% order-statistic
intervals.

| Program | Compile saving ms | Linked saving ms |
| --- | ---: | ---: |
| Boolean | 0.247 (−0.747 to 0.595) | −0.094 (−0.285 to 0.175) |
| Countdown list | −0.252 (−0.786 to 0.357) | 0.054 (−0.120 to 0.180) |
| Seven calls, 58 state words | 3.620 (2.715 to 4.930) | 3.039 (2.787 to 3.537) |
| Eight calls, 42 state words | 2.687 (1.619 to 3.077) | 2.937 (2.404 to 3.290) |

The small controls have intervals containing zero. On the 42-word
schedule, paired elapsed time fell by 4.603 ms for compilation and
2.921 ms for linked execution. The elapsed interval for 58-word
compilation contains zero.

Pinned Agda and the JIT and linked AOT agree on the reference values,
including the 63-word result at input 512. At 513 both native commands
exhaust the fuel without printing a partial batch. The 64-word neighbor
still checks in Agda and hits the state limit in both native commands.
