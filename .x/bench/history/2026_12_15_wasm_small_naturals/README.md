# Small naturals with a bignum fallback in the Wasm backend

The Wasm GC backend held every natural in a struct of one `i64` and trapped
past 2⁶³ − 1. It now holds a natural below 2³⁰ − 2 as an `i31ref` of n + 2,
one below 2⁶³ in the `i64` struct, and a larger one as base-2³² limbs
([decision 1365](../../../decisions/1365_wasm_strings.md#naturals-amended)).
Successor, predecessor, addition and the comparisons test for two small
naturals inline. Every other case calls the runtime.

## Measurement

[`wasm_load.mjs`](../../editor/wasm_load.mjs) loads the 10 MB synthetic
input (`synthetic:10000000:long`) into the editor rope compiled with
`--target wasm`, as `core_bench.mjs` loads it into the JavaScript build.
[`wasm_load.agda`](../../editor/wasm_load.agda) gives the host the list
constructors it needs. Each load is checked against the input's length and
line count.

"Before" is `origin/main` at 5d50ca721. "Calls" is the first version of
this change, in which every natural operation called a runtime helper.
"After" adds the inline fast paths. The runs used Node 26.13.1 on Apple
Silicon, on a shared host with a load average of 5–10. Each build ran six
times, interleaved:

| Build | Load, ms (sorted) | Median | Retained after load |
| --- | --- | ---: | ---: |
| Before | 185.2 187.2 193.3 193.9 195.7 196.9 | 193.6 | 20.5 MB |
| Calls | 202.5 203.4 205.1 206.2 207.2 210.9 | 205.7 | 15.1 MB |
| After | 180.8 181.0 181.4 181.7 183.7 183.8 | 181.6 | 15.1 MB |

Compared with the old representation, the load is 6% faster and retains 26%
less heap. With a helper call for every operation, the load was 6% slower,
so the inline fast paths stay. The module grows from 5,035 to 5,805 bytes.

The JavaScript build of the rope is byte-for-byte identical before and
after, so `core_bench.mjs` is unaffected by this change.
