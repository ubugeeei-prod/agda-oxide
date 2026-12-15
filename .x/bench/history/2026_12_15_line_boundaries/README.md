# Text index line boundaries

[Decision 1531](../../../decisions/1531_text_index_line_boundaries.md)
compares `lib/text_index` at `5d7bcf076` with the single boundary array.
OxCaml 5.4.0-ox9 on Apple M5 Pro, macOS arm64, `-O3 -zero-alloc-check all`.
The [final samples](samples.csv) contain 16 alternating pairs per row and
operation. Times are median process CPU nanoseconds per operation. Changes
are medians of within-pair percentages. Allocation subtracts the fixed 80
bytes of counter overhead per batch.

| Input | Bytes per build, before → after | Build ns, before → after | Change | Lookup ns, before → after | Change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Short | 144 → 112 | 95.91 → 90.97 | −5.7% | 36.27 → 35.39 | −2.3% |
| Long ASCII | 65,648 → 65,632 | 127,625 → 125,838 | −1.3% | 275.46 → 266.49 | −2.9% |
| Mixed Unicode | 36,848 → 24,832 | 121,757 → 114,971 | −4.1% | 230.76 → 225.33 | −2.4% |
| Mixed endings | 1,231,360 → 631,344 | 1,103,600 → 907,200 | −18.5% | 151.42 → 144.88 | −4.0% |
| One million lines | 16,250,080 → 8,250,072 | 14,293,250 → 10,041,500 | −30.3% | 241.16 → 236.21 | −1.5% |

Every lookup batch allocated only the counter overhead. Individual samples
varied on the shared machine. Five of the 16 million-line lookup pairs were
slower with the new representation. The allocation saving was identical
across samples.

## Workload

Compile the two copies of `index.mli` and `index.ml` as `Before` and
`Optimized` against the same Dune release builds of Source, Scan and Utf8.
Construct one source before timing each input.

| Input | Bytes as an OCaml string expression | Builds per batch |
| --- | --- | ---: |
| Short | `"aλ😀\r\nβ\n"` | 100,000 |
| Long ASCII | `String.make 262144 'x'` | 40 |
| Mixed Unicode | 1,500 copies of `"-- αβγ 😀 supplementary line\n"` | 70 |
| Mixed endings | 25,000 copies of `"x\r\n\n\r"` | 15 |
| One million lines | `String.make 999999 '\n'` | 2 |

Pass each fresh `Index.create` result through `Sys.opaque_identity` and sum
line counts. For reuse, build one index outside timing. Run 100,000 queries
at byte offsets `i * 104729 mod (length + 1)`, starting at zero. Convert to a
position and back, then clamp `max_int` to the same line's end. Sum the line,
column and both byte offsets. Check every pair's checksum. Warm each variant
with one quarter of a batch, at least once. Run `Gc.full_major ()` before
each batch, outside `Sys.time` and `Gc.allocated_bytes` measurements.

Outside timing, compare line counts, lines, columns, round trips and clamped
line ends at every byte through EOF on the
five inputs and 2,048 documents generated with `Random.State.make [|1531|]`.
Draw a length below 64 and concatenate that many independent uniform choices
from `"x"`, NUL, CR, LF, CRLF, λ, 😀, `"\xff"`, `"\xf0\x90"` and 63 ASCII
`a` bytes. All outputs matched.

## Alternatives

[Reading the ending bytes or packing the width](alternatives.csv) saved
the second array but added a branch for the last line. Short lookups cost
13.5% and 14.6% more respectively. [A final boundary](sentinel.csv)
removed the branch. [Searching from zero](before_skip.csv) still cost
3.9% more on short lookups in a longer run. The final version starts at
one because byte and column zero are always valid predecessors.
