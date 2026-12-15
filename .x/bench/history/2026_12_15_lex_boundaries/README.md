# Token boundaries and storage

[Decision 1548](../../../decisions/1548_lex_boundaries.md) · [Lexer](../../../../agda-oxide/syntax/lex/lex.ml)

Store three 32-bit words per token and a final offset. Across 1,632
files the lexer allocated **22.25–23.48% less**. The full scan and parse
allocated 10.40–10.89% less. The time effect varied with the workload.
All tests used pinned OxCaml 5.4.0-ox9, Dune 3.22.2, release profile and
`-O3 -zero-alloc-check all` for the lexer on a shared Apple M5 Pro running
macOS 26.4.1.

## Paired syntax measurements

Compare `f91a575be` with the change on [the original inputs](storage_final.csv)
and [the same files with the new proof](storage_replay.csv). Each column
gives the median of 24 within-pair CPU time changes. The last column gives
the number of slower scan-and-parse pairs out of 24.

| Inputs | Scan | Read tokens | Parse existing tokens | Scan and parse | Slower pairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| Processor | +1.07% | −2.25% | −1.17% | −1.15% | 7 |
| Libraries | −2.66% | −3.16% | −1.46% | −2.47% | 8 |
| Fixtures | −10.78% | −5.15% | −2.88% | −6.00% | 4 |
| Processor, replay | −1.78% | −3.41% | −5.85% | −3.87% | 0 |
| Libraries, replay | −1.79% | −5.92% | −3.96% | −4.77% | 2 |
| Fixtures, replay | −7.24% | −4.89% | −4.43% | −5.40% | 0 |

The first processor scan alone was slower in 14 pairs. Its change is
smaller than the variation seen in the identical-source control below.
The allocation reduction repeated in every pair.

A [third run on `2a96031b7`](storage_combined.csv) included intervening
parser changes on both sides of the comparison. Across 12 pairs per
group, the median changes for scan and parse together were −5.82%,
−4.56% and −3.73% in the same order. All 36 pairs were faster. The
processor and library scans alone were slower in three and two pairs
respectively.

| Replay inputs | Files | Input bytes | Tokens | Scan bytes before | Scan bytes after |
| --- | ---: | ---: | ---: | ---: | ---: |
| Processor | 101 | 1,570,022 | 607,535 | 31,312,603 | 23,959,515 |
| Libraries | 117 | 1,496,750 | 581,402 | 29,680,227 | 22,713,475 |
| Fixtures | 1,414 | 728,133 | 191,414 | 8,410,129 | 6,539,281 |

The original processor group had 1,569,162 bytes and 607,162 tokens.
Single calls to `Lex.scan` in the replay, including the fixed allocation
counter cost, gave these additional controls.

| Source | Tokens | Before, bytes | After, bytes |
| --- | ---: | ---: | ---: |
| Empty | 0 | 304 | 304 |
| One byte | 1 | 320 | 320 |
| 1 MiB name | 1 | 1,392 | 1,136 |
| Dense parentheses | 4,096 | 138,672 | 106,160 |
| Default token limit | 1,000,000 | 34,825,456 | 26,631,408 |

## Full checks

[Checker samples](storage_check.csv) compare two release executables at
`2a96031b7` differing only in `lex.ml`. Both use the updated proof input.
Run `Check.run ~safe:true ~eval_mode:Core.Cached ~path` on one preloaded
snapshot per process. Warm once, collect, then time 1, 12 or 60 checks per
process respectively. Alternate process order in 12 pairs per file. Both
versions produced the same declarations, remaining steps and warning count.
The lexer specification also passed in reference, native and projection
modes, with 477 declarations and 99,618,323 steps left in every mode.

| Source | Median CPU ms before → after | Paired change | Slower pairs | Allocated bytes before → after |
| --- | ---: | ---: | ---: | ---: |
| `agda-oxide/syntax/lex/lex.agda` | 63.360 → 61.445 | −1.51% | 5 | 173,758,368 → 173,223,840 |
| `lib/text_source/source.agda` | 2.831 → 2.722 | −4.00% | 3 | 4,976,375 → 4,934,135 |
| `.x/fixtures/owned/recursive_nat.agda` | 0.096 → 0.093 | −1.23% | 5 | 205,369 → 203,577 |

Thirteen of the 36 checker pairs regressed in time. These small samples
show consistent allocation savings. They do not establish a general
type-checking speedup.

## Method and fidelity

Use the sorted `.agda` files under `agda-oxide`, `lib` and the union of
`.x/fixtures/owned` and `.x/fixtures/html_syntax` as three groups. Preload
one immutable snapshot per file. Link the original lexer, parser and
lossless dump modules as a wrapped baseline library alongside the
production libraries. Compare every kind, start, length, spelling, line,
column, natural value and literal result through EOF, including matching
each spelling and rejecting a longer one. Require a gap-free, byte-exact
partition. Compare ordered diagnostic kinds and spans, omitted counts,
significant counts and markup and error flags.

The complete lossless dumps from 1,574 successful parses matched byte for
byte. The other 58 files gave identical parser messages, token indices and
token dumps. The six lexical diagnostics matched. Repeat the lexer comparison
on every two-byte string, every Unicode scalar and 5,000 random byte strings
of lengths below 512 (seed 1510, diagnostic limits cycling from 0 to 64).
Also scan each random string under all three literate suffixes and inside
Markdown and TeX code blocks.

Measure `Lex.scan`, a sequential `Lex.token` pass through EOF summing its
fields and trivia flags, `Parse.parse` on existing snapshots, and fresh
`Parse.parse (Lex.scan source)`. Check the counts or checksums each time.
Warm both implementations with one batch and alternate the first one
each round. Force a major collection outside the counters before each batch.
Divide the changes in `Sys.time ()` and `Gc.allocated_bytes ()` by the
number of passes recorded in the CSV. The host was shared, so compare
within each pair.

## Alternatives

At `ce60bb23f`, the [identical source control](storage_control.csv)
used six pairs. Processor, library and fixture scan times moved by
−1.82%, −1.61% and +1.00%. The following rows give paired changes for
reading every token with each alternative, in eight pairs per group
except the last row, which used ten.

| Trial | Processor | Libraries | Fixtures |
| --- | ---: | ---: | ---: |
| [Branch on last token](storage_branch.csv) | +20.62% | +20.63% | +16.10% |
| [Final offset, next index](storage_sentinel.csv) | +10.87% | +11.32% | +4.99% |
| [Final offset, fourth word of current row](storage_adjacent.csv) | +3.46% | +3.59% | +2.84% |
| [Separate offsets and positions](storage_split.csv) | +7.71% | +7.74% | +6.97% |
| [Concrete index first, scalar loads](storage_bounds.csv) | +4.75% | +2.06% | −2.14% |
| [Paired loads alone](storage_pairs.csv) | −2.67% | −2.94% | −6.88% |
| [Concrete index first and paired loads](storage_fast.csv) | −3.74% | −2.92% | −6.17% |
