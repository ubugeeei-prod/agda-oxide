# Counting trivia flags

[Decision 1520](../../../decisions/1520_lex_trivia_count.md) · [Lexer](../../../../agda-oxide/syntax/lex/lex.ml) · [Cursor](../../../../agda-oxide/syntax/parse/cursor.ml)

The [20 paired samples per row](count_final.csv) compare `3f7cc700b`
with the eight-byte counter. On a shared Apple M5 Pro with macOS 26.4.1,
OxCaml `5.4.0-ox9` and Dune 3.22.2 built the release libraries with
`-O3 -zero-alloc-check all`. Times are median CPU milliseconds per pass.
Changes are medians of paired ratios minus one. The last column counts
pairs in which the new code took longer.

| Entry point | Inputs | Before | After | Change | Slower pairs |
| --- | --- | ---: | ---: | ---: | ---: |
| Significant count | Processor | 0.564 | 0.067 | −87.37% | 0 |
| Significant count | Libraries | 0.485 | 0.063 | −87.19% | 0 |
| Significant count | Fixtures | 0.248 | 0.042 | −82.62% | 0 |
| Cursor | Processor | 3.198 | 2.836 | −12.41% | 0 |
| Cursor | Libraries | 3.307 | 2.815 | −15.46% | 0 |
| Cursor | Fixtures | 1.266 | 1.068 | −15.29% | 0 |
| Scan and cursor | Processor | 15.388 | 14.947 | −2.61% | 1 |
| Scan and cursor | Libraries | 19.316 | 19.131 | −2.35% | 4 |
| Scan and cursor | Fixtures | 7.166 | 6.975 | −0.98% | 5 |

Allocation matched in every pair. Counting alone registered only the
80-byte counter overhead per batch. The cursor savings persisted in all
60 pairs. With scanning included the effect was smaller and varied more,
especially on fixtures. This measures the work through cursor construction.

## Inputs and checks

Use the same [separate source snapshots](../2026_12_15_lex_word_heads/README.md#workload-and-comparison)
as the first-scalar experiment, in sorted path order.

| Group | Files | Bytes | Tokens | Significant |
| --- | ---: | ---: | ---: | ---: |
| Processor | 101 | 1,569,162 | 607,162 | 319,365 |
| Libraries | 117 | 1,495,034 | 580,752 | 310,921 |
| Fixtures | 1,414 | 728,133 | 191,414 | 97,494 |

Link the old lexer as `Before` and a copy of `cursor.ml` with
`module Lex = Before` alongside the production `Lex` and `Cursor`.
For each file compare the byte partition, token kinds, spellings, ranges,
positions through EOF, significant count, markup and error flags, ordered
diagnostics and omitted count. Check every cursor token index and line
start flag including the end. All matched, including the six fixture
diagnostics. The lexer comparison also passed on each Unicode scalar,
all two-byte strings and 5,000 random strings with varying diagnostic
limits from the first-scalar experiment.

Measure `Lex.significant_count` and `Cursor.cursor_of` on previously
scanned inputs, then `Cursor.cursor_of (Lex.scan source)` with fresh
storage. Use each result's count and check the sum per batch. For each
row, warm both versions once, alternate which runs first, and call
`Gc.full_major ()` outside the counters before each batch. Divide the
changes in `Sys.time ()` and `Gc.allocated_bytes ()` by the pass count
recorded in the CSV.

## Earlier trials

The [identical counter control](count_control.csv) and
[first packed counter trial](count_swar.csv) at `33a648287` built two
copies of the cursor with the driver. Processor cursor time in the control
was 3.971 versus 3.981 ms. The packed trial reduced paired cursor times
by 12.99% to 16.85%. The final measurements above use separate cursor
libraries for both versions.

Earlier `Lex.scan` trials on the same inputs included an
[identical build](keyword_control.csv), [keyword lookup by first byte](keyword_first.csv),
[a shortcut for single blanks](blank_first.csv) and
[a tail-recursive whitespace loop](blank_tail.csv). The keyword trial
increased median paired processor time by 0.06%. The whitespace changes
saved between 0.72% and 3.56%, within the range of the short control runs.
None of these changes shipped.
