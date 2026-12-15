# Building the parser cursor from trivia flags

[Decision 1581](../../../decisions/1581_cursor_trivia.md) · [Lexer](../../../../agda-oxide/syntax/lex/lex.ml) · [Cursor](../../../../agda-oxide/syntax/parse/cursor.ml)

## Final comparison

[Twenty alternating pairs per operation](cursor_final.csv) compare
`341805ad0` against the same source with the inlined visitor. Each
percentage is the median of the changes within pairs. Cursor times are
median CPU milliseconds per pass over the group. The last column counts
slower pairs for cursor construction, parsing existing tokens and scanning
plus parsing, in that order.

| Inputs | Files | Cursor ms before → after | Cursor | Parse | Scan and parse | Slower pairs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Processor | 101 | 3.431 → 2.793 | −18.63% | −3.16% | −4.44% | 0 / 6 / 4 |
| Libraries | 117 | 3.268 → 2.693 | −18.44% | −1.73% | −1.51% | 0 / 3 / 6 |
| Fixtures | 1,414 | 1.068 → 0.858 | −20.24% | −4.62% | −1.80% | 1 / 5 / 7 |
| Standard library | 1,187 | 9.763 → 8.189 | −16.24% | −1.73% | −1.59% | 0 / 7 / 5 |

Allocated bytes matched in every pair. The cursor allocated 1,292,227,
1,261,331, 585,049 and 3,731,840 bytes per pass respectively, rounded
to whole bytes including the counter cost. No new storage survives
construction. These measurements cover the parser in one process.

## Trials and controls

At `dfdf8b07c`, link the baseline as a wrapped library and the candidate as
the regular lexer and parser. Even identical sources had different times
in this arrangement. Repeat with the library roles reversed to check how
sensitive the result is to compiled code placement. In the reversed run
the CSV still labels the original as `before`.

| Median cursor change | Processor | Libraries | Fixtures | Standard library |
| --- | ---: | ---: | ---: | ---: |
| [Identical sources, 6 pairs](cursor_control.csv) | +6.00% | +9.84% | +3.39% | +1.14% |
| [Read one flag by index, 12 pairs](cursor_flag.csv) | −8.75% | −2.55% | −6.87% | −4.36% |
| [Visit significant tokens, 12 pairs](cursor_iter.csv) | −18.76% | −20.46% | −20.15% | −17.55% |
| [Visitor with library roles reversed, 16 pairs](cursor_mirror.csv) | −16.38% | −20.31% | −23.90% | −13.71% |

The indexed accessor kept a separate call to read the line. It increased
parse time by 2.59% on libraries and 2.24% on fixtures. The visitor read
the line inside the same bounded pass and improved cursor time in all
112 pairs across the two library arrangements. Full scan and parse savings
were smaller. For example, reversing the roles gave only a 0.12% median
reduction on fixtures and seven of 16 pairs were slower. The final trial
above labels all callback arguments and uses the updated parser on both
sides.

## Inputs and verification

Build each trial with pinned OxCaml 5.4.0-ox9 and Dune 3.22.2 in the
release profile with one build job. The syntax libraries use
`-O3 -zero-alloc-check all`. Run both implementations serially in one
process on a shared Apple M5 Pro with macOS 26.4.1.

Use the [same 2,819 files](../2026_12_15_lex_spellings/README.md#sharing-single-bytes),
including all 1,187 Agda standard library v2.4 sources. Preload one
immutable snapshot per file. For each operation warm both implementations,
then alternate which one runs first and collect a full major cycle before
each timed batch. Divide the changes in `Sys.time ()` and
`Gc.allocated_bytes ()` by the number of passes in the CSV.

- Construct `Cursor.cursor_of` on existing tokens, pass the result through
  `Sys.opaque_identity` and sum the significant counts.
- Run `Parse.parse` on existing tokens. Sum declaration counts for successes
  and the negated error index minus one for rejections.
- Repeat the parse operation with a fresh `Lex.scan` on every input.

Check the sums on each timed batch. Outside timing compare every cursor
index and line flag through EOF in addition to the [full spelling,
diagnostic and parse comparisons](../2026_12_15_lex_boundaries/README.md#method-and-fidelity).
All 2,761 successful parser dumps and all 58 rejections matched. The
six lexical diagnostics were unchanged. The final comparison also
checked cursor entries on every two-byte string, every Unicode scalar
and 5,000 random byte strings, including the literate variants.
