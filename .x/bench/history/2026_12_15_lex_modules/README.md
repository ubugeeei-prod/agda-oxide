# Splitting the lexer while retaining the cursor improvement

[Decision 1592](../../../decisions/1592_lex_modules.md) · [Lexer](../../../../agda-oxide/syntax/lex/README.md)

## Final comparison

Compare the lexer and parser from `206ffd917` with the same parser and
the split lexer. [Sixteen alternating pairs per operation](split_final.csv)
give the following median changes within pairs. Positive values indicate
more CPU time. The last column counts slower pairs in the table's order.

| Inputs | Scan | Read | Cursor | Parse | Scan and parse | Slower pairs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Processor | −1.10% | +0.51% | +0.66% | −1.37% | −1.43% | 6 / 9 / 9 / 7 / 6 |
| Libraries | −1.01% | +0.11% | −1.40% | +1.35% | −0.34% | 7 / 8 / 6 / 13 / 7 |
| Fixtures | −1.82% | +2.61% | −3.80% | −1.17% | −0.46% | 6 / 11 / 7 / 7 / 8 |
| Standard library | −2.52% | −2.41% | −0.27% | +0.66% | +0.08% | 3 / 7 / 7 / 9 / 8 |

In the [first split](split_first.csv), the plain Agda loop in `Lex` crossed
a module boundary per token. Standard library scans took 2.30% longer
and 11 of 12 pairs were slower. Moving [the loop into the scanner](split_loop.csv)
and closing the final range in token storage brought the median to −1.00%
on the standard library, with a 1.94% increase on fixtures. Both trials
used 12 pairs and an earlier draft of the proof imports with 78 additional
bytes. The final version groups frequently used names from the private
modules and narrows the proof imports.

To check [the earlier improvement](../2026_12_15_cursor_trivia/README.md),
also compare the split lexer against the lexer and cursor from `7e9ef1042`
with the same parser. In [12 more pairs per group](split_1581.csv) all
48 cursor comparisons were faster. Combined times varied, particularly
on the standard library. These trials cover only the syntax pipeline.

| Inputs | Cursor | Parse | Scan and parse | Slower pairs |
| --- | ---: | ---: | ---: | ---: |
| Processor | −17.51% | −2.82% | −2.01% | 0 / 2 / 2 |
| Libraries | −19.32% | −0.45% | +0.76% | 0 / 4 / 7 |
| Fixtures | −22.39% | −2.73% | −0.55% | 0 / 2 / 5 |
| Standard library | −15.88% | −1.96% | +2.51% | 0 / 5 / 9 |

Allocated bytes matched in all 944 pairs. Separate scan controls also
matched for empty input (304 bytes), one byte (320), a 1 MiB name (1,136),
4,096 dense tokens (106,160) and the default token limit (26,631,408).
These counts include measurement overhead.

## Method and fidelity

Build with pinned OxCaml 5.4.0-ox9 and Dune 3.22.2 in the release profile
using one build job and `-O3 -zero-alloc-check all` for the syntax libraries.
Run the wrapped baseline and ordinary candidate serially in one process
on a shared Apple M5 Pro with macOS 26.4.1. Preload immutable snapshots
of sorted Agda sources before timing.

| Inputs | Files | Bytes | Tokens excluding EOF |
| --- | ---: | ---: | ---: |
| `agda-oxide` | 105 | 1,574,728 | 609,189 |
| `lib` | 117 | 1,496,750 | 581,402 |
| `.x/fixtures/owned` and `.x/fixtures/html_syntax` | 1,414 | 728,133 | 191,414 |
| [Agda standard library v2.4](https://github.com/agda/agda-stdlib/tree/2a5a0dec0a3cb5c87468ce101388a513d39dbf10/src) | 1,187 | 5,126,635 | 1,662,762 |

Warm both sides once, alternate the first side and run a full major
collection before each batch. Divide the changes in `Sys.time` and
`Gc.allocated_bytes` by the pass count. Compare the sum of token counts
from `Lex.scan` and, separately, sum the token offsets, lengths, lines,
columns and trivia flags read through EOF. Use the [same cursor and parser
checksums](../2026_12_15_cursor_trivia/README.md#inputs-and-verification)
for the remaining operations.

Outside timing compare source bytes, all token fields and spellings,
literal and natural results, matching and rejection of longer strings,
diagnostics and limits, cursor indices and line starts. All 2,765 successful
parse dumps and 58 rejections matched, including error indices and messages.
The six lexical diagnostics were unchanged. Check token and cursor
equivalence for every two-byte string, all 1,112,064 Unicode scalars and
5,000 random byte strings shorter than 512 bytes with seed 1510. For
random inputs vary the diagnostic limit from 0 to 64 and include plain,
literate, Markdown and TeX variants, with and without code delimiters.
