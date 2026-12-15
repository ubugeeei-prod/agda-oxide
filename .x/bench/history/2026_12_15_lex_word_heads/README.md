# Scanning the first scalar of a word

[Lexer](../../../../agda-oxide/syntax/lex/lex.ml) · [Decision 1510](../../../decisions/1510_lex_word_heads.md)

The [final run](samples.csv) compares `Lex.scan` at `1d0421d7d` with the
first-scalar change on an Apple M5 Pro running macOS 26.4.1. OxCaml
`5.4.0-ox9`, Dune 3.22.2, release profile, `-O3 -zero-alloc-check all`.
Each row reports medians across 30 pairs. The percentage is the median
of the within-pair changes. Allocation is per pass, rounded to bytes.

| Files | Bytes | Tokens | CPU ms before | CPU ms after | Paired change | Allocated bytes, both |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Processor (101) | 1,569,162 | 607,162 | 20.466 | 18.087 | −11.53% | 31,312,603 |
| Libraries (117) | 1,495,024 | 580,752 | 19.859 | 17.284 | −13.38% | 29,680,216 |
| Fixtures (1,414) | 728,133 | 191,414 | 7.610 | 7.071 | −6.76% | 8,410,127 |

All 90 pairs took less CPU time with the new lexer and allocated the
same number of bytes. The times cover lexing only.

After the source and parser changes on `b071c0a39`, a [second run](combined.csv)
repeated the differential and 12 pairs per group. The library inputs grew
by 10 bytes. Median paired CPU changes were −10.81%, −10.74% and −8.27%
respectively, with identical output and allocations in both builds. The
machine was shared, so compare timings within a pair.

## Workload and comparison

Build the baseline `lex.ml` and `lex.mli` under the module name `Before`
beside the changed `Lex` in one native executable. Take all `.agda` files
recursively under `agda-oxide`, `lib`, and the union of
`.x/fixtures/owned` and `.x/fixtures/html_syntax`, respectively. Sort
paths in byte order and load each file into its own immutable `Source.t`
before timing. Each pass scans each source once with defaults, including
constructing and growing fresh token storage. Consume the token count of
each result through `Sys.opaque_identity` and check the total.

Warm each scanner with one batch. Alternate which scanner runs first in
each pair. Run `Gc.full_major ()` before each batch outside the counters.
Divide the differences in `Sys.time ()` and `Gc.allocated_bytes ()` by
the number of passes per batch (3, 5 and 12 respectively). The allocation
figures include the fixed counter overhead.

Outside timing, check that token slices partition each input. Compare kind
names, spelling bytes, offsets, lengths, lines and columns through EOF,
significant count, markup flag, error flag, ordered diagnostic kinds and
ranges, and omitted count. The two builds agreed on all 1,632 files
(including six fixture diagnostics), every Unicode scalar as a separate
input, every two-byte string, and 5,000 random byte strings. The latter
used `Random.State.make [|1510|]`, lengths below 512 and diagnostic limits
cycling from 0 to 64.

## Exploratory pairs

These runs used the same lexer baseline and files at `5022dd6e2`.
The figures are median paired changes in processor, library and fixture
order. Each variant includes the preceding change.

| Variant | Pairs per group | Processor | Libraries | Fixtures |
| --- | ---: | ---: | ---: | ---: |
| [Identical scanners](control.csv) | 4 | +0.31% | −0.68% | −0.03% |
| [Consume the first scalar once](first.csv) | 8 | −3.75% | −3.10% | −1.77% |
| [Classify single ASCII words directly](single.csv) | 8 | −7.54% | −9.24% | −5.21% |
| [Include single Unicode words](scalar.csv) | 10 | −12.38% | −10.71% | −9.02% |

The first two changes were slower in three and two of the eight fixture
pairs respectively. With direct Unicode classification every pair improved
in the exploratory run and both longer runs.
