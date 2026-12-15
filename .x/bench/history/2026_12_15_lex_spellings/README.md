# Reading single-byte token spellings

[Decision 1564](../../../decisions/1564_lex_spellings.md) · [Lexer](../../../../agda-oxide/syntax/lex/lex.ml)

A six-second macOS `sample` profile of a serial `ag2o check` process
over three repetitions of the [46 standard library roots](../2026_12_11_parallel_stdlib_roots/roots.txt)
found 42 top-of-stack samples in `Lex.text`, 21 in `scan_word` and 19
in `keyword`. Garbage collection, evaluation and scope lookup had more
samples than any of these. The experiment concerns the spelling reader.

Compare `d7fefd40a` and the same tree with each `lex.ml` experiment.
Build both with OxCaml 5.4.0-ox9, Dune 3.22.2 and the release profile
on a shared Apple M5 Pro running macOS 26.4.1. The lexer uses
`-O3 -zero-alloc-check all`. The SHA-256 hashes of the two CLI binaries
for the baseline and table experiment were
`27ee025f610cf820f4cc8bca060e6b44b29ef1437a0ff1ad3aca93e3f137af96`
and `7d26d4d90f7b8ecc59aaed176186152e333af6b245a5cc5b136d55f29a806e85`.
The direct copy binary was
`bf3dd0a0195529daf12bdcb902860ae80322dc486d872abb1be79eae8cdded69`.

## Sharing single bytes

Read just the start and end offsets of the token. Return an empty string
at EOF, use `Iarray.init 256 (fun i -> String.make 1 (Char.chr i))`
to hold immutable one-byte strings and keep `String.sub` for longer text.

[Syntax samples](spellings.csv) compare both lexers in one process using
the [same measurement and differential checks](../2026_12_15_lex_boundaries/README.md#method-and-fidelity).
For the extra standard library group, use every `.agda` file under
`src` at v2.4, revision `2a5a0dec0a3cb5c87468ce101388a513d39dbf10`.
For each existing snapshot read `Lex.text` at each index through EOF,
pass the result to `Sys.opaque_identity` and sum the lengths. Check the
sum against the source size. Separately time a fresh scan and parse.
Use the median percentage change within 16 alternating pairs per row.

| Group | Files | Tokens | Spelling CPU | Allocated bytes per pass before → after | Scan and parse CPU | Slower scan and parse pairs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Processor | 101 | 607,535 | −24.53% | 10,214,395 → 3,505,675 | +0.04% | 9 |
| Libraries | 117 | 581,402 | −26.19% | 9,759,379 → 3,341,763 | −1.14% | 5 |
| Fixtures | 1,414 | 191,414 | −30.19% | 3,450,593 → 1,360,385 | +0.63% | 10 |
| Standard library | 1,187 | 1,662,762 | −26.03% | 28,716,368 → 10,681,280 | −2.66% | 5 |

All 64 spelling passes were faster. The steady-state allocation savings
were 60.58–65.76%. A separate probe of the table initializer measured
6,152 allocated bytes after subtracting the 80-byte counter cost, and
769 reachable words on this 64-bit host. Every fresh process below pays
for that table. The parser rarely needs a spelling copy, so its allocation
changed by less than 0.02%.

Across all 2,819 files, token fields and spellings, diagnostic spans,
counts and flags matched. All 2,761 successful parser dumps matched
byte for byte. The remaining 58 parser rejections gave identical token
dumps, messages and indices. The six lexer diagnostics were unchanged.
All 65,536 two-byte strings, 1,112,064 Unicode scalars and 5,000 random
inputs including literate variants passed the same lexer comparison.

## Fresh process checks

Run each executable under `/usr/bin/time -lp` with timing output redirected
to a separate file. Start a fresh process with these arguments for every
sample. The standard library is extracted under `.tools/lex/end`.

```
ag2o check --jobs 1 --diagnostics compact --color never --no-libraries --include .tools/lex/end/standard_library/src/ FILES
```

Time from process launch through exit using `Unix.gettimeofday`, including
the time wrapper, import I/O, initialization and output. Sum child user
and system CPU time using `Unix.times`. Record retired instructions and
peak RSS in bytes from the wrapper. Warm each pair once and alternate
which version runs first. Compare exit status, stdout and stderr byte for
byte in every pair, including warmups. The CSV hashes identify outputs
after that comparison.

[Individual checks](trials.csv) use 14 pairs per row. Base, Nat and
List are `Data.Nat.Base`, `Data.Nat.Properties` and `Data.List.Properties`.
Owned checks `agda-oxide/syntax/lex/lex.agda`, `lib/text_source/source.agda`
and `agda-oxide/syntax/parse/parse.agda` together. Invalid is
`.tools/lex/end/Invalid.agda` containing `module Invalid where\n\xff\r\n{- broken`
with the indicated bytes. Budget adds `--max-bytes 5000` to Nat.
The [batch](batch.csv) uses the 46 paths above in order, substituting
`.tools/lex/end` for `.x/fixtures/git`. Run eight pairs with all roots
in each process. Invalid exited 1 and Budget exited 3. All other checks
succeeded.

| Input | Median wall ms before → after | Paired wall | Slower pairs | Paired CPU | Paired instructions | Paired peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Base | 76.99 → 72.02 | +3.04% | 7 | −1.72% | −1.34% | −0.31% |
| Nat | 1,161.25 → 1,052.53 | +3.46% | 7 | −1.52% | −0.45% | −0.17% |
| List | 840.02 → 892.23 | −0.18% | 7 | −1.02% | −0.18% | −0.05% |
| Owned | 67.92 → 67.96 | −0.80% | 5 | −0.75% | −0.51% | −0.19% |
| Invalid | 28.74 → 30.06 | −0.79% | 7 | −0.25% | −1.31% | +0.23% |
| Budget | 28.18 → 28.92 | −2.34% | 6 | −0.45% | +0.63% | +0.31% |
| Batch | 10,233.94 → 8,086.05 | −10.82% | 3 | −0.18% | −0.23% | +3.29% |

The change in each pair can differ from the ratio of the two column
medians. Under concurrent builds, even [six control pairs](control.csv)
using the original binary on both sides gave wall changes of −0.35%,
−8.83%, −13.82% and −2.62% on Base, Nat, List and Owned. Corresponding
instruction changes were −0.21%, −0.03%, −0.07% and −0.12%. Wall time
alone cannot establish an improvement here. Every batch pair used more
peak memory with the spelling table. Median RSS rose from 175.77 to
181.23 MiB, despite allocating fewer bytes during spelling reads.

## Copying a single byte directly

Repeat the same syntax measurements with no spelling table. All trials
return the empty string at EOF and retrieve just the two boundaries.

| Spelling CPU, 16 pairs | Processor | Libraries | Fixtures | Standard library |
| --- | ---: | ---: | ---: | ---: |
| [Use String.sub](range.csv) | +0.30% | −0.27% | −1.39% | −1.61% |
| [Always copy a single byte](fresh.csv) | −0.53% | −6.33% | −8.12% | −5.89% |
| [Guard the copy with two conditions](direct.csv) | +1.53% | +1.73% | −1.55% | +1.32% |
| [Handle longer strings first](copy.csv) | −2.64% | −2.97% | −9.30% | −5.66% |

The second row lost reuse of a whole one-byte source. The third used
checked byte access and required both a one-byte token and a longer
source before copying. The last used `String.sub` for longer tokens and
returned the source itself for a one-byte source. Only then did it read
the byte at the stored start with `String.unsafe_get` and write it into
a fresh byte with `Bytes.unsafe_set`. The variants differ in both checks
and branching, so they do not isolate the cost of either.

For the last row, fresh scan and parse CPU changed by −1.51%, −1.86%,
−0.93% and −1.33% at identical allocation. Five of 64 pairs were slower.
The spelling pass had nine slower pairs and saved 16 allocated bytes
per nonempty file at EOF. Each candidate passed the complete differential
checks above.

The following [process measurements](copy_trials.csv) and
[46-root checks](copy_batch.csv) use the final direct copy variant on
the same inputs. Workload on the host had fallen. Compare within each
pair, as the absolute times across experiments include that change.

| Input | Median wall ms before → after | Paired wall | Slower pairs | Paired CPU | Paired instructions | Paired peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Base | 31.61 → 31.60 | +0.61% | 9 | +0.28% | −0.28% | +0.12% |
| Nat | 288.07 → 293.84 | +1.46% | 10 | +1.54% | −0.12% | −0.01% |
| List | 544.74 → 547.87 | −0.94% | 6 | −0.34% | −0.09% | −0.02% |
| Owned | 75.98 → 75.54 | +1.17% | 8 | +0.46% | −0.08% | 0.00% |
| Invalid | 8.87 → 8.97 | +2.08% | 12 | +1.98% | +0.14% | +0.31% |
| Budget | 9.26 → 8.98 | −1.75% | 6 | −1.60% | +0.05% | +0.15% |
| Batch | 3,699.94 → 3,796.77 | +0.02% | 4 | +0.03% | −0.21% | +0.02% |

The batch retired fewer instructions in each pair, with no consistent
improvement in wall time, CPU time or peak RSS.

## Replay after host load fell

Repeat the same successful inputs and pair ordering for each variant.
A negative number is a reduction in wall time or peak memory. Each table
cell is the median of the changes within the pairs.

| Trial | Base | Nat | List | Owned |
| --- | ---: | ---: | ---: | ---: |
| [Original twice, 6 pairs](replay_control.csv), wall | −1.23% | −0.25% | −2.02% | +0.88% |
| [Table, 8 pairs](replay_table.csv), wall | −2.04% | −2.63% | +0.67% | −0.75% |
| Table, peak RSS | −0.19% | −0.25% | +0.02% | −0.19% |
| [Direct copy, 8 pairs](replay_copy.csv), wall | +0.10% | +0.41% | −1.05% | +0.53% |
| Direct copy, peak RSS | +0.12% | −0.02% | 0.00% | +0.02% |

In [four more batch pairs](replay_batch.csv), the table reduced median
paired wall time by 13.84%, CPU by 7.00% and instructions by 0.17%.
It increased median paired peak RSS by 1.20%. The first two pairs took
longer and used more peak memory, while the last two took less time
and used less peak memory. Across both runs, ten of twelve batch pairs
used more peak memory with the table. These results leave the overall
time savings uncertain.
