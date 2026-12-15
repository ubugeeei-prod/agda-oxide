# Local projection clauses with dependent pair operands

See [the inference order](../../../decisions/1005_generated_swaps.md).
On the [isolated copy of v0.9](../2026_12_13_package_coverage_b15d08d6/README.md#isolated-corner-correction),
Functions.Embedding now checks all 149 definitions. Reference, native,
cached and projection modes agree on all nine selected roots in a
batch. They also retain the [171 pinned successes](../2026_12_13_package_coverage_b15d08d6/README.md#cubical-gains)
with identical output.

## Direct importers

For every Agda file under Cubical with an import matching
`import Cubical\.Foundations\.Equiv\.Properties\b`, and the corrected
module itself, run a fresh `agx check --include <copy> --diagnostics compact <path>`
with a 60-second deadline. The [33 results](corners.tsv) give acceptance
or the first diagnostic location. All finished. The candidate retains
the eight successes at b15d08d6 and adds Functions.Embedding and
Categories.Functor.Properties. All 21 checks that previously stopped
at Embedding:367:38 advance. The other 19 reach further diagnostics.
This experiment changes no fixture or pinned total.

## Control

For a common accepted input rename the copy of Functions.Embedding
to Macro93. Replace lines 365–366 with `      boringSwap = strictEquiv`
at the original indentation, keeping both pattern operands unchanged.
Agda 2.8.0 approves the control under the package flags.
The file has SHA-256 `d582908130d58befb7b07af726c5df02ba654b9e2235a750135d204cd0226be7`.

Use Darwin arm64 development builds with the command above and
`/usr/bin/time -lp`. Alternate the first checker, discard round
zero and compare each pair of stdout files. All reported the same
150 definitions. [Eight measured pairs](control.csv) give the following
medians. Other package checks ran concurrently.

| Build | Wall time | Maximum RSS in bytes |
| --- | ---: | ---: |
| b15d08d6 | 280 ms | 57,319,424 |
| Candidate | 285 ms | 57,368,576 |

The small increases fall within the spread of the samples. The
candidate fixes inference. It makes no performance claim.

## Mutation check

The [new generated swap test](../../../../agda-oxide/semantics/elab/reflection/metaprograms_test.ml)
detected both compiled mutations. Removing the wait for the local pattern
specialized a result to the input projections. Removing the retry after
the local use left a withheld term in a generated clause. The restored
build passed all 44 metaprogram cases and the 3,000-case differential.
