# Face restriction modules

Compared `80687b276` with the face extraction on arm64 macOS using the
pinned OxCaml compiler and the same native flags. Runs alternated in ABBA
order. All inputs were built before timing. Each operation ran after a
full collection and reported `Sys.time`, `Gc.allocated_bytes`, and the
change in the shared evaluator fuel. Both variants produced the following
result for every sample.

| Operation | Iterations | Checksum | Fuel used | Allocated bytes |
| --- | ---: | ---: | ---: | ---: |
| Direct capture restriction | 60,000 | 240,000 | 9,060,000 | 298,080,080 |
| Nested shared restriction | 20,000 | 80,000 | 2,940,000 | 256,320,080 |
| Oversized capture rejection | 60,000 | 660,000 | 0 | 80 |
| Sibling face maps | 60,000 | 300,000 | 0 | 62,400,080 |
| Transport line comparison | 60,000 | 30,000 | 720,000 | 6,240,080 |

The direct closure captures a face variable twice around a depth-20
shared value independent of that face. The nested closure captures two
references to a depth-18 shared value containing the face variable.
Both rows alternate endpoint assignments and count changed values.
The oversized closure has 49 captures. The fourth row applies two
opposing assignments to a face-projected closure and checks both returned
endpoints. The fifth compares depth-40 application syntax with separately
constructed equal and unequal terms and counts successes.

CPU time was comparable across the two samples per variant. The two
native test executables also produced byte-identical progress and summary
output for all 252 cases.

[Raw samples](samples.csv) · [Decision](../../../decisions/1646_unification_faces.md)
