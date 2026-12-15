# Interval unification modules

Compared `89d59afb1` with the interval extraction on arm64 macOS using
the pinned OxCaml compiler and the same native flags. The reference and
candidate ran in ABBA order. Each operation used fresh evaluator state
and a full collection before measuring with `Sys.time` and
`Gc.allocated_bytes`. Setup was shared within each native executable,
outside the repeated operation under test.

| Operation | Iterations | Checksum | Fuel used | Allocated bytes |
| --- | ---: | ---: | ---: | ---: |
| Interval normal form | 100,000 | 4,800,000 | 11,600,000 | 532,800,080 |
| Face assignment | 40,000 | 1,920,000 | 7,700,000 | 936,320,080 |
| Rigid clause inclusion | 20,000 | 10,000 | 8,800,000 | 254,560,080 |

The normal form input was `(c ∨ c) ∧ (¬j ∨ k)`, where
`c = (i ∨ j) ∧ (¬i ∨ k)`. The checksum counted literals in the
result. The assignment input contained 96 distinct positions alternating
dense and sparse indexes. Every input repeated its assignments and every
second input added a contradictory assignment. The checksum counted
entries in successful results. The rigid comparison used 80 two-literal
conjunctions. Every second right-hand side omitted one conjunction. The
checksum counted successful inclusions.

Both builds report identical checksums, fuel, and allocation. The short
CPU samples varied across runs, so the measurement establishes resource
parity for these inputs. The normal unification executable also produced
identical output for all 252 native cases with `AGX_TEST_PROGRESS=1`.

[Raw samples](samples.csv) · [Decision](../../../decisions/1626_unification_interval.md)
