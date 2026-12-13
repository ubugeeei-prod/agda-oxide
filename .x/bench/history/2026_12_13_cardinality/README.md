# Sheaf diagrams and finite cardinality

The [previous 695 paths](../2026_12_13_finite_induction/README.md)
plus these two files give 697 of 1,257 (55.45%) on Cubical f92da774.
Check each file individually with the checkout on the include path,
one reference job, compact diagnostics and default limits.

| Module under Cubical | Definitions | Change |
| --- | ---: | --- |
| Categories/DistLatticeSheaf/Diagram.agda | 207 | [Copied instance projections](diagram.md) |
| Data/FinSet/Cardinality.agda | 117 | [Function transport](transport.md) and [nested projections](../../../decisions/1105_nested_sibling_fields.md) |

Agda 2.8.0 accepted both import groups, including the dependents.
Ag2O stopped in DistLatticeSheaf.Base at line 149, Quiver.Reachability
at line 188 and FinSet.Quotients at line 89. These contribute no passes.

## Equal-output controls on Apple Silicon

Follow the [finite induction procedure](../2026_12_13_finite_induction/README.md#controls-on-apple-silicon)
for eight alternating pairs each. Both binaries reported identical
output for 52 and four definitions. The table gives medians while
other checks ran concurrently. Each pair of rows has its own baseline.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| e957ff7b | 0.88 | 0.845 | 131,063,808 | 7,646,506,113 |
| [Through 95694e46](combined.csv) | 0.89 | 0.85 | 131,080,192 | 7,646,845,595.5 |
| e957ff7b | 1.23 | 1.11 | 131,031,040 | 7,668,481,021 |
| [Including nested fields](nested_combined.csv) | 1.195 | 1.105 | 131,104,768 | 7,668,543,262.5 |
| Transport v1 | 1.175 | 1.085 | 131,022,848 | 7,663,800,876 |
| [v1 with nested fields](nested_pairs.csv) | 1.17 | 1.08 | 131,096,576 | 7,664,147,177 |

For a focused control on the last pair of builds, supply the payload
`{A = (X .fst ≃ Y .fst) ≃ Fin (factorial (card Y))}` at line 626 of
Cardinality in a renamed module with the library options. Both checked
117 definitions. In one pair user time increased from 38.17 to 43.45 s,
RSS from 2,388,033,536 to 2,394,390,528 bytes and instructions by 0.059%.
