# Unification clause analysis

Compared `f432901ad` with the clause and variance extraction on arm64 macOS
using the pinned OxCaml compiler and the same native flags. Both builds
used the same case tree builders as the native suite. Measurement followed
a full collection and ran the same executable pair in ABBA order.

| Operation | Iterations | Checksum | Fuel used | Allocated bytes |
| --- | ---: | ---: | ---: | ---: |
| Argument variance mask | 120,000 | 120,000 | 120,000 | 51,840,080 |
| Clause inversion | 120,000 | 1,440,000 | 180,000 | 105,600,080 |

The variance row alternates a body using both arguments and one using
only the first, summing returned masks. The inversion row alternates a
zero/successor split with distinct result constructors and a constant
function without a split. Its checksum counts the arities, frozen
variables, and constructor identities of the emitted clauses.

Both variants consumed identical fuel and returned the same results with
the same measured allocations. Each CPU sample took approximately ten
milliseconds. The native suite also produced identical output for all
252 cases with progress enabled.

[Raw samples](samples.csv) · [Decision](../../../decisions/1666_unification_clause_analysis.md)
