# Delayed postfix projections in PS-Lenses

The [previous 3,406 modules](../2026_12_15_operator_copattern_operands/README.md)
and [three additions](additions.txt) give a lower bound of 3,409 of
9,424 across 47 additional projects. Add these paths to the previous
union before running `LC_ALL=C sort -u`.

PS-Lenses at
[`c528a6b8`](https://github.com/kztk-m/ps-lenses-agda/tree/c528a6b831fea76ce684368b7e22eb4e81961a27)
advances from 20 to **23 of 23** checked modules in each Ag2O
evaluation mode. Delaying overloaded postfix projections restores
`FilterExample` with 457 definitions and the umbrella module `Main`
with its imports. Baseline `dfdf8b07c` reports an unknown principal
argument type at `FilterExample.agda:466:18` in `A-req`.
[Fresh with-pattern relevance](../../../decisions/1576_with_clause_relevance.md)
at `2e59e86f6` restores `Domain/QList` with 101 definitions after
the erased match at `Domain/QList.agda:215:54`. Agda 2.8.0 accepts
these three unchanged modules using standard library `2a5a0dec`.

Run the [original PS-Lenses replay](../2026_12_15_operator_copattern_operands/README.md)
with one process per module and default work limits. With both
changes applied, the 22 modules that checked with delayed projections
alone give byte-for-byte identical checked counts.

## Common checks

Compare both executables on `dfdf8b07c` with the pinned OxCaml
compiler on Apple silicon. Warm both executables once and use
`/usr/bin/time -lp` in before, after, after, before order. For the
Grothendieck command use the
[agda-categories pin](../2026_12_15_projection_captures/README.md).
Both executables report byte-for-byte identical output for 1,581
definitions in `Domain.agda` and 1,128 definitions in
`Categories/Category/Construction/Grothendieck.agda`.

| Workload | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Domain | Before | 0.24 | 0.22 | 76054528 | 2565021277 |
| Domain | After | 0.26 | 0.23 | 76431360 | 2540286868 |
| Domain | After | 0.24 | 0.22 | 76087296 | 2538377546 |
| Domain | Before | 0.25 | 0.22 | 76087296 | 2560133089 |
| Grothendieck | Before | 4.90 | 4.71 | 820969472 | 61395621149 |
| Grothendieck | After | 4.91 | 4.70 | 821641216 | 61392041867 |
| Grothendieck | After | 4.95 | 4.75 | 820969472 | 61354450153 |
| Grothendieck | Before | 4.84 | 4.67 | 820985856 | 61347373331 |

Mean retired instructions fell about 0.9% for Domain and changed
less than 0.01% for Grothendieck. Elapsed samples include concurrent
verification.
