# Generalized pattern lambdas

Compare 8f0db5e8 with the [generalized helper change](../../../decisions/0973_generalized_clauses.md)
using OxCaml 5.4.0+ox development builds on Darwin arm64. For equal
work, copy v2.4 Codata.Musical.Colist.Infinite-merge to `Params.agda`,
name the module `Params`, and change `∀ xss` in the signature of
`Any-merge` to `∀ {a p} {A : Set a} {P : Pred A p} xss`. Both
executables returned identical output for 53 definitions.

Time fresh processes with `/usr/bin/time -lp agx check --include <src>
--include <dir> <dir>/Params.agda`. Discard a warm-up pair and
alternate order across [seven pairs](checks.csv). Agda checked the
original source concurrently.

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 1.06 | 1.05 |
| User seconds | 1.01 | 1.00 |
| Peak RSS bytes | 188,334,080 | 188,334,080 |
| Retired instructions | 9,241,236,970 | 9,241,092,704 |

Peak RSS was unchanged. The differences in time and instructions
were within the spread of runs of the same executable.
