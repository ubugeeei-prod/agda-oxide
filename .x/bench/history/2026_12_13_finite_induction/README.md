# Finite set induction on Cubical f92da774

Add `Cubical/Data/FinSet/Induction.agda` to the [694 previous paths](../2026_12_13_lattices/checked.txt).
This gives 695 of 1,257 modules (55.29%). The [earlier check](../2026_12_13_lattices/README.md) stopped at line 89. With [mixed field arguments](../../../decisions/1099_mixed_field_arguments.md)
the following command checks 32 definitions at the default limits.

```sh
ag2o check --jobs 1 --diagnostics compact --include "$root" \
  "$root/Cubical/Data/FinSet/Induction.agda"
```

Agda 2.8.0 accepted an importer of this module and seven dependents.
The combined Ag2O check exhausted its resource budget. The single
Cardinality check also exhausted its budget. Count only complete checks.

## Controls on Apple Silicon

Repeat the [previous control](../2026_12_13_lattices/README.md#controls-on-apple-silicon)
with the baseline binary from 0ae821e1. Both builds reported identical
output for 52 and four definitions. Discard one warmup pair. The
[eight alternating pairs](pairs.csv) had the following medians while
other package checks ran concurrently.

| Build | Wall seconds | User seconds | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 0.92 | 0.88 | 131,129,344 | 7,655,366,167 |
| Mixed fields | 0.92 | 0.875 | 130,965,504 | 7,660,990,677.5 |

Eight small cases agreed with upstream double checking in all four
evaluation modes. They cover an ordinary projection, a recursive
field, both path projection spellings, a bad endpoint and three
non-decreasing calls. Three other upstream acceptances still failed
locally. Two compare a projection with a blocked recursive field
and one hides a call in an unused argument of a constant field.
