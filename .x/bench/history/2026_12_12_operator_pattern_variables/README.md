# Operator parts in clause patterns

Compare `f5068d6a` with [decision 0826](../../../decisions/0826_operator_pattern_variables.md)
on Darwin arm64 using pinned OxCaml 5.4.0+ox in the Dune development
profile. Module `patterns_bench` imports builtin naturals renaming Nat
to ℕ, booleans and equality. Repeat the last two lines for suffixes 0
through 95.

```agda
record R : Set where
  field _⊆_ : ℕ → ℕ
open R
select0 : ℕ → R
select0 x ⊆ z = x
```

Agda 2.8.0 accepted the module with double checking. Each fresh
`agx check --jobs 1` process received 16 copies of the path. All builds
reported 195 definitions per copy. Alternate order, discard one warm-up
pair and record nine pairs per comparison with `/usr/bin/time -lp`.

Checking for projections only after a second parse increased median
retired instructions from 458,163,550 to 479,890,995 (+4.7%).
[First comparison](late_check.csv)

With the early projection check, median retired instructions changed
from 458,785,091 to 459,121,173 (+0.07%). Median peak RSS fell from
20,955,136 to 20,791,296 bytes. Wall and user medians stayed at 0.05 s
and 0.03 s across both trials. Other work ran concurrently.
[Final comparison](samples.csv)
