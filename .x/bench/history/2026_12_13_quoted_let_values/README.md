# Quoting a let that captures one variable

Compare `8afeb129` and the change in [decision 0945](../../../decisions/0945_quoted_let_values.md)
using the workspace OxCaml 5.4.0+ox build on macOS. Use the `let_prefix`
fixture in `quotation_test.ml` with module name `Control` and an extra
`open import Agda.Builtin.List`. Append 96 pairs like the following with
indices from 1 to 96.

```agda
term1 : (n : Nat) → kind (quoteTerm (let x = n + 2 in x)) ≡ 1
term1 n = refl
tc1 : (n : Nat) → see (let x = n + 2 in x) ≡ 1
tc1 n = refl
```

Each fresh process checks twelve occurrences of this path with
`agx check --jobs 1 --safe`. All stdout matched byte for byte, with 386
definitions per check. Both builds return the observable tag for a
definition. The underlying definition changes from the private let to
addition. Exact syntax is checked separately by the regression suite.

Use `/usr/bin/time -lp` after one warm-up per build, alternating order
across [nine measured pairs](control.csv). Medians include startup.

| Build | Wall seconds | User seconds | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.12 | 0.09 | 25,051,136 | 1,053,898,869 |
| After | 0.11 | 0.09 | 25,755,648 | 1,080,233,583 |

Substitution costs 2.5% more instructions and median peak RSS grows by
2.8% on this concentrated workload. The short wall times give no clear
evidence of a speedup.
