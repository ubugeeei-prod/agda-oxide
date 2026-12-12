# Constructor transport

Compare `5d680076` with [decision 0825](../../decisions/0825_constructor_transport.md)
on macOS arm64 with the pinned OxCaml 5.4.0+ox development build.
Alternate order for ten pairs of fresh `agx check --jobs 1` processes
using the default evaluator. The table gives `/usr/bin/time -lp`
medians after dropping the first pair.

| Input | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 10 copies of a 131-definition product module | 0.08 → 0.08 | 0.07 → 0.07 | 23,248,896 → 23,019,520 | 811,000,830 → 784,126,858 |
| Cubical product module without the failing proof | 0.24 → 0.24 | 0.23 → 0.23 | 50,757,632 → 50,692,096 | 2,046,850,064 → 2,046,960,010 |

Use the same file path ten times with `--safe` for the first row.
With `--cubical`, import builtin Nat, Cubical.Path and the interval
primitives. Define `Pair A B` with constructor `pair : A → B → Pair A B`
and path reflexivity by the constant path. Repeat this proof with
suffixes 0 through 127.

```agda
test0 : (n m : Nat) → primTransp (λ _ → Pair Nat Nat) i0 (pair n m)
                    ≡ primTransp (λ _ → Pair Nat Nat) i0 (pair n m)
test0 n m = refl
```

Agda 2.8.0 double-checked this workload. For the second row use a local
copy of `Cubical/Data/Prod/Properties.agda` with its `cubical.agda-lib`
and include the original Cubical directory. Omit only lines 48–49
(`testrefl`) in the measurement copy, so both builds check all 52
remaining definitions. Neither median time changed. Retired instructions
fell 3.3% on the repeated transport workload and rose 0.005% on the
Cubical input.
