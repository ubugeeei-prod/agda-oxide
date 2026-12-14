# Parameterized records

[Decision 1331](../../../decisions/1331_parameterized_records.md) · [Samples](samples.csv)

Before this change both backends refused `Σ` and `_×_`. `sig.agda`
uses the builtin `Σ N.Nat (λ _ → N.Nat)`. `pair.agda` declares a pair
record without parameters, which the backends already compiled. Both
compute `fst (swap (divmod n)) + snd (divmod n) * 100`.

```agda
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

divmod : N.Nat → Σ N.Nat (λ _ → N.Nat)
divmod n = N.div-helper 0 9 n 9 , N.mod-helper 0 9 n 9

swap : Σ N.Nat (λ _ → N.Nat) → Σ N.Nat (λ _ → N.Nat)
swap (a , b) = b , a
```

Build `agda-oxide/bin/ag2o.exe` with `--profile release` on top of
`b3458a1d` on a loaded Apple M2 Max with OxCaml 5.4.0+ox and Cranelift
0.134.0. The inputs are 0, 1,000,003, …, 4,095 × 1,000,003, and every
run matched the expected output byte for byte. Linked executables ran
eight alternating rounds in each order under `/usr/bin/time -lp`, and
`ag2o run --nat` six alternating runs. Each cell is a median.

| Program | Object bytes | Linked instructions | `ag2o run` instructions | `ag2o run` peak bytes |
| --- | ---: | ---: | ---: | ---: |
| sig | 456 | 20,324,958 | 57,129,085 | 5,857,688 |
| pair | 456, identical | 20,351,656 | 56,375,996 | 5,669,284 |

The `Σ` object is byte-identical. Checking the builtin `Σ` module and
substituting its parameters cost 1.34% more instructions and 3.3% more
peak memory in `ag2o run`. The linked difference is run-to-run
variation.
