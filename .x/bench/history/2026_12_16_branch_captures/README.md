# Comparing stuck calls through a pattern lambda

On an Apple M5 Pro running macOS, compare release builds of 8d89c4b1c
and the [branch capture change](../../../decisions/2228_branch_captures.md)
with OxCaml 5.4.0+ox. Each pair alternates which process starts first.
Use `/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact` and
compare stdout byte for byte. All runs succeeded.

Use the positive `go` case from
[metas_inversion_test.ml](../../../../agda-oxide/semantics/elab/constraints/metas_inversion_test.ml)
with `suc (aux n)` in the true arm. Use Agda's builtin Bool, Nat and
Equality, spelling ℕ as Nat. Replace the final equality with 512 copies
numbered 1 through 512 of the following declaration.

```agda
same1 : (k : Nat) (b : Bool) (n : Nat) → go k b n ≡ go (zero + k) b n
same1 k b n = refl
```

The reducible sum makes both builds accept exactly the same input.
Agda 2.8.0 double-checked the 516-definition Batch module.

| Input | Mean wall (s) | Mean user (s) | Mean peak RSS (bytes) | Mean retired instructions |
| --- | ---: | ---: | ---: | ---: |
| [Batch](batch.csv) | 0.04375 → 0.05750 | 0.020 → 0.020 | 26,449,920 → 26,421,248 | +0.50% |
| [Copy1 through Copy8](repeat.csv) | 0.18125 → 0.17750 | 0.13250 → 0.13125 | 36,302,848 → 35,743,744 | −0.09% |

The first series took 31% longer by wall time on a busy host. User time
was two timer ticks on every sample. The second series ran eight copies
with distinct module names in one invocation to reduce startup noise.
Three of those eight pairs still took longer. Neither series establishes
a general speed improvement.
