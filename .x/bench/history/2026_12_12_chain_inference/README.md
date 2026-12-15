# Type inference in right-associated chains

Compare the Darwin arm64 development build at `82abfa3d` with the
[chain change](../../../decisions/0857_chain_inference.md) on pinned
OxCaml. Use the positive case from [heads_test.ml](../../../../agda-oxide/semantics/elab/expressions/heads_test.ml)
in module Control, importing Agda.Builtin.Nat, Agda.Builtin.Equality
and Agda.Builtin.Sigma with their original names. Replace ℕ with Nat.
To make both builds accept the same chain, name the first function
before `test` and pass `arr make` as the first step.

```agda
make : Box → Σ (Σ Nat (λ _ → Nat)) family
make e = (n e , n e) , n e , refln e
```

Agda 2.8.0 accepted this input with double checking. Repeat the path
64 times per fresh `agx check --jobs 1` process. Discard one warm-up
pair, alternate order for nine pairs and record `/usr/bin/time -lp`.
All pairs gave byte-identical output with 12 definitions for each
input. [Samples](samples.csv) give these medians.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.19 | 0.09 | 20,561,920 | 1,837,091,429 |
| After | 0.19 | 0.09 | 20,529,152 | 1,836,843,656 |

The instruction difference is below 0.02%. These samples establish a
control for an accepted input. The unannotated chain only passes after
the change.
