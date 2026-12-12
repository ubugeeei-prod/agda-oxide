# Generalized suspension helpers

Compare `5cc2da89` with the changed checker on 256 signatures that both
check. Import `Agda.Builtin.Coinduction` and `Agda.Builtin.Equality`,
enable `--guardedness --safe`, declare `variable A : Set`, and repeat the
following with distinct names from `p1` through `p256`.

```agda
p1 : (x : A) → ♭ (♯ x) ≡ x
p1 x = refl
```

Run `agx check --jobs 1 --safe` with the same source path repeated 12
times per fresh process. All stdout matched byte for byte, with 768
definitions per file. Use the workspace OxCaml switch and macOS
`/usr/bin/time -lp`. Alternate execution order for nine measured pairs
after one warmup pair. See [raw measurements](control.csv).

| Median | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.09 | 0.09 |
| User seconds | 0.07 | 0.08 |
| Peak RSS bytes | 23,183,360 | 23,609,344 |
| Instructions | 908,432,100 | 949,601,349 |

Instructions rose 4.5% and peak RSS rose 1.8% on this stress case.
Each signature now closes both helper types and the forced body over
the additional argument. The extra work preserves the type argument
even when a suspension survives in the signature.
