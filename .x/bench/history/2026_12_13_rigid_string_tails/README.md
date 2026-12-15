# Neutral character list tails

Compare `d895efd9` with the revised string conversion on a safe module.
Reuse the `replicate`, `len` and `f` definitions from the character
inference test in [pragmas_test.ml](../../../../agda-oxide/semantics/elab/declarations/pragmas_test.ml).
Declare `Case` once, then repeat the signature and clause with names
`ok1` through `ok192`. The last index of `Case` independently determines
the implicit character, so both builds check all declarations.

```agda
data Case : Nat → Nat → Char → Set where
ok1 : (law : ∀ n {c} → Case (f n c) n c) → ∀ n → Case (f (suc n) ' ') (suc n) ' '
ok1 law n = law (suc n)
```

Use the workspace OxCaml switch and macOS `/usr/bin/time -lp` on
`agx check --jobs 1 --safe` with the file repeated 12 times per fresh
process. After a warmup pair, alternate build order over nine pairs.
Stdout matched byte for byte with 196 definitions per file.
See [raw results](control.csv).

| Median | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.11 | 0.11 |
| User seconds | 0.10 | 0.10 |
| Peak RSS bytes | 25,575,424 | 24,920,064 |
| Instructions | 1,115,691,524 | 1,101,614,003 |

Instructions fell 1.3% in this workload. Elapsed and user time were
unchanged at timer resolution.
