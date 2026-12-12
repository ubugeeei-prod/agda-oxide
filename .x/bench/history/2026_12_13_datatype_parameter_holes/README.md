# Checking shared parameter annotations

Compare `3e7e3441` with decision 0933 on Darwin arm64 with OxCaml
`5.4.0+ox` and the Dune development profile. The index fixes the
common type before constructor checking, allowing both binaries to
finish. This measures the cost of deferring the header range when
the underscore would already have a solution.

Write `_build/multiset_bench.agda` as follows, repeating the final
two lines with suffixes 0 through 39. Agda 2.8.0 accepts the source
with `--safe --double-check`.

```agda
{-# OPTIONS --safe --without-K #-}
module multiset_bench where
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
data Number : ℕ → Set where
  present : Number zero
data Pair0 (x y : _) : Number x → Set where
  pair0 : (p : Number x) → Pair0 x y p
```

Use `/usr/bin/time -lp` on fresh `agx check --jobs 1` processes
with 16 copies of the same path per call. Alternate binary order and
discard one warm-up pair. All runs exited successfully and reported
82 definitions for every input.

| Median over [nine pairs](samples.csv) | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.04 | 0.04 |
| User seconds | 0.02 | 0.02 |
| Maximum RSS in bytes | 21,037,056 | 20,987,904 |
| Retired instructions | 397,293,080 | 397,916,255 |

Retired instructions rose 0.16%. The timer resolved no change in
median wall or user time.
