# Empty record endpoints under --without-K

For [decision 1166](../../../decisions/1166_empty_record_indices.md),
Agda 2.8.0 checked agda-unimath's `foundation-core/maybe.lagda.md`
with `--double-check` and its library flags at revision
`6ccc9c784201eb7c07f0cdc4eb646d20c5d36817`. The earlier Ag2O build
stopped at line 86 column 69. All four evaluators now checked 27
definitions at the default limits. A separate probe of
`elementary-number-theory/addition-integers.lagda.md` reached
`reflection/erasing-equality.lagda.md` at line 41, where the build
did not support `primEraseEquality` under `--without-K`.

Agda and Ag2O both accepted the positive nested constructor example
under `--safe --without-K`. A rigid neighboring argument and a payload
inside the record each caused Agda to report
`SplitError.UnificationStuck` and Ag2O to refuse constructor injectivity.
All 68 native index tests passed.

## Equal-output control

Start from `a8632962` with the changes to `expression.ml` and
`instances.ml` from `a520a547` on both sides. Build the native
`agda-oxide/bin/ag2o.exe` with OxCaml 5.4.0+ox on arm64 macOS.
Use this `Many.agda`, repeating the last two lines with suffixes 0
through 599. The nullary datatype keeps the workload successful before
and after the change. Agda 2.8.0 checked it with `--safe --double-check`.

```agda
{-# OPTIONS --safe --without-K #-}
module Many where
open import Agda.Builtin.Equality using (_≡_; refl)
data One : Set where
  star : One
data Wrap : Set where
  box : One → Wrap

loop0 : (p : _≡_ {A = box star ≡ box star} refl refl) → p ≡ refl
loop0 refl = refl
```

Pass the same path twelve times in one `check --safe --jobs 1`
invocation. Each run printed twelve identical 604-definition summaries.
Use `/usr/bin/time -lp` on the executable, alternate the order in each
pair and discard one warm-up pair. The first version matched record
metadata before ordinary datatypes. Across nine pairs its median wall
time was 0.38 s against 0.33 s. Keep ordinary datatypes first.

The [paired samples](pairs.csv) include warm-ups as pair 0. Medians of
the nine measured pairs with ordinary datatypes first were as follows.

| Build | Wall (s) | User (s) | System (s) | Peak RSS (bytes) |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.38 | 0.33 | 0.02 | 32,800,768 |
| After | 0.36 | 0.32 | 0.02 | 33,292,288 |

The baseline itself varied between the two runs. Peak RSS increased
by 491,520 bytes in the second run. No speedup is claimed.
