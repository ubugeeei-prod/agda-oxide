# Equality erasure warning under --without-K

[Decision 1168](../../../decisions/1168_equality_erasure_warning.md)
changes primitive declaration checking. The evaluator is unchanged.

Compared arm64 macOS native builds on OxCaml 5.4.0+ox from `a8632962`
with the same pending instance and index changes. For each root, run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --include "$src" "$file"`
with `src` set to the pinned agda-unimath source directory. Each sample
starts a new process. Reverse the order for the middle pair.

| Root | Baseline seconds | Patched seconds | Baseline RSS bytes | Patched RSS bytes |
| --- | --- | --- | --- | --- |
| foundation-core.identity-types | .02, .02, .02 | .02, .04, .02 | 18825216, 18792448, 18792448 | 18759680, 18776064, 18759680 |
| With-K control | .01, .03, .01 | .01, .01, .01 | 9977856, 10010624, 10010624 | 9961472, 9977856, 9945088 |
| reflection.erasing-equality | .02, .02, .02 | .01, .01, .02 | 18874368, 18841600, 18857984 | 18857984, 18874368, 18874368 |

The first two controls checked 40 and two definitions respectively on
both builds. Their median wall times were unchanged. The last root
previously stopped at line 41 and now checks one definition. Its timings
measure different results. Agda 2.8.0 `--double-check` accepted a copy
of the source and both dependencies with the original library file.

The with-K control was a standalone file named `enabled.agda`.

```agda
{-# OPTIONS --with-K --safe #-}
module enabled where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
primitive primEraseEquality : ∀ {a} {A : Set a} {x y : A} → x ≡ y → x ≡ y
recover : (p : 1 + 1 ≡ 2) → primEraseEquality p ≡ refl
recover p = refl
```

The two checkers agreed on eight controls. They accepted the file above,
warned for the plain declaration under `--without-K`, and accepted the
calculation with that warning suppressed. Both rejected safe mode with
K disabled, promotion of the selected warning to an error, an invalid
primitive signature, equating erasure to an arbitrary proof between
distinct variables, and the function eta example from decision 0664.

Checking the larger pushouts import reached an unsolved implicit argument
in `synthetic-homotopy-theory/universal-property-pushouts.lagda.md` at 349:12.
