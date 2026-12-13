# Dotted constructor heads in HoTT-Intro

The [previous inventory](../2026_12_14_library_ring_core/current.txt)
and [13 more files](additions.tsv) give [2,840 of 9,424](current.txt)
across the 47 additional projects (30.14%). HoTT-Intro/Agda at
`58adeebcba674ec5babf2d7790ad9b348f5c03a3` moves from 5 to 18 of 101
files. Keep this project distinct from the older `hott_intro` fixture.

Before the [pattern change](../../../decisions/1232_forced_heads.md)
the checker rejected the successor at `book/06-universes.agda:119`.
Replay the 18 paths under `.x/fixtures/git/hott_intro_agda` in
inventory order with `ag2o check --jobs 1 --diagnostics compact
--eval-mode MODE --include ROOT FILES...`. Reference, cached, native
and projection modes produced identical output with empty stderr.
The additions account for 2,735 definitions.

Upstream Agda 2.8.0 checked the same chapters under `--no-libraries`.
On a separate copy we also removed `--allow-unsolved-metas` from the
option pragmas and checked `book/16-finite-types.agda` and both chapter
13 and chapter 8 exercises with dependencies. All 18 files passed.
Only the original fixture bytes contribute to coverage.

Chapter 17 exhausted the Ag2O checking budget. An independent run
of `univalent-combinatorics/OEIS-A000001.agda` was stopped at about
6 GiB RSS. The upstream `all.agda` check fails in `book/W-types.agda`
at the recursive map and the equation on line 554. No project-wide
success is inferred from the chapter checks.

## Control for multi-clause functions

Use OxCaml 5.4.0+ox on the Apple M2 Max. Compare 5d7ac946 with the
changed checker. Save this input as `control.agda` and repeat the
three lines defining `f0` for suffixes 1 through 199.

```agda
{-# OPTIONS --safe --without-K #-}
module control where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
data Box : Nat → Set where
  pack : (x : Nat) → Box (suc x)
f0 : (n : Nat) → Box n → Nat
f0 _ (pack zero) = 0
f0 _ (pack k) = k
```

Agda 2.8.0 accepted the 202 definitions with double checking.
Pass the path 24 times per process to `/usr/bin/time -lp ag2o check
--jobs 1 --diagnostics compact --no-libraries`. Alternate the order
across [six pairs](pairs.csv) after a warmup pair. Each output matched
the baseline byte for byte. Other checks ran concurrently.

| Build | Median wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.130 | 0.13 | 24,813,568 | 1,389,409,182 |
| After | 0.135 | 0.13 | 25,034,752 | 1,393,975,258.5 |

Median instructions rose 0.33% and peak RSS grew by 216 KiB.
The timer reports individual samples to one hundredth of a second.
