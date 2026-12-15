# Pattern binders in inverse maps

[Decision 1384](../../../decisions/1384_pattern_binders.md) · [Samples](samples.tsv)

The [reduced test](../../../../agda-oxide/semantics/elab/expressions/heads_test.ml)
uses an inverse that takes apart a nested pair. Agda 2.8.0 with
`--no-libraries --double-check -i .` and all four Ag2O evaluation modes
agree on the four bodies. The explicit valid inverse used to fail at
the new pair. The inferred component still passes and the two invalid
inverses still fail.

## Additional projects

The [3,077 distinct paths](current.txt) cover at least 32.65% of the
9,424 files in 47 projects. The [previous inventory](../2026_12_14_map_domains/current.txt)
and [four additions](additions.txt) bring agda-unimath to 1,891 of 3,071.
All four are independent of Cubical. This gives 3,024 with v0.9, 3,027
with 2d159b4d and 3,075 with f92da774. The union counts each file once.

For each added file run the following with the pinned agda-unimath
sources, setting MODE to reference, cached, native or projection.

```sh
/usr/bin/time -lp ag2o check --eval-mode "$MODE" --jobs 1 \
  --diagnostics compact --include .x/fixtures/git/agda_unimath/src "$FILE"
```

The [four modes](modes.tsv) returned identical output with no diagnostics
at default limits. The formatted build repeated the reference checks.
The two arithmetic laws yielded 31 and 29 definitions and the two
Cauchy product modules yielded 40 and 3. All four passed the
[upstream Agda check](../2026_12_14_map_domains/README.md#reproduce-the-source-checks)
in the original 13-file survey. Ag2O now checks seven of those files.
All six remaining roots stop at line 59 of
`foundation/dependent-binomial-theorem.lagda.md`.

The candidate repeated the [combined package checks](../2026_12_14_extensive_setoids/README.md)
for all 812 counted Cubical modules and all 1,187 standard library
modules. Standard library output and diagnostics matched the control
byte for byte. Indexed multicategories also passed with 22 definitions.

## Cost on a shared input

The control places the two indices in separate binders so both versions
accept it. Start `control972.agda` with the following declarations.

```agda
{-# OPTIONS --safe --without-K #-}
module control972 where
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

record Inverse {A B : Set} (f : A → B) : Set where
  field
    from : B → A
    law : ∀ y → f (from y) ≡ y

pack : {A B : Set} {f : A → B} (g : B → A) →
  (∀ y → f (g y) ≡ y) → Inverse f
pack g p = record { from = g ; law = p }

swap : {A : Set} {P : A → Set} →
  Σ A (λ a → Σ A (λ _ → P a)) → Σ A (λ _ → Σ A P)
swap (x , y , p) = y , x , p

self : {A : Set} (x : A) → x ≡ x
self _ = refl
```

Append one blank line and the following pair of lines for each decimal
suffix N from 0 through 127.

```agda
sampleN : {A : Set} {P : A → Set} → Inverse (swap {A} {P})
sampleN = pack (λ (y , x , p) → x , y , p) self
```

Agda double checked the file. On Apple M2 Max with OxCaml 5.4.0+ox,
run `/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact`
with four copies of the path. Warm up both builds and repeat before,
after, after, before three times. The baseline is the production code
at `47e3b616`. The candidate precedes formatting. All output matched
byte for byte, four checks of 519 definitions per invocation.

| Median of six | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.135 | 0.110 |
| User seconds | 0.08 | 0.06 |
| Peak RSS bytes | 24,715,264 | 23,961,600 |
| Retired instructions | 927,885,726 | 746,481,310.5 |

Instructions fell 19.6% on this repeated example. Package replays
ran concurrently, so the short wall times include scheduler noise.

| Input | SHA-256 |
| --- | --- |
| Control | `3b0bfe465dd6901a19ef4e3260b95a2e4e122a9d87f88228fdd7aad2b7145073` |
| Baseline | `828fbb3bc3d9dca11f68ac8ddc1cec40e54634a86fc9ec2ac9d24fc0168b17ce` |
| Candidate | `4cafcb547211595ef45c2b455f290743cb1c1343598cbd49d28d2c2e877b981f` |
| Formatted build | `4949f0bcee36cdeb8b3773486bf1cb29afa2c37c23ac8a381c6c80a853f6871a` |
