# Inferring constructor parameters from earlier fields

[Decision 1385](../../../decisions/1385_branch_fields.md) · [Samples](samples.tsv)

In the [copattern test](../../../../agda-oxide/semantics/elab/clauses/copatterns_test.ml)
the previous checker leaves a hidden tag unsolved. The new checker
computes both projections. Agda 2.8.0 with `--no-libraries --double-check`
and the four Ag2O modes agree on the positive case and five negative
controls. The controls change either payload, change the computation
law's result, omit a clause or reverse the order of two fields.

## Additional projects

The [previous 3,077 files](../2026_12_14_pattern_binders/current.txt)
and [six new files](additions.txt) give [3,083 distinct paths](current.txt)
across 47 projects, at least 32.71% of 9,424. The agda-unimath count
is 1,897 of 3,071. None of these six files depends on Cubical.
The counts are 3,030 with v0.9, 3,033 with 2d159b4d and 3,081 with
f92da774. The union counts each path once.

All 13 files from the [original survey](../2026_12_14_map_domains/README.md#reproduce-the-source-checks)
now pass [individual checks](direct.tsv) at `7c868855` with 254
definitions. The six additions account for 75 definitions. The same
sources passed the upstream Agda double check in that survey.
For each path in the table run the following from the repository root.

```sh
/usr/bin/time -lp ag2o check --eval-mode reference --jobs 1 \
  --diagnostics compact --include .x/fixtures/git/agda_unimath/src "$FILE"
```

The [six additions](modes.tsv) also gave the same definition counts
in cached, native and projection modes without diagnostics.

## Combined checks at b73f4d3c

The [owned libraries](owned.txt) contain **79 modules in 12 libraries**.
`dune build -j 4 @@self` passed. The source lists of the generated
library rules matched `git ls-files 'lib/agda/*.agda'` exactly. Every
rule checks the library with reference, cached, native and projection
evaluation. Ten libraries use safe mode. The two foreign libraries
follow [decision 1328](../../../decisions/1328_agda_libraries.md).

| Library | Modules | Safe |
| --- | ---: | --- |
| `docs_site` | 2 | Yes |
| `editor` | 10 | Yes |
| `ffi_js` | 5 | No |
| `ffi_ui` | 1 | No |
| `markdown` | 19 | Yes |
| `prelude` | 11 | Yes |
| `router` | 3 | Yes |
| `signals` | 5 | Yes |
| `styles` | 3 | Yes |
| `ui` | 16 | Yes |
| `validation` | 3 | Yes |
| `webidl` | 1 | Yes |

Agda 2.8.0 accepted two drivers in a scratch copy of `lib/agda`.
Import all 73 safe modules in one driver with
`{-# OPTIONS --safe --without-K --erasure #-}` and all six foreign
modules in another with `{-# OPTIONS --without-K --erasure #-}`.
Pass `--no-libraries -i .` and one `-i` per library directory.
The first driver needs erasure to import `ui.compile`.

The [combined Cubical replay](../2026_12_14_universe_lines/README.md#combined-replay-at-aa9be853)
passed for 807 distinct modules, four further files and Hexagon.
The [standard library replay](../2026_12_14_extensive_setoids/README.md#other-package-checks-at-the-same-revision)
gave identical output on both streams for all 1,187 files. The 103
agda2hs files passed in one two-job invocation with both library
roots. Indexed multicategories and extensive setoids passed separate
checks with 22 and 377 definitions.

The [six nested projection files](../2026_12_14_nested_projection/additions.txt)
and [twelve application files](../2026_12_14_application_refinement/additions.txt)
passed together with two jobs and 623 definitions. Including the 13
files above gives 31 agda-unimath files and 877 definitions. The wider
47-project inventory remains cumulative.

## Shared workloads

Build both CLIs with OxCaml 5.4.0+ox on Apple M2 Max. Start
`branch_control.agda` with the following lines.

```agda
{-# OPTIONS --safe --without-K #-}
module branch_control where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

data Choice : Set where
  left : Nat → Choice
  right : Bool → Choice

Family : Bool → Set
Family true = Nat
Family false = Bool
```

Append a blank line and this block for each decimal N from 0 through 95.

```agda
packN : Choice → Σ Bool Family
fst (packN (left x)) = true
snd (packN (left x)) = x
fst (packN (right b)) = false
snd (packN (right b)) = b

firstN : (n : Nat) → packN (left n) ≡ (true , n)
firstN n = refl
secondN : (b : Bool) → packN (right b) ≡ (false , b)
secondN b = refl
```

The wrapped variant adds `data Box : Set where` with constructor
`box : Nat → Box` before Family. Change the true branch of Family
to Box, return `box x` for the left payload and expect `box n` in
the first law. The parameter variant uses `data Box (A : Set) : Set where`,
`box : A → Box A` and `Family true = Box Nat` instead.

Use these lines for `driver.agda`. For the two variants rename the
modules and files to `wrapped_control` and `wrapped_driver`, then
`param_control` and `param_driver`.

```agda
{-# OPTIONS --safe --without-K #-}
module driver where
import branch_control
```

Agda double checked all three drivers. Run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --include .`
with four copies of each driver path per invocation. Both builds checked
the same 192 imported laws and printed identical driver summaries.
The branch implementation creates extra local helpers, so checking
the imported module directly reports a different internal definition
count. Warm up both binaries and repeat before, after, after, before
three times. The table gives medians of six samples. Other package
checks ran concurrently.

| Trial | Wall s | User s | RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Direct before | 0.090 | 0.04 | 22,872,064 | 622,097,826 |
| Direct after | 0.085 | 0.04 | 22,839,296 | 621,981,252 |
| Wrapped before | 0.085 | 0.04 | 22,962,176 | 629,486,206 |
| Wrapped after | 0.090 | 0.04 | 22,953,984 | 629,292,184 |
| Parameter before | 0.080 | 0.04 | 22,945,792 | 631,478,892 |
| Parameter after | 0.090 | 0.05 | 23,601,152 | 670,855,326.5 |

The unrestricted prototype added 6.3% instructions for direct values.
Checking only constructor applications still added 6.6% for Box without
parameters. The final version keeps both within 0.04% of baseline.
The parameter case still costs 6.2% more instructions and 655,360 extra
RSS bytes on this repeated example.

| Build | SHA-256 |
| --- | --- |
| Baseline at 335188e3 | `4949f0bcee36cdeb8b3773486bf1cb29afa2c37c23ac8a381c6c80a853f6871a` |
| Final | `60eb87c0f23104593ebde09525bed13d6357b42f2303ee1d10b6049b6b201793` |
