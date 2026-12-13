# Record indices in Graded Type Theory

Adding [14 files](additions.tsv) to the
[previous inventory](../2026_12_14_forced_heads/current.txt)
gives [2,854 of 9,424](current.txt) across 47 additional projects
(30.28%). Graded Type Theory at fbe73619ae02 moves from 73 to
87 of 472 files. The [linear index change](../../../decisions/1233_record_indices.md)
allows `Definition.Untyped` to pass its inversion lemma.

Use the [manifest](../../../fixtures/manifest.json) revisions.
Run `ag2o check --jobs 1 --diagnostics compact --eval-mode MODE
--include .x/fixtures/git/graded_type_theory
--include .x/fixtures/git/standard_library/src FILES...`
on the additions in table order. Reference, cached, native and
projection outputs matched byte for byte with 7,259 definitions
and empty stderr. For the upstream check, register both pinned
libraries in an isolated library file. Run Agda 2.8.0 with
`--no-default-libraries` on a module importing those 14 modules
under the original library flags. All imports passed.
`Definition.Untyped.Properties` is still blocked on the argument
to `PE.cong` at line 147 and contributes no success.

A separate attempt to check all 87 graded files in a single invocation
exhausted the budget at file 36, `Downward-closed.agda`. The same
636 definitions passed both in isolation and in the 14-file batch.
The table counts checked modules. It does not claim that all 87 files
fit in a single invocation.

## Declaration cost

Compare c760dfda and the isolated record index change on Apple M2 Max,
OxCaml 5.4.0+ox. Repeat the declarations starting at `data D0` for
suffixes 0 through 199, changing all three names in each copy.
The 604 definitions passed Agda 2.8.0 with double checking.

```agda
{-# OPTIONS --safe --without-K #-}
module control where
open import Agda.Builtin.Nat using (Nat)

record Pair : Set where
  constructor pair
  field fst snd : Nat

data D0 : Pair → Set where
  wrap0 : (x y z : Nat) → D0 (pair x y)
get0 : ∀ {p} → D0 p → Nat
get0 (wrap0 x y z) = z
```

Pass `control.agda` 24 times to `/usr/bin/time -lp ag2o check
--jobs 1 --diagnostics compact --no-libraries`. Alternate starting
build across [six pairs](pairs.csv) after one warmup pair.
All outputs matched byte for byte. Other jobs shared the machine.

| Build | Median wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.195 | 0.19 | 26,542,080 | 1,957,196,356.5 |
| After | 0.195 | 0.19 | 25,755,648 | 1,966,862,344 |

The extra checks raised median instructions by 0.49%. Wall and user
medians stayed unchanged at this resolution.
