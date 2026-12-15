# Auto-inlined selectors in agda-unimath

[Decision 1407](../../../decisions/1407_inline_selectors.md) · [Additions](additions.txt) · [Checks](probes.tsv) · [Modes](modes.tsv) · [Controls](cases.tsv) · [Library timing](library.tsv) · [Selector timing](samples.tsv)

## Additional projects

Adding two files to the [previous 3,181](../2026_12_15_explicit_roots/current.txt)
gives [3,183 of 9,424](current.txt) across 47 projects (33.78%).
Agda-unimath now has 1,910 of 3,071. Both additions are independent of
Cubical. The counts with one Cubical revision are 3,130 with v0.9,
3,133 with 2d159b4d and 3,181 with f92da774.

## Original files

Both [pinned files](https://github.com/UniMath/agda-unimath/tree/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817/src/synthetic-homotopy-theory)
failed on the same termination check at line 93 of
`descent-circle-function-types.lagda.md`. Both now pass with
14 definitions each at the default limits. The two paths are absent
from the [earlier inventory](../2026_12_15_nested_point/current.txt).

Set `U=.x/fixtures/git/agda_unimath/src`. Run each file separately with
`ag2o check --jobs 1 --diagnostics compact --include "$U" "$FILE"`.
The diagnostic baseline is the earlier ag2o1004 build with SHA-256
`8d95c0be01c6e63885cdfbb08a9498c6c0c9a822d1ee6f229a8ad6857b051f55`.
The candidate relinked `definitions.ml` with the available objects
from `b2cff1a8`. Each candidate command ran again under
`/usr/bin/time -lp` with `--eval-mode MODE` for all four evaluators.
All exited zero, reported the same definition count and emitted no
diagnostics. Timings include startup under concurrent load.

Agda 2.8.0 checked both new files in a private copy of all 199
dependency sources and the library file. Matching previous checks
supplied 192 dependency interfaces. Both target interfaces were fresh.
The driver in `src/cluster.agda` was

```agda
{-# OPTIONS --guardedness #-}
module cluster where
import synthetic-homotopy-theory.descent-circle-equivalence-types
```

Run from the copy's root.

```sh
agda --no-libraries --without-K --exact-split --no-import-sorts --auto-inline \
  --no-require-unique-meta-solutions -WnoWithoutKFlagPrimEraseEquality \
  --no-postfix-projections --double-check -i src src/cluster.agda +RTS -M3000m -RTS
```

## Differential cases

The [native tests](../../../../agda-oxide/semantics/elab/clauses/definitions_test.ml)
give the first six inputs in [cases.tsv](cases.tsv). Run each as its own
module with `agda --no-libraries --double-check --ignore-interfaces`.
The remaining four use `--no-projection-like`, replace the body of `both`
with `fst (fst x)`, select `both test` directly, or select
`fst (fst test)` directly. Before and after statuses use the two
binaries above. All candidate verdicts agree with Agda on these cases.

A separate follow-up asks for `snd test ≡ zero` by reflexivity after
importing `Agda.Builtin.Equality`. Agda accepts. The original evaluator
exhausts its budget even with the direct projection, and this patch
still exhausts with the alias. The follow-up is outside the additions.

## Equal-output costs

Relink the same native objects before and after the selector change
using pinned OxCaml. In both, measure `Gc.allocated_bytes ()` from
before CLI startup to exit. Record each process with
`/usr/bin/time -lp`. Use the command above on
`synthetic-homotopy-theory/descent-circle.lagda.md`, with
46 definitions in both builds. Repeat before, after, after, before
twice for the library and four times for the synthetic file. In
the synthetic run give the CLI eight copies of `control.agda` as
arguments in place of the include and file, each reporting 321 definitions.
The medians show a larger cost on the selector-heavy file.

| Input | Build | Wall s | User s | Peak RSS bytes | Instructions | Allocated bytes |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| descent-circle | Before | 1.175 | 1.125 | 168,288,256 | 10,845,151,380.5 | 2,368,394,312 |
| descent-circle | After | 1.165 | 1.135 | 167,641,088 | 10,939,335,687 | 2,405,601,656 |
| Selectors | Before | 0.16 | 0.09 | 24,772,608 | 1,368,094,763.5 | 126,168,848 |
| Selectors | After | 0.18 | 0.10 | 25,083,904 | 1,417,758,132 | 142,842,992 |

Instructions increased 0.87% and allocations 1.57% on the library.
For selectors alone the increases were 3.63% and 13.22%. The extra
inspection and subsequent inlining trade that cost for the two newly
checked modules.

Begin `control.agda` with

```agda
{-# OPTIONS --safe --without-K --auto-inline #-}
module control where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; fst)
W : Set → Set
W A = Σ A (λ _ → Nat)
```

Append these four lines for every decimal N from 0 through 159.

```agda
getN : {A : Set} → W A → A
getN x = fst x
readN : {A : Set} → W (W A) → A
readN x = getN (getN x)
```

Agda 2.8.0 also checked this control with `--no-libraries --double-check`.
