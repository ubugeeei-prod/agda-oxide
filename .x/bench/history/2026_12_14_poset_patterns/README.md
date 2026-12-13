# Inference and copatterns in Poset.Mappings

The [inventory](checked.txt) adds Mappings and Posets to the
[previous 788](../2026_12_14_binary_universe/checked.txt).
Cubical f92da774 now passes at least 790 of 1,257 files (62.85%).

Compare e55ef9fa (ag2o795) with the same build after
[decision 1216](../../../decisions/1216_poset_patterns.md).
Measurements used an Apple M2 Max running macOS with OxCaml
5.4.0+ox. The candidate relinked the CLI with just the expression
and copattern units recompiled with the original flags. To reproduce
build `dune build -j 2 agda-oxide/bin/agx.exe` on each revision.

## Compatibility

Run from the Cubical f92da774 checkout at default limits.

```sh
ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include . Cubical/Relation/Binary/Order/Poset/Mappings.agda Cubical/Categories/Instances/Posets.agda
agda --no-default-libraries -i . Cubical/Categories/Instances/Posets.agda
```

The baseline stopped at Mappings 281:27. Delaying the nested
pattern alone reached 581:13. Both changes together checked 529
and 16 definitions in reference, cached, native and projection
modes. Agda 2.8.0 checked both modules with the package flags.

All four evaluators and Agda with `--double-check --no-libraries`
accepted the grouped and separate lambda examples, the operator
case and the copattern specification (76 definitions). All rejected
a non-pair carrier, a mistyped lambda body, an unconstrained implicit,
an omitted field, two fields using different operators and a wrong
field computation. The non-pair carrier produces a record binder
error in Ag2O and a fibrancy error in Agda. Agda accepts renaming
the binder in the second clause to the projection name itself.
Ag2O retains the unsupported diagnostic for that case.
The combined native build passed 97 expression cases and 65 copattern cases.

## Equal-output comparison

Use the following source as wide.agda. Replace N in the names
`worksN` and `pairN` with 0 through 127, repeating just the
two final declarations with their clauses.

```agda
{-# OPTIONS --safe --cubical #-}
module wide where
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path
Pair : Set
Pair = Σ Nat (λ _ → Nat)
Box : Set₁
Box = Σ Set (λ _ → Nat)
data Head : Box → Set₁ where
  at : Head (Pair , 0)
use : (b : Box) → (Nat → Σ (fst b) (λ _ → Nat) → Nat) → Head b → Nat
use b f h = 0
data Other : Set where
  _,_ : Nat → Nat → Other

data Choice : Set where
  [_] : Nat → Choice
  none : Choice

worksN : Nat
worksN = use (Pair , 0) (λ x ((y , z) , t) → y) at

pairN : Nat → Choice → Σ Nat (λ _ → Nat)
fst (pairN n ([ x ])) = x
snd (pairN n ([ x ])) = n
pairN n none = n , n
```

For deferred.agda, rename the module to `deferred`, omit both lines
of `Other` and replace `use (Pair , 0)` with `use _`. With a unique
pair constructor the old checker can infer the carrier. The candidate
waits for `at`. Both sources parenthesize the mixfix pattern so the
baseline also checks the field equations. Agda checked both with
`--double-check --no-libraries`.

Pass the same file eight times in one invocation of
`/usr/bin/time -lp ag2o check --eval-mode reference --jobs 1 --diagnostics compact`.
For each source use one warmup per build and eight measured pairs,
alternating order starting with the candidate. Outputs matched byte
for byte, reporting 1034 definitions per wide operand and 1032
per deferred operand.

| Workload | Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| [wide](pairs.csv) | Baseline | 0.13 | 0.12 | 29,245,440 | 878,936,269 |
| wide | Changed | 0.13 | 0.11 | 28,876,800 | 882,198,030 |
| [deferred](deferred.csv) | Baseline | 0.10 | 0.09 | 26,607,616 | 897,604,919.5 |
| deferred | Changed | 0.09 | 0.09 | 27,049,984 | 877,199,828 |

Median retired instructions rose by 0.37% with an explicit package
and fell by 2.27% with an inferred package. Median peak RSS fell by
360 KiB on wide and rose by 432 KiB on deferred. The wall time ranges
overlap for both workloads.
