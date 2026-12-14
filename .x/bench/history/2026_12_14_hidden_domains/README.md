# Hidden lambda domains in agda-unimath

[Decision 1280](../../../decisions/1280_hidden_domains.md) · [New paths](additions.txt) · [Per-file checks](probes.tsv) · [Root timings](modes.tsv) · [Reduced cases](cases.tsv) · [Samples](samples.tsv)

The [pinned agda-unimath revision](https://github.com/UniMath/agda-unimath/tree/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817)
now has **1,866 of 3,071** checked files. The previous checker
rejected `foundation/isolated-elements.lagda.md` at 349:17. Inferring
an implicit domain before checking a proof by reflexivity admits
this file and 34 more files that depend on it directly or transitively.

## Additional projects

The [3,052 distinct paths](current.txt) cover at least 32.39% of 9,424
files across 47 additional projects. The [previous inventory](../2026_12_14_binder_projections/current.txt)
contributes 3,017 paths. These 35 additions are independent of the
[Cubical version](../2026_12_14_project_dependencies/README.md#cubical-categorical-logic).
The cumulative counts are 2,999 with v0.9, 3,002 with 2d159b4d and
3,050 with f92da774. The union counts each file once.

## Reproduce the source checks

Set `U=.x/fixtures/git/agda_unimath/src`. For each path in
[additions.txt](additions.txt) run a separate
`ag2o check --jobs 1 --diagnostics compact --include "$U" "$FILE"`.
All 35 files returned exit 0 without diagnostics at the default limits.
They reported 1,092 definitions. The [per-file log](probes.tsv)
uses paths relative to `U` and records elapsed seconds including startup.
The only rejected candidate was
`trees/underlying-trees-elements-coalgebras-polynomial-endofunctors.lagda.md`,
with an unresolved implicit argument at 464:50. It is excluded from the count.
Three processes ran concurrently. For isolated-elements, adding
`--eval-mode MODE` returned identical output with 93 definitions in
reference, cached, native and projection modes. The [mode measurements](modes.tsv)
use `/usr/bin/time -lp` once per mode under concurrent load.

Agda 2.8.0 with double checking accepted all 36 candidates in an isolated
copy containing 527 unchanged source files and the original library
file. Matching dependencies reused 460 interfaces from the previous
[hidden patterns](../2026_12_14_hidden_copatterns/README.md)
and [binder projections](../2026_12_14_binder_projections/README.md)
runs. The 67 freshly checked modules included all 36 candidates.
Save the driver below in `src/cluster.agda` and run the following
command from the copy's root.

```sh
agda --no-libraries --without-K --exact-split --no-import-sorts --auto-inline \
  --no-require-unique-meta-solutions -WnoWithoutKFlagPrimEraseEquality \
  --no-postfix-projections --double-check -i src src/cluster.agda +RTS -M3000m -RTS
```

```agda
module cluster where
import univalent-combinatorics.orientations-cubes
import finite-group-theory.concrete-quaternion-group
import foundation.automorphisms-discrete-types
import graph-theory.hypergraphs
import group-theory.unordered-tuples-in-commutative-monoids
import trees.coalgebra-of-directed-trees
import trees.coalgebra-of-enriched-directed-trees
import trees.functoriality-fiber-directed-tree
import trees.raising-universe-levels-directed-trees
import foundation.products-unordered-tuples-of-types
import trees.functoriality-combinator-directed-trees
import trees.underlying-trees-elements-coalgebras-polynomial-endofunctors
```

## Reduced examples

In [cases.tsv](cases.tsv) replace each literal `\n` in the source column
with a line break and append a final newline. Compare
`agda --no-libraries --double-check -i . TARGET` with
`ag2o check --jobs 1 --diagnostics compact --eval-mode MODE TARGET`.
The four modes gave identical output. Four examples newly passed and
the explicit binder control still passed. All ten negatives remained
rejected. Agda agreed on all fifteen outcomes.

## Equal-output control

Build the pair with OxCaml 5.4.0+ox on Apple M2 Max using `f3fc9541`,
the same concurrent JIT objects, `-O3 -opaque -zero-alloc-check all`
and the [allocation probe](../2026_12_14_distinct_heads/README.md#equal-output-measurements).
Only `heads.ml` differs. Begin `control.agda` with these lines.

```agda
{-# OPTIONS --safe --without-K #-}
module control where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_)

Emb : {A B : Set} → (A → B) → Set
Emb {A} f = (x y : A) → f x ≡ f y → x ≡ y

Inj : {A B : Set} → (A → B) → Set
Inj {A} f = {x y : A} → f x ≡ f y → x ≡ y

lift : {A B : Set} {f : A → B} → Inj f → Emb f
lift p x y = p

identity : Nat → Nat
identity n = n
```

Append this pair for each suffix `N` from 0 through 159.

```agda
testN : Emb identity
testN = lift (λ p → p)
```

Agda double checked the control. Warm up both binaries once and run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact` with
eight copies of `control.agda`. Repeat the order before, after, after,
before four times. Each invocation printed the same eight results of
164 definitions.

| Median of eight | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.11 | 0.105 |
| User seconds | 0.05 | 0.05 |
| Allocated bytes | 63,454,560 | 62,696,800 |
| Peak RSS bytes | 21,454,848 | 21,585,920 |
| Retired instructions | 1,049,615,556 | 1,047,010,783 |

On this control allocation fell by 1.19%, instructions fell by 0.25%
and median peak RSS rose 131,072 bytes. The wall-time difference is
smaller than one tick of the timer.

| Input | SHA-256 |
| --- | --- |
| Isolated elements | `2b4a1d14e8650090dcf9e4cdd9b3ed3980801d94606ac2f8beb8548abcc39f28` |
| Control | `ab7c59f5a56243235d60fc70d0d702e972ab6396ec8abe505c4fe4e93a105ae4` |
| Paired baseline | `d6a92661494ead615f09b512bd539706dd955e9438d70e9ef55f4e8d8346523e` |
| Paired change | `3340c3c3b6dbe168957787aa936ca425204ce119f7fba36f3f5fc3ad05e7cf72` |
| Differential baseline | `ad7acae460427a0637ff735699d31567df21241d3816c0622d7d87efe436e17b` |
| Differential candidate | `50fcbd2c125addbb7adefdb73f0a63983657ee011dfb0fef3fe351e650190d47` |
