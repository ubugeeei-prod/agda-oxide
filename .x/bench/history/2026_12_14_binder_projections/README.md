# Pattern projections in abstract signatures

[Decision 1278](../../../decisions/1278_binder_projections.md) · [New paths](additions.txt) · [Per-file checks](probes.tsv) · [Reduced cases](cases.tsv) · [Samples](samples.tsv)

The [pinned agda-unimath revision](https://github.com/UniMath/agda-unimath/tree/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817)
now has **1,831 of 3,071** checked files. The earlier checker rejected
`foundation/pullback-cones.lagda.md` at 248:48. It could not compare the
projected variables in a public type with their counterparts inside
an abstract block. The fix checks this file and 27 more files depending
on it, directly or transitively.

## Additional projects

The [3,017 distinct paths](current.txt) cover at least 32.01% of 9,424
files across 47 additional projects. The [previous inventory](../2026_12_14_hidden_copatterns/current.txt)
contributes 2,989 paths. All 28 additions are independent of the
[Cubical version](../2026_12_14_project_dependencies/README.md#cubical-categorical-logic).
The cumulative counts are 2,964 with v0.9, 2,967 with 2d159b4d and
3,015 with f92da774. The union counts each file once.

## Reproduce the source checks

Set `U=.x/fixtures/git/agda_unimath/src`. For each path in
[additions.txt](additions.txt) run a separate
`ag2o check --jobs 1 --diagnostics compact --include "$U" "$FILE"`.
All 28 original files exited 0 without diagnostics under the default
limits. The counts total 556 definitions. The [per-file log](probes.tsv)
uses paths relative to `U` and records elapsed seconds including startup.
For pullback-cones the same command with `--eval-mode MODE` printed
27 definitions in reference, cached, native and projection modes with
identical output.

Agda 2.8.0 also checked all 28 files. The isolated copy held 452
byte-identical sources and the original library file. Matching dependencies
reused interfaces from the [previous check](../2026_12_14_hidden_copatterns/README.md).
All 28 additions were freshly checked. Run the following command for
`foundation/functoriality-morphisms-arrows.lagda.md`, then for
`cluster.agda` with the import driver below in `src`.

```sh
agda --no-libraries --without-K --exact-split --no-import-sorts --auto-inline \
  --no-require-unique-meta-solutions -WnoWithoutKFlagPrimEraseEquality \
  --no-postfix-projections --double-check -i src "src/$FILE" +RTS -M3000m -RTS
```

```agda
module cluster where
import orthogonal-factorization-systems.functoriality-pullback-hom
import orthogonal-factorization-systems.lifting-operations
import orthogonal-factorization-systems.cellular-maps
import orthogonal-factorization-systems.factorization-operations-global-function-classes
import orthogonal-factorization-systems.stable-orthogonal-factorization-systems
import orthogonal-factorization-systems.weakly-anodyne-maps
import orthogonal-factorization-systems.double-negation-sheaves
import orthogonal-factorization-systems.functoriality-reflective-global-subuniverses
import orthogonal-factorization-systems.coproducts-null-types
import orthogonal-factorization-systems.fiberwise-orthogonal-maps
```

## Reduced examples

In [cases.tsv](cases.tsv) replace each literal `\n` in the source column
with a line break and append a final newline. Compare
`agda --no-libraries --double-check -i . TARGET` with
`ag2o check --jobs 1 --diagnostics compact --eval-mode MODE TARGET`.
All four modes agreed on exact output. Three previously rejected examples
pass, including a dependent function binder and a nested record pattern.
An opaque signature still passes. All ten negatives remain rejected.
Agda agreed on all fourteen outcomes.

## Equal-output control

Build the pair with OxCaml 5.4.0+ox on Apple M2 Max using `dcbaeef6`,
the same concurrent JIT objects, `-O3 -opaque -zero-alloc-check all`
and the [allocation probe](../2026_12_14_distinct_heads/README.md#equal-output-measurements).
Only `binders.ml` differs. Begin `control.agda` with these lines.

```agda
{-# OPTIONS --safe --without-K #-}
module control where
open import Agda.Builtin.Nat using (Nat)
record Pair : Set where
  constructor pair
  field first second : Nat
data Tagged (f : Pair → Nat) : Set where
  tag : Tagged f
abstract
```

Append this pair for each suffix `N` from 0 through 159.

```agda
  originalN : Tagged (λ (pair x y) → x)
  originalN = tag
```

Agda double checked the control. Warm up both binaries once and run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact` with
eight copies of `control.agda`. Repeat the order before, after, after,
before four times. Each invocation printed the same eight results of
486 definitions.

| Median of eight | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.13 | 0.11 |
| User seconds | 0.07 | 0.05 |
| Allocated bytes | 102,479,296 | 62,468,672 |
| Peak RSS bytes | 21,110,784 | 21,635,072 |
| Retired instructions | 1,330,814,608.5 | 1,096,583,304.5 |

On this workload, keeping local aliases out of the seal table reduced
allocation by 39.04% and retired instructions by 17.60%. Median peak
RSS rose 524,288 bytes. These effects are specific to the repeated
abstract declarations.

| Input | SHA-256 |
| --- | --- |
| Pullback cones | `1b23382952853453fabff5b25a628e0f01271073d7860a91a0283fae379283fc` |
| Control | `595199d069b57a25cc1f23e33148443dba2826aa9a1c0825d64e07381fa58b25` |
| Paired baseline | `035e623dce1ccc0c3f5876c0db01069a5f29c90d4a87a2e610cdc3437a88f62a` |
| Paired change | `060228b52306b5465346bbb34125d126df659c8c79b204c6a0acba70b1914095` |
| Differential baseline | `0c2dcb47c05d72b6b1b81b4cea2b1ffa1b672cede81ac89256846b44ee95b33f` |
| Differential candidate | `1a3975805772a1bb21dbcc080684293ec52ad6864feca5bda086ea2e14ba0659` |
