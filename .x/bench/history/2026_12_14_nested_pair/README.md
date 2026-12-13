# Nested eta pairs in Poset

Compare 1701a99b (ag2o811) with only the
[change to record inversion](../../../decisions/1230_nested_pair.md).
Measurements used OxCaml 5.4.0+ox on macOS, Apple M2 Max. The
candidate relinked the CLI with just the rename unit recompiled
using its original flags. To reproduce from source, build
`dune build -j 2 agda-oxide/bin/ag2o.exe` on both revisions.

## Compatibility

Adding the original `Cubical/Experiments/Poset.agda` to the
[previous 796 files](../2026_12_14_cumulative_hierarchy/checked.txt)
gives [797 of 1,257](checked.txt) at Cubical f92da774 (63.40%).

Use Cubical f92da774 at default limits from the checkout directory.

```sh
ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include . Cubical/Experiments/Poset.agda
agda --no-default-libraries -i . Cubical/Experiments/Poset.agda
```

The reference baseline left an unsolved level at 176:80. With the
change all 73 definitions passed in reference, cached, native and
projection modes. Agda 2.8.0 accepted Poset with the library flags.
Adding `--double-check` stopped in the imported Foundations.Prelude
at 588:39 with `ShouldBePath`.

All four evaluators and Agda with `--no-libraries --double-check`
accepted the local rename specification (142 definitions) and
separate examples of selector and level inference. Each rejected
a repeated field used in a solution, a variable outside the
metavariable's scope, an incorrect inner projection and a universe
missing the target level. Agda reports the escaping variable more
precisely than Ag2O's unsolved metavariable.

The native scratch relink passed 220 unification and 25 renaming
cases. The unchanged pattern inverse allocation check reported
80 bytes in 100,000 iterations. In an extra experiment compiling
the test module itself with `-O3`, the operand capture replay case
expected 3 steps and observed 0 on both the original and changed
builds. The normal test compilation did not show that failure.
The production units used `-O3` in both experiments.

## Equal-output comparisons

Copy Poset to `explicit2.agda`, rename the module to `explicit2`
and replace the final `Type _` on lines 176 and 223, respectively,
with these expressions.

```agda
Type (ℓ-max ℓ₀ (ℓ-max ℓ₁ ℓ₁′))
Type (ℓ-max (ℓ-max ℓ₀ ℓ₀′) (ℓ-max ℓ₁ ℓ₁′))
```

For the second comparison use the following standalone wide.agda
and repeat the final module with suffixes 0 through 127. The first
equation uses the nested argument. The second lets both builds
infer the selector from an unexpanded variable.

```agda
{-# OPTIONS --safe --without-K #-}
module wide where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

Pair : Set
Pair = Σ Nat (λ _ → Nat)
Box : Set
Box = Σ Pair (λ _ → Pair)
module Read (read : Box → Nat)
  (compute : ∀ a b c d → read ((a , b) , (c , d)) ≡ d)
  (pointwise : ∀ p → read p ≡ snd (snd p)) where
  result = read
module Example0 where
  open Read _ (λ a b c d → refl) (λ p → refl) using (result)
  proof : ∀ p → result p ≡ snd (snd p)
  proof p = refl
```

Agda accepted the explicit levels with the library flags and the
standalone example with `--no-libraries --double-check`. Use a fresh
process per sample. After a warmup per build, alternate order in
eight measured pairs per workload, starting with the candidate.

```sh
/usr/bin/time -lp ag2o check --eval-mode reference --jobs 1 --diagnostics compact --include . explicit2.agda
/usr/bin/time -lp ag2o check --eval-mode reference --jobs 1 --diagnostics compact wide.agda wide.agda wide.agda wide.agda wide.agda wide.agda wide.agda wide.agda
```

Outputs matched byte for byte. The explicit comparison reported
73 definitions, the selector comparison 259 per operand.

| Workload | Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| [Explicit](pairs.csv) | Baseline | 0.54 | 0.52 | 82,993,152 | 4,649,458,388 |
| Explicit | Changed | 0.54 | 0.52 | 83,009,536 | 4,647,946,855.5 |
| [Selectors](wide.csv) | Baseline | 0.06 | 0.05 | 22,593,536 | 567,684,457.5 |
| Selectors | Changed | 0.05 | 0.05 | 22,577,152 | 566,927,828.5 |

Median peak RSS rose by 16 KiB with explicit levels and fell by
16 KiB on selectors. Median instructions fell by 0.03% and 0.13%.
User time was unchanged and the wall time ranges overlap.
