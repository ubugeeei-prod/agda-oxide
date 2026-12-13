# Named hidden arguments in a do continuation

Compare the combined build (initial) with e55ef9fa plus
[decision 1217](../../../decisions/1217_named_continuation.md) (planned).
Use macOS arm64, OxCaml 5.4.0+ox and
`dune build -j 2 agda-oxide/bin/agx.exe`.

| Build | Executable SHA-256 |
| --- | --- |
| initial | `fab0e3256f457f25b7c5ea8795e951ceefb0869f1e4831fb1a93885b134e89fd` |
| planned | `1e87214f24beb73c7fba3a2dffbaf489ffe8a8e7bdf6837e6f140e397fffb28e` |

## Compatibility

Use standard_library 2a5a0dec, standard_library_classes a21d7b5e
and standard_library_meta e0a5dd0f. From the common parent run
`ag2o check --jobs 1 --diagnostics compact --include standard_library/src --include standard_library_classes --include standard_library_meta standard_library_meta/Reflection/Utils/TCI.agda`.
The initial build rejected the named application at 54:39. The
candidate checked all 62 definitions with default limits and identical
output across all four evaluation modes. The binary hashes identify
the measured builds before final comment and formatting edits.
Agda 2.8.0 accepted the original with the package options. List the
three absolute `.agda-lib` paths in a file named libraries in the
common parent. From standard_library_meta run
`agda --library-file=../libraries --no-default-libraries Reflection/Utils/TCI.agda`.

Agda 2.8.0 with `--no-libraries --double-check` and the reference,
cached, native and projection evaluators agreed on five positive
and nine negative controls. Both named hidden and named instance
arguments worked with one or two available monads. The explicit
projection law also held. All rejected a wrong name, wrong visibility,
wrong input type or nonfunction in both contexts. The ninth rejection
used distinct monads for the operations and bind. Failure messages
differ when lookup exhausts the telescope or no instance matches.
Removing either change independently reproduced the original failure
at 54:39 and the reduced two-monad failure. Deferred settling alone
handled the single-monad control.

The safe `expression.agda` specification passed double checking
and all four evaluators (206 definitions). The native tests passed
96 expression, 66 head and 87 instance cases plus the erasure and
irrelevance differentials.

## Equal-output workload

Repeat the last four lines with suffixes 0 through 63 on demo. An
explicit application keeps the workload accepted by both builds while
exercising the instance planning change. Agda also checked Wide.agda
with `--safe --double-check --no-libraries`.

```agda
{-# OPTIONS --safe --without-K #-}
module Wide where
open import Agda.Builtin.Nat using (Nat)

open import Agda.Primitive using (Setω)
record Monad (M : ∀ {ℓ} → Set ℓ → Set ℓ) : Setω where
  field _>>=_ : ∀ {a b} {A : Set a} {B : Set b} → M A → (A → M B) → M B
open Monad ⦃ ... ⦄ using (_>>=_)

record Ops (M : ∀ {ℓ} → Set ℓ → Set ℓ) : Setω where
  field
    get : ∀ {a} {A : Set a} → Nat → M A
    put : ∀ {a} {A : Set a} → A → M Nat
open Ops ⦃ ... ⦄ using (get; put)

module _ {M : ∀ {ℓ} → Set ℓ → Set ℓ} ⦃ _ : Monad M ⦄ ⦃ _ : Ops M ⦄
         {N : ∀ {ℓ} → Set ℓ → Set ℓ} ⦃ _ : Monad N ⦄ ⦃ _ : Ops N ⦄
         {a b} (A : Set a) (B : A → Set b) where

  demo0 : Nat → A → M Nat
  demo0 m x = do
    f ← get {A = ∀ (y : A) → B y} m
    put (f x)
```

Pass Wide.agda four times per invocation of
`/usr/bin/time -l ag2o check --jobs 1 --eval-mode reference --diagnostics compact --safe`.
Both builds reported 74 definitions per operand. One warmup pair
preceded [eight measured pairs](pairs.csv), alternating order and
starting the measured runs with the candidate.

| Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| initial | 0.08 | 0.060 | 22,421,504 | 589,344,870 |
| planned | 0.07 | 0.055 | 21,405,696 | 498,018,021.5 |

Median retired instructions decreased 15.50% and median peak RSS
decreased 992 KiB. These figures cover the repeated explicit case.
There is no equal-output baseline for the original named application.
