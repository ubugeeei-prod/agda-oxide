# Pair reconstruction under retained calls

Compare the ag2o767 baseline and 492f615b with
[decision 1194](../../../decisions/1194_retained_pair.md) on macOS arm64,
OxCaml 5.4.0+ox. Build the CLI with `dune build -j 2 agda-oxide/bin/agx.exe`.

## Compatibility

Use agda-unimath 6ccc9c78. For each root use
`ag2o check --jobs 1 --eval-mode reference --diagnostics compact --include ROOT/src ROOT/src/foundation/NAME.lagda.md`.
The baseline stopped at unsolved implicit arguments. Agda 2.8.0
accepted all three originals with package flags and `--double-check`.

| Name | Baseline line | Candidate definitions |
| --- | ---: | ---: |
| pi-decompositions | 315 | 89 |
| sigma-decompositions | 411 | 202 |
| relaxed-sigma-decompositions | 304 | 162 |

Agda 2.8.0 with `--double-check --no-libraries` and the reference,
cached, native and projection evaluators agreed on eight reduced cases.
All accepted a direct reconstruction, nested pairs and both field
orders under a function binder. All rejected a repeated field, fields
from different records, an incorrect equality and a record without
eta. For the repeated and mixed cases Agda diagnosed an out-of-scope
dependency while ag2o reported an unsolved implicit argument.
The safe unification specification checked with `--double-check` and
all four evaluators (1,031 definitions). Native tests passed 217
unification cases, 93 metavariable cases and one differential case.

## Equal-output comparison

Repeat the final definition with suffixes 0 through 127 on goal.
Using ordinary inference with a rigid family result exercises pair
reconstruction on both builds. Agda accepted Wide.agda with
`--safe --double-check --no-libraries`.

```agda
{-# OPTIONS --safe --without-K #-}
module Wide where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

Pair = Σ Nat (λ _ → Nat)
data Tag (X : Set) : Set where
  ok : Tag X
build : {D : Nat → Nat → Nat → Set} →
  Tag (Σ Pair (λ t → Σ Nat (D (fst t) (snd t))))
build = ok
goal0 : (Q : Pair → Nat → Nat → Set) → Tag (Σ Pair (λ t → Σ Nat (λ k → Q t k 0)))
goal0 Q = build
```

Pass Wide.agda eight times in each invocation of
`/usr/bin/time -l ag2o check --safe --jobs 1 --eval-mode reference --diagnostics compact`.
Both builds reported 132 definitions per operand. One warmup pair
preceded [eight measured pairs](pairs.csv), alternating order and
starting with the candidate.

| Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| initial | 0.06 | 0.045 | 23,224,320 | 544,126,004.5 |
| final | 0.06 | 0.040 | 23,273,472 | 545,271,271.5 |

Median retired instructions rose 0.21% and peak RSS rose 48 KiB.
Wall time was unchanged at the timer's resolution.
