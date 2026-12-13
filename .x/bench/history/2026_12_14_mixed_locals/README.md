# Mixed projections with local declarations

Compare 30be4659 with [decision 1184](../../../decisions/1184_mixed_locals.md)
on macOS arm64, OxCaml 5.4.0+ox. Build each CLI using
`dune build -j 2 agda-oxide/bin/agx.exe`.

## Compatibility

Use agda-unimath 6ccc9c78 and run
`ag2o check --jobs 1 --eval-mode reference --diagnostics compact --include ROOT/src ROOT/src/elementary-number-theory/well-ordering-principle-standard-finite-types.lagda.md`.
The baseline stopped at 164:1. The candidate checked 39 definitions.
Agda 2.8.0 accepted the original with its package flags and `--double-check`.

Agda 2.8.0 with `--double-check --no-libraries` and all four ag2o
evaluators accepted the reduced example with two separate declarations
of m and a recursive nested projection followed by a with clause. All
rejected a wrong result, a helper used by a sibling, the wrong helper
type, collisions with the pattern variable and a global, an unused
ill-typed declaration, a non-decreasing recursive call and both orders of
an unbound hidden variable in a local signature. When the named binder
comes first, ag2o rejects the incomplete projection group while Agda
reports the unbound variable. Native tests passed 32 grammar cases,
64 copattern cases and one differential case.

## Equal-output comparison

For Wide.agda, repeat the final function and its proof for suffixes
0 through 47 on f and ok. Inlining the two helpers gives both builds
the same nested projections, recursive call, ordinary split and equality
check. Agda accepted the workload with
`--safe --double-check --no-libraries`.

```agda
{-# OPTIONS --safe --without-K #-}
module Wide where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

record Pair (A B : Set) : Set where
  constructor pair
  field left : A
        right : B
open Pair using (left; right)

f0 : Nat → Pair Nat (Pair Nat Nat)
left (f0 (suc n)) = n
left (right (f0 (suc n))) = n
right (right (f0 (suc n))) = suc (right (right (f0 n)))
f0 zero with zero
... | _ = pair 0 (pair 0 0)

ok0 : f0 3 ≡ pair 2 (pair 2 3)
ok0 = refl
```

Pass Wide.agda eight times in each invocation of
`/usr/bin/time -l ag2o check --safe --jobs 1 --eval-mode reference --diagnostics compact`.
Both builds reported 388 definitions for each operand. After one
warmup pair, alternate build order for [eight pairs](pairs.csv)
starting with the candidate.

| Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| before | 0.09 | 0.07 | 22,388,736 | 605,613,072.5 |
| after | 0.09 | 0.07 | 22,093,824 | 605,558,494.5 |

Retired instructions differed by less than 0.01%. Wall and user
medians were unchanged at the timer's resolution.

## Package coverage

The [direct checks](additions.tsv) add 4 original files to the
[previous inventory](../2026_12_14_library_posets/current.txt).
The [combined list](current.txt) covers 2,446 of 9,424 files (25.96%)
across the 47 additional projects, including 1,569 of 3,071 in agda-unimath.

The integrated checker with SHA-256
`5a963e6b1111ab2d96eb800a2c9022dcd4c02377348acc7eb596418b3bdc3803`
checked the well-ordering principle and its four direct importers
independently using the default limits on the same pinned checkout.
The remaining importer, `finite-group-theory.transpositions`, exhausted
the checking budget and is excluded.
