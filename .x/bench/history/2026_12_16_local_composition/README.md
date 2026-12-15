# Local composition and erased copattern fields

[Decision 2141](../../../decisions/2141_local_composition.md) describes
both changes. On macOS with OxCaml 5.4.0+ox the executable at 684d1b8b
has SHA-256 prefix `1257dbf8e179`. The candidate at 808442a9 after
26659315 has prefix `1a02503cbf12`.

## Original file

Use Cubical Mini `fba95bc9622375fa5920851f13e7492f1adaf36e` with the
original library flags. Run
`check --jobs 1 --diagnostics compact --eval-mode "$mode" --include src src/Foundations/Prim/Kan.agda`.
The base fails the lower endpoint of `hcomp-unique` at 89:3. The
candidate checks 22 definitions in reference, cached, native and
projection modes. Agda 2.8.0 accepts the file with
`--no-default-libraries --ignore-interfaces`. Use its ordinary checker
for this package because the optional second check fails in the
imported `Foundations/Prim/Extension.agda`.

## Controls

Isolate the [composition](../../../../agda-oxide/semantics/elab/driver/elab_kan_primitives_test.ml)
and [quantity](../../../../agda-oxide/semantics/elab/clauses/copatterns_field_arguments_test.ml)
sources. Agda 2.8.0 with `--no-libraries --double-check` and all four
Ag2O modes agree on 16 cases.

- The original and restricted walls pass. Changing the path, negating
  its face factor, changing the composition extent or changing the
  base fails.
- Copying the erased projection in either order and using the erased
  argument in that field pass. A live sibling cannot use the erased
  projection, the erased argument or an erased named helper. A private
  helper is out of scope. A later definition cannot read the erased
  field. A hole and a wrong field type fail too.

The two model files check with the same five configurations for 12
and 55 definitions. Native checks pass 255 unifier, 143 evaluator,
133 elaborator, 72 copattern, 47 clause and 41 definition cases and
the interval, copattern and coverage differentials. Both binaries
also check Cubical's `Foundations/GroupoidLaws.agda` in reference mode
for 59 definitions.

## Equal-output comparison

Use the following source in `cost_local.agda`. Repeat the six lines
starting at `wall0` with the suffixes 1 through 159 on both names.

```agda
{-# OPTIONS --safe --cubical --erasure #-}
module cost_local where
open import Agda.Primitive.Cubical using (I; i0; i1; primHComp) renaming (primIMin to _∧_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Nat using (Nat; zero)
record Pair : Set where
  constructor pair
  field
    @0 ghost : Nat
    live : Nat
open Pair using (ghost; live)
wall0 : (A : Set) (i : I) (a b : A) (p q : a ≡ a)
     → primHComp {φ = i} (λ j _ → p j) a ≡ primHComp {φ = i} (λ j _ → p j) a
wall0 A i a b p q k = primHComp {φ = i} (λ j _ → p j) a
copy0 : (@0 n : Nat) (r : Pair) → Pair
copy0 n r .ghost = zero
copy0 n r .live = r .live
```

Run `check --jobs 1 --diagnostics compact --eval-mode reference` with
the source directory as its include root. All 12 processes print
byte-identical output for 644 definitions. Across three ABBA blocks
of [`/usr/bin/time -lp` samples](samples.tsv), median wall and user
times remain 0.04 s and 0.03 s. Median maximum RSS increases from
23,592,960 to 23,601,152 bytes. Median retired instructions increase
1.17% from 227.66 to 230.32 million.
