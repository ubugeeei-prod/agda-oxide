# Cubical f92da774 coverage blockers

This record covers six named blockers of Cubical f92da774 on `main` at
`a2934d892`. It ranks them by how many modules import each one, and
gives a minimal repro and a root cause for four of them. GroupPath and
`DistLatticeSheaf.Base` are only localized and ranked.

Set `ROOT` to the Cubical checkout. Each module was checked in a fresh
process:

```sh
ag2o check --jobs 1 --diagnostics compact --include "$ROOT" "$ROOT/<module>.agda"
```

## Ranking by importing modules

The import closure was read from the `import` lines of all 1,257
modules. Each count includes the blocker itself. The "only" column
counts the modules among them whose closure contains no other listed
blocker. Fixing that blocker alone could unblock those modules, although
they may still fail for other reasons.

| Blocker module | Importers | Only this blocker | Fix location | Frozen? |
| --- | ---: | ---: | --- | --- |
| `Algebra.Group.GroupPath` | 409 | 391 | evaluator and conversion performance (`eval.ml`, `unify.ml`) | yes |
| `HITs.KleinBottle.Properties` | see note | see note | `Eval.transport_glue` (`eval.ml`) | evaluator file |
| `Categories.DistLatticeSheaf.Base` | 6 | 3 | not localized past one declaration | unknown |
| `HITs.James.Inductive.Reduced` | 3 | 3 | `Datatypes.data` path-constructor boundary check, then evaluation | partly |
| `Categories.Instances.Functors.Currying` | 1 | 1 | not root-caused | unknown |
| `Data.Nat.Root` | 1 | 1 | suspended operands (`term.ml`, `eval.ml`, decision 1353) | yes |

`HITs.KleinBottle.Base` checks, so the KleinBottle blocker is
`HITs.KleinBottle.Properties`. Its importer count was not computed:
`HITs.KleinBottle.Base` has 18 importers, 3 of them free of the other
blockers. The freeze covers `unify.ml`, the elaboration context and
expression/clauses/metas. `eval.ml` belongs to the evaluator lane's
operand stages, so it is treated as frozen here.

## Data.Nat.Root

Line 137 of the original file is `√2Digits 20 ≡ (1 , 41421356237309504880)`.
Checking it fails within 2 s with `resource: checking resource budget exhausted`,
while every earlier declaration checks. A minimal repro that needs no
library:

```agda
module lazy_arg where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Unit

walk : Nat → ⊤
walk zero = tt
walk (suc n) = walk n

keep : Nat → ⊤ → Nat
keep n _ = n

_ : keep 5 (walk 30000) ≡ 5
_ = refl
```

Pinned Agda 2.8.0 accepts this, and also accepts it with `walk 10^20`,
in 0.1 s. Ag2O rejects it at `walk 30000` with a resource error, even
under `--max-steps 100000000000`. It accepts the same code at
`walk 1000`.

- **Cause in Ag2O:** `Eval.eval` evaluates each application argument
  before the call, because `Term.operand` holds a value. The unused
  `walk 30000` recurses past `max_depth = 20_000` (`Term.create`), and
  `Term.enter` raises `Resource_exhausted Depth`. In Cubical the unused
  arguments are proofs, such as `≤ᵗ-refl Δ` passed by
  `BinarySearch.IncreasingDec.helper`, so they recurse 10^40 times.
- **Upstream:** `Agda.TypeChecking.Reduce` (`unfoldDefinition`,
  `appDefE`) reduces an argument only when a clause pattern matches on
  it. Arguments otherwise stay unevaluated terms.
- **Fix:** stages 2 to 4 of
  [decision 1353](../../../decisions/1353_operand_type.md) (suspended
  operands). These are in the frozen evaluator files.

## HITs.KleinBottle.Properties

The first failure is at 202:5, `windingKlein line2 ≡ (negsuc 0 , pos 0)`:
a `primTransp` over a `primGlue` line stays stuck. A minimal repro
needs only the builtin cubical modules:

```agda
{-# OPTIONS --cubical #-}
module glue_face where

open import Agda.Primitive.Cubical renaming
  (primINeg to ~_; primIMax to _∨_; primIMin to _∧_; primTransp to transp)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Cubical.Glue using (primGlue; prim^glue; _≃_; isEquiv)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Bool using (Bool; true)

idEquiv : (A : Set) → A ≃ A
idEquiv A .fst x = x
idEquiv A .snd .isEquiv.equiv-proof y =
  (y , λ _ → y) , λ z i → z .snd (~ i) , λ j → z .snd (~ i ∨ j)

G : I → I → Set
G i j = primGlue Bool {φ = (i ∨ j) ∨ (~ i ∧ ~ j)} (λ _ → Bool) (λ _ → idEquiv Bool)

start : (i : I) → G i i0
start i = prim^glue {φ = i ∨ ~ i} (λ _ → true) true

moved : I → Bool
moved i = transp (λ j → G i j) i0 (start i)

_ : moved ≡ (λ _ → true)
_ = λ _ → moved
```

Agda 2.8.0 accepts it. Ag2O reports `moved != λ _ → true`.

- **Cause in Ag2O:** when it transports along a Glue line, `Eval.transport_line`
  returns `` `Stuck `` here. `transport_glue` covers only systems whose
  uniform part is empty: "On the two endpoint faces the uniform part of
  the system is empty". Here the Glue face mentions the outer variable
  `i`. At `j = i0` the face is `i ∨ ~ i`. Its universal part over `j`
  is `i`, so the transport is left stuck.
- **Upstream:** `Agda.TypeChecking.Primitive.Cubical.Glue.doGlueKanOp`,
  case `TranspOp`. It computes `∀ i. φ` and uses it in the system for the
  transported base and for `equivProof`.
- **Fix:** generalize `transport_glue` to a non-empty uniform part, in
  the evaluator. [Follow-up measurements](../2026_12_14_uniform_glue/README.md)
  reach the next winding computation.

## HITs.James.Inductive.Reduced

The module stops at 56:5 with `unsupported: higher inductive types (path constructors)`.
It is an outright refusal, not a mismatch. A minimal repro:

```agda
{-# OPTIONS --cubical #-}
module hit_param where

open import Agda.Primitive.Cubical using (I; i0; i1)
open import Agda.Builtin.Cubical.Path using (_≡_)

data S (i : I) : Set where
  base : S i
  loop : base ≡ base
  sq   : loop i ≡ loop i
```

Agda 2.8.0 accepts it. Ag2O refuses it at `sq`. The same constructor with
the boundary `loop i0 ≡ loop i1` is accepted.

- **Cause in Ag2O:** `Datatypes.data` checks the endpoints of a path
  constructor with the local `endpoint ~corner` function. It accepts a
  constructor application only when its field count equals the
  constructor's `fields`. `loop i` at the interval parameter `i` is a
  path constructor applied to an interval argument, so it fails that
  check and `higher_inductive ()` refuses the datatype.
- **Upstream:** `Agda.TypeChecking.Rules.Data` (`checkConstructor`,
  `defineConClause`, the boundary) takes any boundary term of the right
  type. Path constructors applied at an interval variable are ordinary
  terms there.
- **Fix:** accepting such boundaries in `datatypes.ml` is outside the
  frozen files. The elimination and Kan operations of such a datatype
  also need evaluator support, which was not examined.

## Categories.Instances.Functors.Currying

The module fails at 132:51 with a `_⋆_` mismatch. Both sides compose
the same objects. The left side applies `primTransp (λ x → ℓ) (λ i → Hom[…] (F-ob (primTransp (λ _ → Σ (C .ob) (weaken-ob[ D ])) i (x1 , x0))) …) i0 (id …)`,
which keeps the transport over the constant Σ line. Upstream's
`primTransHComp`
(`Agda.TypeChecking.Primitive.Cubical`) sends a record type to its
generated `transpR`, componentwise. Whether Ag2O's record transport
differs here was not established, and there is no minimal repro yet.

## Categories.DistLatticeSheaf.Base

The module, with its 203-module import closure, exhausts the default
budget of 100M steps in 17 s. It still exhausts 2,000M steps, after
117 s. A run at 8,000M steps was stopped before it finished. A prefix of
the file through line 238 checks in 9 s with 130 definitions. That
includes everything before `P→L`, whose `where` block spans lines 240 to
431. So the cost is in `P→L` (Cubical line numbers). It was not narrowed
further and has no repro yet.

## Algebra.Group.GroupPath

This was not re-diagnosed here. The earlier records in this directory
locate the cost in `uaCompGroupEquiv` unification and `PropTrunc→Group`
evaluation, for example
[the readback measurements](../2026_12_14_cubical_readback/README.md).
It is first in the ranking: 391 modules depend on no other listed
blocker. Many `Algebra` modules fail with a resource error at `1:1`
because they import it. One example is `Algebra.AbGroup.Instances.Unit`
through `Algebra.AbGroup`.

## Coverage count

The full count did not finish. A pass over all 1,257 modules in
alphabetical order, with two parallel processes, a 900 s limit per
module and the default budget, was stopped when the session ended. It
had completed 119 modules, from `Cubical.Algebra.AbGroup` through
`Cubical.Algebra.CommRing`. 12 of them passed and 107 failed with a
resource error. That prefix is dominated by GroupPath importers and is
not a coverage figure. The last complete cumulative figure remains in
[the composition carrier record](../2026_12_14_composition_carrier/README.md).
