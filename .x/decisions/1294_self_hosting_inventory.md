# Inventory the specifications that ag2o checks

The owner's goal is proof self-hosting: ag2o checks the repository's own
Agda specifications. This record lists which authored `.agda` files each
checker sees, and the checker gaps that still constrain how specifications
are written.

## Every colocated specification runs through both checkers

`proof_targets` in [`verify.ml`](../verify/verify.ml) takes every
implementation `.ml` under `lib/`, `agda-oxide/` and `.x/` except tests and
`.x/fixtures/`. It requires a colocated `.agda` that declares `--safe`.
`./x check` runs pinned Agda on each file with `--safe --without-K
--double-check`, with the file's directory as the only include path.
`self_rule` generates the `@@self` alias from the same inventory
([`0345`](0345_generate_agx_specification_checks_with_dune.md),
[`0741`](0741_selfhosting_safe_evaluators.md)). The alias runs
`ag2o check --safe` in the reference, cached, native and projection modes.
`native_build` adds `@@self` to the formatted build that
`./x check --full --no-cache` runs in CI.

On `main` at `c2d1953a`:

| Root | Specifications |
| --- | ---: |
| `lib/` | 36 |
| `agda-oxide/semantics/` | 56 |
| `agda-oxide/syntax/` | 8 |
| `agda-oxide/lsp/` | 6 |
| `agda-oxide/aot/` | 5 |
| `agda-oxide/bin/` | 4 |
| `agda-oxide/jit/` | 3 |
| `agda-oxide/fmt/`, `lint/`, `prove/`, `workspace/` | 4 |
| `.x/` | 27 |
| **Total** | **149** |

* Authored `.agda` files outside `.x/fixtures/`: 149. Each one is the
  colocated specification of an implementation. No authored `.agda` stands
  alone, and no implementation lacks one.
* Checked by pinned Agda only: 0.
* Checked by pinned Agda and by ag2o: 149.
* Excluded from ag2o: 0. The generator has no exclusion list.
* `apps/` holds no `.agda` file. The 1,391 `.agda` files under
  `.x/fixtures/` are upstream or owned conformance inputs, not
  specifications. They are outside this inventory.

An ag2o binary built from `1b18f152` checked all 149 files in each of the
four modes. Every run exited 0 and reported the same 149 files, with
14,515 definitions in the reference run. The reference run took about
5 s of wall time on the loaded development machine. No specification needs
more than the default 100,000,000-step budget.

This measures acceptance. It does not show that the OCaml implementations
refine their models, and it does not show which evaluator specializations
ran ([`0741`](0741_selfhosting_safe_evaluators.md)).

## Checker gaps that constrain specifications

No specification is excluded. Authors work around the gaps below, and
[`1287`](1287_nat128_addition_and_digit_proofs.md) records the last
workaround (`a92c0f4b`). Agda 2.8.0 accepts each of the first four snippets
with `--safe`, and ag2o refuses them.

### Natural numbers at or above 2^128

ag2o represents `Nat` values as `Nat128`. A literal at or above 2^128 is
refused, and so is any closed value that evaluation pushes past the
limit:

```agda
{-# OPTIONS --safe --without-K #-}
module big_literal where
open import Agda.Builtin.Nat using (Nat)
limit : Nat
limit = 340282366920938463463374607431768211456
```

```agda
{-# OPTIONS --safe --without-K #-}
module big_computed where
open import Agda.Builtin.Nat using (Nat; _*_; _<_)
open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Equality using (_≡_; refl)
w64 : Nat
w64 = 18446744073709551616
below : (w64 < w64 * w64) ≡ true
below = refl
```

Both report `resource: literal is outside the supported range` at `1:1`,
not at the literal or at the definition whose evaluation overflowed. A
specification of 128-bit arithmetic must avoid closed values of 2^128. It
carries the limit only inside symbolic equations, as `nat128.agda` does.

Update: `2ec7f023` replaced the 128-bit representation with `lib/natural`,
which is bounded by 4,096 bytes. An ag2o built from `521288c6` checks both
snippets above, so this gap is closed for constants below 2^32768.

### Modalities other than erasure

Only `@0` and `@erased` are parsed. `@irr`, `@irrelevant`, `@shirr`,
`@shape-irrelevant`, `@relevant` and `@ω` fail with `syntax: unsupported
syntax: expected @0 or @erased`. The same happens to the polarity, tick
and flat annotations of chapters 36, 37, 44 and 48 of the feature matrix.

```agda
{-# OPTIONS --safe --without-K #-}
module irr_mod where
data ⊤ : Set where tt : ⊤
f : {A : Set} → @irr A → ⊤
f _ = tt
```

Irrelevance remains available through the dot spelling `.A`, which ag2o
accepts.

### INLINE on a coinductive constructor

```agda
{-# OPTIONS --safe --without-K --guardedness #-}
module inline_ctor where
open import Agda.Builtin.Nat using (Nat; suc)
record Stream : Set where
  coinductive
  constructor _∷_
  field head : Nat
        tail : Stream
{-# INLINE _∷_ #-}
nats : Nat → Stream
nats n = n ∷ nats (suc n)
```

ag2o reports `typing: unsupported: INLINE on a coinductive constructor`.
Specifications define corecursive values with copatterns instead.

### Reflection that declares data

`unquoteDecl data` (feature case `ch49_reflection/ex13_generated_datatype`)
is refused as `unsupported: unquoteDecl data`. No specification uses
reflection.

The remaining unsupported rows in the
[feature matrix](../fixtures/owned/features/README.md) turn off a check
(`TERMINATING`, `NON_COVERING`, `NO_POSITIVITY_CHECK`, `NO_UNIVERSE_CHECK`,
`INJECTIVE`, `--type-in-type`, `--omega-in-omega`) or need flags that
`--safe` refuses (`--cumulativity`, the confluence checks). Agda refuses
these options under `--safe`, so they do not block self-hosting.

## Constraints outside the checker

* Each specification is checked with only its own directory as an include
  path, and sibling imports are rare (`agx`, `admission`,
  `dependency_policy`). Common lemmas are therefore copied. `sym`, `trans`
  and `cong` are defined in 31–32 specifications, `_++_` in 37, and a
  local `_≤_` in 45. A shared specification library under `lib/` would
  need both invocations to take an extra include directory.
* ag2o's type-mismatch diagnostics name bound variables by generated
  names such as `x3`, which makes failed proofs harder to read than the
  Agda report.

## Open questions

* Should ag2o accept unbounded `Nat` values, or locate the literal-range
  refusal at the offending definition?
* Should the specifications share a prelude, and which checker change
  would let both invocations find it?
