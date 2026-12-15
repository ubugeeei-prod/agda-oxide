# Comparing generalized maps in a composition

[Decision 1251](../../../decisions/1251_distinct_heads.md) · [Measurements](samples.tsv) · [Exit statuses](cases.tsv)

## Reduced examples

Use Agda 2.8.0 with `agda --no-libraries --double-check -i . FILE`
and Ag2O with `ag2o check --jobs 1 --diagnostics compact --eval-mode MODE FILE`.
The table gives the earlier reference result and the four later modes.
Zero means success. Agda returns 42 for the negative controls and
Ag2O returns 1. Each later mode agrees with Agda on these 19 examples
and the Ag2O modes agree on the output.

Start `Small.agda` with the following source.

```agda
{-# OPTIONS --safe --without-K #-}
module Small where
open import Agda.Builtin.Equality using (_≡_; refl)
private
  variable
    A B C : Set
    P : A → Set
    x y u v : A
    f g : (x : A) → P x

_∘_ : {B : A → Set} {C : {x : A} → B x → Set} →
      (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) →
      ((x : A) → C (g x))
(h ∘ k) x = h (k x)

cong : (f : A → B) → x ≡ y → f x ≡ f y
cong f refl = refl
cong₂ : (f : A → B → C) → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

opaque
  law : {p : x ≡ y} {q : u ≡ v} →
    cong₂ (λ x → f x ∘ g) p q ≡ cong₂ f p (cong g q)
  law {p = refl} {q = refl} = refl
```

The earlier build reported a missing signature for the opaque definition
at line 22. The new build checks four definitions. Both report resource
exhaustion with status 3 under `--max-steps 500`. The improvements also
cover the expanded lambda `λ x y → f x (g y)`, ordinary function types
for both maps, a module parameter, a record field and two copies of
the law with separate names. Replacing both `refl` patterns by variables
still fails.

The [native test](../../../../agda-oxide/semantics/elab/constraints/generalization_test.ml)
covers the first four rows. It reuses the law at the inferred argument
order and rejects a swap of the two codomains. Adding
`{a : A} {r : f a ≡ f x} →` works because the law constrains `f`.
Using an independent `h` in that premise still leaves its family unsolved.

For `Limit`, keep just the imports and variables above and add

```agda
eq : (a : A) → f a ≡ f x → f a ≡ f x
eq _ p = p
```

Agda rejects this program. The reverse comparison, the same signature
under module parameters, the premise as a record field, and a separate
declaration following the valid law are also negative controls.

The [transitivity test](../../../../agda-oxide/semantics/elab/expressions/expression_test.ml)
supplies the final three cases. The expected conclusion is `i ≡ k`.
With `j ≡ k`, Agda reports `UnequalTerms` for `j != i`. The earlier
build reported an unsolved metavariable. The new build reports a
type mismatch `x3 !=< x4`. Adding an unused implicit `{T : Set}` to
the original proof leaves an unsolved metavariable in all three tools.

## Wider differential search

Across 131 exploratory variants, Agda accepted 50. The earlier build
accepted 14 of these and the later one accepted 48. All 34 new
acceptances agree with Agda. Both builds still reject
`(a b : A) → f a ≡ f b → f a ≡ f b` with the identity proof and the
law with `--no-eta-equality`, an unsupported option.

Both builds still accept three of Agda's 81 rejections. In `Limit`
replace `x` in the comparisons by `_`, or bind `(p : P a)` after
`a` and use `p ≡ f x` or `f x ≡ p` for both comparisons, returning
the equality argument. A discarded prototype that also forced
same-head families to be constant accepted 34 of the 81 rejections.

## Equal-output measurements

On an Apple M2 Max with OxCaml 5.4.0+ox, compare the source at
`8e9f41ab` including [decision 1250](../../../decisions/1250_point_parameters.md)
with the distinct-head change alone. Both builds used the same compiled
dependencies and `ocamlopt -O3 -opaque -zero-alloc-check all` for
`unify.ml`. Link this measurement module immediately before the executable
entry modules in each build.

```ocaml
let () =
  let baseline = Gc.allocated_bytes () in
  at_exit (fun () ->
      let bytes = Gc.allocated_bytes () -. baseline in
      Printf.eprintf "allocated_bytes %.0f\n%!" bytes)
```

Use the prefix of `Small.agda` through the `opaque` line, renaming the
module to `control`. Under the same block append the following three
lines for each integer `N` from 0 through 399. Reversing the equality
keeps the workload checkable by both versions.

```agda
  lawN : {p : x ≡ y} {q : u ≡ v} →
    cong₂ f p (cong g q) ≡ cong₂ (λ x → f x ∘ g) p q
  lawN {p = refl} {q = refl} = refl
```

Agda accepted the control with double checking. Discard one warmup
per binary. Run four blocks in before, after, after, before order with
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact control.agda`.
All 16 fresh processes reported 403 definitions with identical stdout.

| Input | SHA-256 |
| --- | --- |
| Before | `84f54900a888111eb24a760a4de62e657d363b1abe129216f2fecd5551dce611` |
| After | `b464cd98560b63bfd35f4cd9122ae82d1e36551e228df85b55f07341b2163a3c` |
| Control | `b69c159c134a5e395064e538eea1ad877a6184cc03a4afc512be0b87664a78d4` |

| Median of eight runs | Before | After |
| --- | ---: | ---: |
| Elapsed seconds | 0.115 | 0.110 |
| User seconds | 0.09 | 0.09 |
| Allocated bytes | 139,053,448 | 135,533,448 |
| Peak RSS bytes | 27,885,568 | 27,697,152 |
| Retired instructions | 798,820,952.5 | 788,855,435.5 |

Allocation fell by 2.53% and retired instructions by 1.25%.
The short wall times overlap and user time was unchanged.
