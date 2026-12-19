let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should retain a function projected from an instance split on a variable"
    (fun () ->
      let source expected =
        {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Equality
record Box : Set where
  no-eta-equality
  constructor box
  field n : Nat
{-# INLINE box #-}
G : Bool → Set
G true = Nat
G false = Bool
F : Bool → Set
F b = G b → G b
record Has (b : Bool) : Set where
  constructor has
  field run : F b
instance
  choose : ∀ {b} → Has b
  choose {true} = has suc
  choose {false} = has (λ x → x)
method : ∀ {b} → ⦃ Has b ⦄ → F b
method ⦃ r ⦄ = Has.run r
macro
  solve : Term → TC ⊤
  solve h = unify h (def (quote method) [])
example : (b : Bool) → F b
example b = solve
left : example false false ≡ false
left = refl
ok : example true zero ≡ |}
        ^ expected ^ "\nok = refl\n"
      in
      accepts ~bare:true (source "suc zero");
      rejects ~bare:true (source "zero") "!=");
  it "should keep a function projection pending until its instance is known"
    (fun () ->
      let source target =
        Printf.sprintf
          {|
open import Agda.Primitive
open import Agda.Builtin.Nat
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
open import Agda.Builtin.Bool
open import Agda.Builtin.Unit
record Box : Set where
  no-eta-equality
  constructor box
  field n : Nat
{-# INLINE box #-}
F : ∀ {a} → Set a → Set a
F X = X → X
record Has {a} (X : Set a) : Set a where
  field run : F X
open Has ⦃ ... ⦄
method : ∀ {a} {X : Set a} → ⦃ Has X ⦄ → F X
method ⦃ inst ⦄ = Has.run inst
record R {a} (X : Set a) : Set a where
  no-eta-equality
  field witness : F X
observe : Term → Term → TC ⊤
observe h (def (quote F) _) = unify h (def (quote method) [])
observe _ _ = typeError (strErr "unexpected family" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote F ∷ []) (bindTC (inferType h) λ t →
    bindTC (reduce t) (observe h))
instance
  natural : Has Nat
  natural .Has.run x = x
  boolean : Has Bool
  boolean .Has.run x = x
result : Nat → R %s
result n = go where
  go : R _
  go .R.witness = solve
|}
          target
      in
      accepts ~bare:true (source "Nat");
      rejects ~bare:true (source "⊤") "No instance of type Has");
  it "should inspect a macro lambda after solving its instance argument"
    (fun () ->
      let source expected =
        {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record Box : Set where
  no-eta-equality
  constructor box
  field n : Nat
{-# INLINE box #-}
data Color : Set where
  red blue : Color
instance
  choice : Color
  choice = red
flip : Color → Color
flip red = blue
flip blue = red
pick : ⦃ c : Color ⦄ → Color → Color
pick ⦃ red ⦄ = λ x → flip x
pick ⦃ blue ⦄ = λ x → x
macro
  emit : Term → TC ⊤
  emit h = unify h (def (quote pick) [])
example : Color → Color
example = emit
ok : example red ≡ |}
        ^ expected ^ "\nok = refl\n"
      in
      accepts ~bare:true (source "blue");
      rejects ~bare:true (source "red") "!=");
  it "should follow a solved instance through a macro result" (fun () ->
      let source ty value expected =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record Box : Set where
  no-eta-equality
  constructor box
  field n : Nat
{-# INLINE box #-}
data Color : Set where
  red blue : Color
record R : Set where
  field out : Nat → %s
instance
  value : R
  value .R.out _ = %s
auto : {A : Set} → ⦃ x : A ⦄ → A
auto ⦃ x ⦄ = x
vArg : Term → Arg Term
vArg = arg (arg-info visible (modality relevant quantity-ω))
macro
  emit : Term → TC ⊤
  emit h = unify h (def (quote R.out)
    (vArg (def (quote auto) []) ∷ vArg (lit (nat 2)) ∷ []))
example : Color → %s
example red = emit
example blue = %s
ok : example red ≡ %s
ok = refl
|}
          ty value ty value expected
      in
      accepts ~bare:true (source "Color" "red" "red");
      rejects ~bare:true (source "Color" "red" "blue") "!=";
      rejects ~bare:true
        (source "Box" "box 1" "box 1")
        "copattern translation of an inline non-eta record constructor");
  it "should retain a partially applied method selected by a macro" (fun () ->
      let source expected =
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record Box : Set where
  no-eta-equality
  constructor box
  field n : Nat
{-# INLINE box #-}
data Color : Set where
  red blue : Color
record R : Set where
  field out : Nat → Color
pick : Nat → Nat → Color
pick zero = λ _ → blue
pick (suc n) k = red
instance
  value : R
  value .R.out = pick 1
auto : {A : Set} → ⦃ x : A ⦄ → A
auto ⦃ x ⦄ = x
vArg : Term → Arg Term
vArg = arg (arg-info visible (modality relevant quantity-ω))
macro
  emit : Term → TC ⊤
  emit h = unify h (def (quote R.out)
    (vArg (def (quote auto) []) ∷ []))
example : Color → Nat → Color
example red = emit
example blue = pick 0
ok : example red 2 ≡ |}
        ^ expected ^ {|
ok = refl
|}
      in
      accepts ~bare:true (source "red");
      rejects ~bare:true (source "blue") "!=");
  it "should keep a projected instance opaque after solving the macro"
    (fun () ->
      let source =
        {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record Box : Set where
  no-eta-equality
  constructor box
  field n : Nat
{-# INLINE box #-}
data Color : Set where
  red blue : Color
record R : Set where
  field out : Color
instance opaque
  value : R
  value .R.out = red
auto : {A : Set} → ⦃ x : A ⦄ → A
auto ⦃ x ⦄ = x
vArg : Term → Arg Term
vArg = arg (arg-info visible (modality relevant quantity-ω))
macro
  emit : Term → TC ⊤
  emit h = unify h (def (quote R.out)
    (vArg (def (quote auto) []) ∷ []))
example : Color → Color
example red = emit
example blue = red
|}
      in
      accepts ~bare:true (source ^ "ok : example red ≡ R.out value\nok = refl\n");
      rejects ~bare:true
        (source ^ "wrong : example red ≡ red\nwrong = refl\n")
        "!=");
  it "should expose a completed polymorphic method only by projection"
    (fun () ->
      let source =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
record Package : Set₁ where
  no-eta-equality
  constructor pack
  field
    Carrier : Set
    run : {A : Set} → Carrier → A → A
{-# INLINE pack #-}
identity : {A : Set} → Nat → A → A
identity n x = x
value : Package
value = pack Nat identity
example : Package.run value zero (suc zero) ≡ suc zero
example = refl
|}
      in
      accepts ~bare:true source;
      rejects ~bare:true
        (source ^ "wrong : value ≡ pack Nat identity\nwrong = refl\n")
        "!=";
      rejects ~bare:true ~options:"{-# OPTIONS --exact-split -Werror #-}\n"
        source "[InlineNoExactSplit]");
  it "should keep a mutually recursive method in the termination group"
    (fun () ->
      rejects ~bare:true
        {|
open import Agda.Builtin.Nat using (Nat)
record Box : Set where
  no-eta-equality
  constructor box
  field get : Nat
{-# INLINE box #-}
mutual
  loop : Nat
  value : Box
  loop = Box.get value
  value = box loop
|}
        "copattern translation of an inline non-eta record constructor")
