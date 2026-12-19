let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should compare methods at the common family inferred by candidate trials"
    (fun () ->
      let source operation =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
record Act (A : Nat → Set) (R : Nat → Nat → Set) : Set where
  field act : ∀ {c d} → A d → R c d → A c
open Act {{...}}
postulate S R : Nat → Nat → Set
F : Nat → Bool → Nat → Set
F n false m = R m n
F n true m = S m n
postulate
  other : ∀ {n a b} → S b n → R a b → S a n
  op : ∀ {n a b} → S b n → R a b → S a n
  rel : ∀ {n a b} → R b n → R a b → R a n
run : ∀ {n} i {a b} → F n i b → R a b → F n i a
run false s r = rel s r
run true s r = %s s r
instance
  direct : ∀ {n} → Act (λ m → S m n) R
  direct = record { act = op }
  general : ∀ {n i} → Act (F n i) R
  general {i = i} = record { act = run i }
test : ∀ {n a b} → S b n → R a b → S a n
test s r = act s r
|}
          operation
      in
      accepts ~bare:true (source "op");
      rejects ~bare:true (source "other") "Resolve instance argument");
  it "should compare incoherent globals in their defining modules" (fun () ->
      let modules =
        [
          ( "Early",
            {|module Early where
open import Agda.Builtin.Bool
instance
  early : Bool
  early = true
  {-# INCOHERENT early #-}
|}
          );
          ( "Late",
            {|module Late where
open import Agda.Builtin.Bool
id : Bool → Bool
id b = b
keep : Bool → Bool → Bool
keep x y = x
instance
  late : Bool
  late = false
  {-# INCOHERENT late #-}
|}
          );
        ]
      in
      let source imports value =
        imports
        ^ {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
auto : {A : Set} → ⦃ A ⦄ → A
auto ⦃ x ⦄ = x
picked : auto {Bool} ≡ |}
        ^ value ^ {|
picked = refl
|}
      in
      let early = "open import Early\nopen import Late" in
      let late = "open import Late\nopen import Early" in
      accepts ~modules ~bare:true (source early "true");
      accepts ~modules ~bare:true (source late "true");
      rejects ~modules ~bare:true (source late "false")
        "true ≡ true !=< true ≡ false")
