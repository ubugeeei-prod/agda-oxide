let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should track mutual calls under universe-polymorphic projections"
    (fun () ->
      let source argument =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
data Ex {a b : Level} {A : Set a} (F : A → Set b) : Set (a ⊔ b) where
  pack : (x : A) → F x → Ex F
first : ∀ {a b} {A : Set a} {F : A → Set b} → Ex F → A
first (pack x p) = x
second : ∀ {a b} {A : Set a} {F : A → Set b} → (p : Ex F) → F (first p)
second (pack x p) = p
Goal : Set
Goal = Ex (λ x → Ex (λ y → x ≡ suc y))
theorem : Nat → Goal
theorem n = pack (suc n) (pack n refl)
mutual
  f : Nat → Nat
  f zero = zero
  f (suc n) = first (second (theorem (g n)))
  g : Nat → Nat
  g n = first (second (theorem (f (%s))))
|}
          argument
      in
      accepts ~bare:true (source "n");
      rejects ~bare:true (source "suc n") "termination checking failed for f");
  it "should retain indirect recursion under a checked dependent projection"
    (fun () ->
      let source argument =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
data Ex {A : Set} (F : A → Set) : Set where
  pack : (x : A) → F x → Ex F
first : ∀ {A : Set} {F : A → Set} → Ex F → A
first (pack x p) = x
second : ∀ {A : Set} {F : A → Set} → (p : Ex F) → F (first p)
second (pack x p) = p
Goal : Set
Goal = Ex (λ x → Ex (λ y → x ≡ suc y))
theorem : Nat → Goal
theorem n = pack (suc n) (pack n refl)
mutual
  f : Nat → Nat
  f zero = zero
  f (suc n) = first (second (theorem (g n)))
  g : Nat → Nat
  g n = first (second (theorem (f (%s))))
|}
          argument
      in
      accepts ~bare:true (source "n");
      rejects ~bare:true (source "suc n") "termination checking failed for f");
  it "should read the projection copied by a module inside a record" (fun () ->
      let source body =
        Printf.sprintf
          {|module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
record Family (X : Set) : Set where
  field
    value : Nat → X
    same : ∀ n → value n ≡ value n
    again : ∀ n → value n ≡ value n
record Wrapper : Set₁ where
  field
    Carrier : Set
    family : Family Carrier
  module family = Family family
open Wrapper
open Family
module _ (X : Set) (x : X) where
  w : Nat → Wrapper
  w m .Carrier = X
%s
|}
          body
      in
      let fails = "termination checking failed for w" in
      (* Another field of the same record is no recursive call. *)
      accepts ~bare:true
        (source
           {|  w m .family .value n = x
  w m .family .again n = refl
  w m .family .same n = proof (w m .family.value n)
    where proof : X → x ≡ x
          proof y = refl|});
      (* The clauses for a smaller argument can use their own field. *)
      accepts ~bare:true
        (source
           {|  w m .family .value n = x
  w zero .family .again n = refl
  w (suc m) .family .again n = proof (w m .family.again n)
    where proof : x ≡ x → x ≡ x
          proof y = refl
  w m .family .same n = refl|});
      (* The copy still reads the field that is being defined. *)
      rejects ~bare:true
        (source
           {|  w m .family .value n = x
  w m .family .again n = refl
  w m .family .same n = w m .family.same n|})
        fails;
      (* Two fields can define each other through their copies. *)
      rejects ~bare:true
        (source
           {|  w m .family .value n = x
  w m .family .again n = w m .family.same n
  w m .family .same n = w m .family.again n|})
        fails)
