let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  let options = Copatterns_sources_test.safe in
  it "should check the first pair in each branch before its dependent law"
    (fun () ->
      let prefix =
        {|
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
ap : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f refl = refl
data T : Set where
  root step : Nat → T
P = Σ Nat (λ _ → Nat)
law : (m : Nat) (v : T) → Σ P (λ x → x ≡ x)
fst (fst (law m (root n))) = zero
snd (fst (law m (root n))) = m
snd (law m (root n)) = refl
|}
      in
      let pair = "fst (law m (step n)) = suc n , suc m\n" in
      let law value =
        "snd (law m (step n)) = ap (λ y → suc n , " ^ value ^ ") refl\n"
      in
      accepts ~bare:true ~options (prefix ^ pair ^ law "suc y");
      rejects ~bare:true ~options (prefix ^ pair ^ law "suc (suc y)") "!=<";
      rejects ~bare:true ~options
        (prefix ^ law "suc y" ^ pair)
        "unsolved metavariable");
  it "should split a dependent pair before checking a nested path field"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source first second =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (primINeg; primIMax)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
isContr : Set → Set
isContr A = Σ A (λ a → (b : A) → a ≡ b)
P : Nat → Set
P n = Σ (⊤ → Nat) (λ f → f tt ≡ n)
law : (n : Nat) → isContr (P n)
fst (law zero) = (λ _ → zero) , (λ _ → zero)
snd (law zero) (f , p) i = (λ _ → p (primINeg i)) , (λ j → p (primIMax (primINeg i) j))
fst (law (suc n)) = (λ _ → suc n) , (λ _ → suc n)
fst (snd (law (suc n)) f i) x = |}
        ^ first ^ "\n" ^ second
      in
      let at = "snd f (primINeg i)" in
      let second =
        "snd (snd (law (suc n)) f i) j = snd f (primIMax (primINeg i) j)\n"
      in
      accepts ~options ~bare:true (source at second);
      rejects ~options ~bare:true (source "snd f i" second) "at the endpoint";
      rejects ~options ~bare:true (source at "")
        "no clause defines the field snd")
