let accepts, rejects = Source_cases.(accepts, rejects)

let register_mutual it =
  it "should infer an erased where helper telescope from its enclosing use"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source quantity result =
        {|
open import Agda.Builtin.Bool
apply : (Bool → Bool) → Bool
apply f = f true
|}
        ^ quantity
        ^ {|goal : Bool
goal = apply helper
  where
  @0 helper : _
  helper true = false
  helper false = |}
        ^ result ^ "\n"
      in
      accepts ~bare:true ~options (source "@0 " "true");
      rejects ~bare:true ~options (source "" "true") "[DefinitionIsErased]";
      rejects ~bare:true ~options (source "@0 " "Bool") "Set !=< Bool");
  it "should retry a hidden carrier equation before a local constructor split"
    (fun () ->
      let source last =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Sigma

Pack : Set₁
Pack = Σ Set (λ X → X)
A : Pack
A = Bool , false
record Proof {X : Set} (x : X) : Set where
  constructor proof

make : {P : Pack} → (fst P → Bool) → (fst P → Bool) → Proof (snd P)
make f g = proof
result : Proof (snd A)
result = make (λ (x : Bool) → x) helper
  where
  helper : _
  helper true = false
|}
        ^ last
      in
      let complete = source "  helper false = true\n" in
      accepts ~bare:true complete;
      accepts ~bare:true ~options:"{-# OPTIONS --safe --cubical #-}\n" complete;
      rejects ~bare:true (source "") "incomplete pattern matching";
      rejects ~bare:true (source "  helper false = Bool\n") "Set !=< Bool");
  it "should retry the index equation before splitting a local helper"
    (fun () ->
      let source index =
        {|
open import Agda.Builtin.Nat using (Nat; suc; zero)
data R : Nat → Nat → Set where
  base : R zero zero
  step : ∀ {n m} → R n m → R (suc n) (suc m)
data T : Nat → Nat → Nat → Set where
  t : ∀ {n i j} → T n i j
P : Nat → Set
P m = ∀ {n i j} → R n m → T n i j → Nat
f : ∀ m → P |}
        ^ index
        ^ {|
f m = helper
  where
    helper : ∀ {n i j} → R n _ → T n i j → Nat
    helper (step r) t = zero
|}
      in
      accepts ~bare:true (source "(suc m)");
      rejects ~bare:true (source "m") "incomplete pattern matching");
  it "should resolve a literal index before retrying a local split" (fun () ->
      let source =
        {|
{-# OPTIONS --safe --cubical #-}
module Source where
open import Agda.Builtin.FromNat public using (Number; fromNat)
open import Agda.Builtin.Unit public using (⊤; tt)
open import Agda.Builtin.Nat public using (Nat; zero; suc)
open import Agda.Builtin.Bool public using (Bool; false; true)
open import Agda.Builtin.Cubical.Path public using (_≡_)
open import Agda.Builtin.Sigma public using (Σ; _,_; fst; snd)
instance
  numbers : Number Nat
  numbers = record { Constraint = λ _ → ⊤ ; fromNat = λ n → n }

P = Σ Set (λ X → X)
D : Nat → P
D zero = Bool , false
D (suc n) = Nat , zero

Map : P → Set
Map A = Σ (fst A → Nat) (λ f → f (snd A) ≡ zero)
F : (n : Nat) → Map (D n)
F n = (λ _ → zero) , (λ _ → zero)

ext : {A : Set} {f g : A → Nat} → ((x : A) → f x ≡ g x) → f ≡ g
ext p i x = p x i
prove : {A : P} {f : Map A} → fst f ≡ fst f → f ≡ f
prove {f = f} p i = f
|}
      in
      let modules = [ ("Source", source) ] in
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      let example ?(extra = "") index last =
        Printf.sprintf
          {|module Driver where
open import Source using (F; zero; fst; _≡_; prove; ext; false; true; suc; Nat; Number; fromNat; numbers; ⊤; tt)
%s
example : F zero ≡ F zero
example = prove (ext lemma)
  where
  lemma : ∀ x → fst (F %s) x ≡ fst (F %s) x
  lemma false i = zero
%s
|}
          extra index index last
      in
      let reject = rejects ~bare:true ~modules ~options in
      let last = "  lemma true i = zero" in
      accepts ~bare:true ~modules ~options (example "0" last);
      reject (example "0" "") "incomplete pattern matching";
      reject (example "0" "  lemma true i = suc zero") "at the endpoint i0";
      reject (example "1" last) "Bool !=< Nat";
      let extra =
        {|instance
  other : Number Nat
  other = record { Constraint = λ _ → ⊤ ; fromNat = λ _ → suc zero }
|}
      in
      reject (example ~extra "0" last) "Resolve instance argument")

let register_duplicates it =
  it "should ensure that duplicate signatures are rejected" (fun () ->
      rejects "data D : Set\ndata D : Set where\n  c : D\n"
        "duplicate definition of D";
      rejects "record R : Set\nrecord R : Set where\n  field\n    n : ℕ\n"
        "duplicate definition of R";
      accepts "data D : Set\ndata D where\n  c : D\n";
      accepts "record R : Set\nrecord R where\n  field\n    n : ℕ\n")
