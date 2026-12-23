let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should count generated slots before adding pattern fields" (fun () ->
      let source head endpoint =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

inspect : Term → Term → TC ⊤
inspect (def (quote |}
        ^ head
        ^ {|) _) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
data Tag (n : Nat) : Set where
  tag : Nat → Tag n
postulate choose : (n : Nat) → Tag n
test : ∀ {n} → (n ≡ n → ⊤) → n ≡ |}
        ^ endpoint ^ {|
test {n} f with choose n
test f | tag k = probe
|}
      in
      accepts ~bare:true (source "_≡_" "n");
      rejects ~bare:true (source "_≡_" "suc n") "!=<";
      rejects ~bare:true (source "Nat" "n") "wrong head");
  it "should use the predicate before splitting a with-function argument"
    (fun () ->
      let source family body =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

inspect : Term → Term → TC ⊤
inspect (def (quote _≡_) _) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
|}
        ^ family
        ^ {|
neg : Set → Set
neg X = X → ⊤
data D (P : Nat → Set) : Set where
  pack : (k : Nat) → neg (P k) → D P
|}
        ^ body
      in
      let fixed = "alias : Nat → Set\nalias n = n ≡ n\n" in
      let applied =
        {|
postulate see : Nat → D (λ k → alias k)
test : Nat → ⊤
test n with see n
... | pack k f = f probe
|}
      in
      accepts ~bare:true (source fixed applied);
      rejects ~bare:true
        (source "alias : Nat → Set\nalias n = n ≡ suc n\n" applied)
        "!=<";
      rejects ~bare:true
        (source
           {|
alias : Nat → Nat → Set
alias zero k = k ≡ k
alias (suc n) k = k ≡ k
|}
           {|
postulate see : (n : Nat) → D (λ k → alias n k)
test : Nat → ⊤
test n with see n
test zero | pack k f = f probe
test (suc _) | pack k f = f refl
|})
        "withheld reflection");
  it "should recover the next proof domain of a function field after with"
    (fun () ->
      let source head =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

inspect : Term → Term → TC ⊤
inspect (def (quote %s) _) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
data Step : Set where
  step : ((n : Nat) → n ≡ n → Nat) → Step
test : Step → Nat → Nat
test s n with n
test (step f) n | zero = f n probe
test (step f) n | suc k = f k probe
module _ (a : Nat) where
  inner : Step → Nat → Nat
  inner s n with n
  inner (step f) n | zero = f n probe
  inner (step f) n | suc k = f k probe
|}
          head
      in
      accepts ~bare:true (source "_≡_");
      rejects ~bare:true (source "Nat") "wrong head")
