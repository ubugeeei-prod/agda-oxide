let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "generated results" @@ fun it ->
  it "should inspect the goal of a pattern lambda with a captured parameter"
    (fun () ->
      let source target =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; suc)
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
test : (n : Nat) → n ≡ n → n ≡ %s
test n = λ where refl → probe
|}
          target
      in
      accepts ~bare:true (source "n");
      rejects ~bare:true (source "suc n") "n ≡ n !=< n ≡ suc n");
  it "should preserve a generated result parameter in a constructor proof"
    (fun () ->
      let source endpoint =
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
data Tag (n : Nat) : Set where
  tag : Nat → Tag n
postulate choose : (n : Nat) → Tag n
data Wrap (P : Set) : Set where
  wrap : P → Wrap P
alias : Nat → Set
alias n = n ≡ |}
        ^ endpoint
        ^ {|
test : ∀ {n} → Wrap (alias n)
test {n} with choose n
... | tag k = wrap probe
|}
      in
      accepts ~bare:true (source "n");
      rejects ~bare:true (source "suc n") "!=<")
