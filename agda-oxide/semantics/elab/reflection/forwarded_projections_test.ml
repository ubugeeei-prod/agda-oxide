let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "forwarded projections" @@ fun it ->
  it "should identify a projection forwarded from its record argument"
    (fun () ->
      let source alias domain pragma =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

record Order (A : Set) : Set₁ where
  field rel : A → A → Set
open Order {{...}}
instance
  ord : Order Nat
  ord .rel a b = a ≡ b
|}
        ^ alias ^ {|
flip : ∀ {A : Set} {{_ : |} ^ domain
        ^ {| A}} → A → A → Set
flip a b = rel b a
inspect : Term → Term → TC ⊤
inspect (def (quote Order.rel) _) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
|}
        ^ pragma
        ^ {|
data Box : Set where
  box : Nat → Box
test : ∀ (n : Nat) → Box → flip n n
test n (box (suc k)) = probe
test n (box zero) = refl
|}
      in
      accepts ~bare:true (source "" "Order" "");
      rejects ~bare:true
        (source "Alias : Set → Set₁\nAlias A = Order A\n" "Alias" "")
        "withheld reflection";
      rejects ~bare:true
        (source "" "Order" "{-# NOT_PROJECTION_LIKE flip #-}\n")
        "withheld reflection")
