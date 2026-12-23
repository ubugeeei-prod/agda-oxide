let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "numbered variables" @@ fun it ->
  it "should number refined hypotheses after their dependencies" (fun () ->
      let source index =
        {|
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (withNormalisation true getContext) λ where
    (("q" , _) ∷ ("z" , _) ∷ ("p" , _) ∷ ("m" , _) ∷ ("k" , _) ∷ []) → unify h (var |}
        ^ index
        ^ {| [])
    _ → typeError (strErr "wrong head" ∷ [])
postulate substCase : ∀ {n m : Nat} → n ≡ m → (n ≡ m → Nat) → Nat
sample : (n : Nat) → n ≡ n → (k m z : Nat) → suc m ≡ n → Nat
sample n p k m z q = substCase q λ where refl → inspect
|}
      in
      accepts ~bare:true (source "3");
      rejects ~bare:true (source "2") "!=< Nat");
  it "should normalize context domains before their own binders" (fun () ->
      let source mode pattern signature =
        {|
module test where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Reflection
Alias : Set
Alias = Nat
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (withNormalisation |}
        ^ mode ^ {| getContext) λ where
    |} ^ pattern
        ^ {| → unify h (lit (nat 1))
    _ → typeError (strErr "wrong head" ∷ [])
sample : |}
        ^ signature ^ " = inspect\n"
      in
      let alias flag name =
        source flag
          ("((_ , arg _ (def (quote " ^ name ^ ") [])) ∷ [])")
          "Alias → Nat\nsample n"
      in
      let dependent i =
        source "true"
          ("((_ , arg _ (var " ^ i ^ " [])) ∷ _ ∷ [])")
          "(A : Set) → A → Nat\nsample A n"
      in
      accepts ~bare:true (alias "true" "Nat");
      rejects ~bare:true (alias "true" "Alias") "wrong head";
      rejects ~bare:true (alias "false" "Nat") "withheld reflection";
      accepts ~bare:true (dependent "0");
      rejects ~bare:true (dependent "1") "wrong head");
  it "should reflect an operand's field alias at the original variable index"
    (fun () ->
      let source index =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; suc; zero; _+_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection
data Less (n m : Nat) : Set where
  diff : ∀ k → m ≡ suc (k + n) → Less n m
pattern v x = arg (arg-info visible (modality relevant quantity-ω)) x
inspect : Term → Term → TC ⊤
inspect (def (quote _≡_) (_ ∷ _ ∷ v (var %d []) ∷ _ ∷ [])) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong index" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
take : (n : Nat) → n ≡ n → Nat
take n _ = n
test : ∀ {n} → Less n 1 → Nat
test {zero} _ = 0
test {suc n} (diff k eq) = take k probe
|}
          index
      in
      accepts ~bare:true (source 1);
      rejects ~bare:true (source 0) "wrong index")
