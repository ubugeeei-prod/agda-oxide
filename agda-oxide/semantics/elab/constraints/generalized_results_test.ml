let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should fix a generalized field's level from the constructor target"
    (fun () ->
      let header =
        {|
open import Agda.Primitive using (Level; lsuc)
variable
  a k : Level
  A : Set a
Ty : ∀ ℓ → Set (lsuc (lsuc ℓ))
Ty ℓ = Set ℓ → ℕ → Set (lsuc ℓ)
data D {ℓ} : Ty ℓ where
|}
      in
      let body =
        header
        ^ {|
  mk : ∀ n → A → D A n
sample : D ℕ 7
sample = mk {A = ℕ} 7 1
|}
      in
      accepts ~options:"{-# OPTIONS --safe --with-K #-}\n" body;
      accepts ~options:"{-# OPTIONS --safe --without-K #-}\n" body;
      (* Even when k aliases A's level, the signature names it explicitly. *)
      rejects (header ^ "  mk : ∀ n → A → D {k} A n\n") "declared parameters";
      rejects
        (header ^ "  mk : ∀ n → D {lsuc ℓ} (Set ℓ) n\n")
        "declared parameters")
