let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should require checked evidence for an irrelevant underscore" (fun () ->
      rejects
        {|
data Evidence : ℕ → Set where
  step : (n : ℕ) → Evidence (suc n)

probe : (n : ℕ) → .(Evidence n) → ℕ
probe zero _ = zero
probe (suc n) _ = n

bad : (n : ℕ) → ℕ
bad n = probe n _
|}
        "unsolved metavariable");
  it "should infer a whole irrelevant function from checked evidence" (fun () ->
      let declarations =
        {|
Proof : ℕ → Set
Proof n = ∀ {k} → k ≡ n → k ≡ n

hide : (n : ℕ) → .(Proof n) → ℕ
hide zero _ = zero
hide (suc n) _ = n

id : (n : ℕ) → Proof n
id n p = p

known : (n : ℕ) → ℕ
known n = hide n (id n)
|}
      in
      accepts (declarations ^ "ok : ∀ n → known n ≡ hide n _\nok n = refl\n");
      rejects
        (declarations ^ "bad : ∀ n → hide n _ ≡ hide n _\nbad n = refl\n")
        "unsolved metavariable";
      rejects
        (declarations
       ^ "bad : ∀ n → hide n (id (suc n)) ≡ hide n _\nbad n = refl\n")
        "!=<");
  it "should require evidence for an inferred monomorphic universe" (fun () ->
      let options = "{-# OPTIONS --no-universe-polymorphism #-}\n" in
      accepts ~options ~bare:true "higher : ∀ X → Set₁\nhigher X = X\n";
      rejects ~options ~bare:true "id : ∀ {A} → A → A\nid x = x\n"
        "unsolved metavariable";
      accepts ~options ~bare:true "id : {A : Set} → A → A\nid x = x\n")
