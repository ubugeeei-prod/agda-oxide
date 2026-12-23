let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should use linear indices while preserving the restriction without K"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      accepts ~options
        {|
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

injective : ∀ {m n} {p q : m ≤ n} → s≤s p ≡ s≤s q → p ≡ q
injective refl = refl
|};
      rejects ~options
        {|
data Indexed : ℕ → Set where
  bind : (index payload : ℕ) → Indexed index

bad : {n x : ℕ} (P : bind n x ≡ bind n x → Set) →
      P refl → (proof : bind n x ≡ bind n x) → P proof
bad P base refl = base
|}
        "cannot eliminate the reflexive equation x = x without K";
      rejects ~options
        {|
data Diagonal : ℕ → ℕ → Set where
  diag : (n : ℕ) → Diagonal n n

bad : {n : ℕ} (P : diag n ≡ diag n → Set) →
      P refl → (proof : diag n ≡ diag n) → P proof
bad P base refl = base
|}
        "cannot eliminate the reflexive equation n = n without K");
  it "should require injectivity evidence even for a nullary constructor"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let loop =
        {|
loop : {A : Set} {x : A} (p : _≡_ {A = x ≡ x} refl refl) → p ≡ refl
loop refl = refl
|}
      in
      rejects ~options loop "cannot apply constructor injectivity without K";
      accepts ~options:"{-# OPTIONS --safe --with-K #-}\n" loop;
      accepts ~options
        {|
loop : (p : _≡_ {A = zero ≡ zero} refl refl) → p ≡ refl
loop refl = refl
|});
  it
    "should discharge an empty eta record while retaining other index equations"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let one = "record One : Set where\n  constructor star\n" in
      accepts ~options
        (one
       ^ {|
data Wrap : Set where
  box : One → Wrap
loop : (p : _≡_ {A = box star ≡ box star} refl refl) → p ≡ refl
loop refl = refl
|}
        );
      rejects ~options
        (one
       ^ {|
data Wrap (A : Set) : Set where
  box : One → A → Wrap A
loop : {A : Set} (x : A) (p : _≡_ {A = box star x ≡ box star x} refl refl) → p ≡ refl
loop x refl = refl
|}
        )
        "cannot apply constructor injectivity without K";
      rejects ~options
        {|
record One (A : Set) : Set where
  constructor star
  field x : A
data Wrap (A : Set) : Set where
  box : One A → Wrap A
loop : {A : Set} (x : A) (p : _≡_ {A = box (star x) ≡ box (star x)} refl refl) → p ≡ refl
loop x refl = refl
|}
        "cannot apply constructor injectivity without K");
  it "should certify empty list indices when a witness occurs twice" (fun () ->
      accepts ~options:"{-# OPTIONS --safe --without-K #-}\n"
        {|
data Empty : List ℕ → Set where
  nil : Empty []
data Both : ∀ {xs ys} → Empty xs → Empty ys → Set where
  pair : Both nil nil
shared : ∀ {xs} {p : Empty xs} → Both p p → Empty xs
shared pair = nil
|})
