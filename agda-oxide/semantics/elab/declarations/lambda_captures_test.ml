let accepts, rejects = Source_cases.(accepts, rejects)

let register ~without_k it =
  it "should omit unused captures before a retained implicit binder" (fun () ->
      accepts ~options:without_k
        {|
choose : ℕ → ∀ {x y : ℕ} → x ≡ y → ℕ
choose ignored {x} = λ { refl → x }

agrees : ∀ {x y : ℕ} (p : x ≡ y) → choose 1 p ≡ choose 2 p
agrees p = refl
|});
  it "should retain the domain dependencies of a captured record" (fun () ->
      accepts ~options:without_k
        {|
record Box (size : ℕ) : Set where
  field entry : ℕ

read : ℕ → (size : ℕ) → Box size → ∀ {n : ℕ} → zero ≡ n → ℕ
read ignored size value = λ { refl → value .Box.entry }

agrees : ∀ size (value : Box size) {n : ℕ} (p : zero ≡ n) →
  read 1 size value p ≡ read 2 size value p
agrees size value p = refl
|});
  it "should omit a signature's unused argument from a lambda in its type"
    (fun () ->
      (* The lambda after [size t k ≡ v →] does not use the equation, so
         abstracting [test k′ k] leaves its type well-formed, as in Agda,
         where the codomain of an arrow is outside the arrow's binder. *)
      accepts
        {|
open import Agda.Builtin.String using (String)

data Tree : ℕ → Set where
  leaf : Tree zero
  node : ∀ {n} → ℕ → Tree n → Tree (suc n)

postulate test : ℕ → ℕ → Bool

size : ∀ {n} → Tree n → ℕ → ℕ
size leaf k = zero
size (node k′ t) k with test k′ k
... | true = k′
... | false = size t k

data Any (P : ℕ → Set) : ∀ {n} → Tree n → Set where
  here : ∀ {n k} {t : Tree n} → P k → Any P (node k t)

variable m : ℕ

postulate any : ∀ {n} (t : Tree n) (k v : ℕ) → Any (λ { k′ → k′ ≡ v }) t

prop : (t : Tree m) (k v : ℕ) → size t k ≡ v → Any (λ { k′ → k′ ≡ v }) t
prop leaf k v eq = any _ k v
prop (node k′ t) k v eq with test k′ k
... | true = any _ k v
... | false = any _ k v

Pick : (t : Tree m) (v : ℕ) → size t v ≡ v → ℕ → Set
Pick t v eq = λ { zero → v ≡ v ; (suc _) → Bool }

picked : (t : Tree m) (v : ℕ) (eq : size t v ≡ v) → Pick t v eq zero
picked t v eq = refl

Named : (t : Tree m) (v : ℕ) → size t v ≡ v → String → Set
Named t v eq = λ { "v" → v ≡ v ; _ → Bool }

named : (t : Tree m) (v : ℕ) (eq : size t v ≡ v) → Named t v eq "v"
named t v eq = refl
|});
  it "should keep captures used only by a nested lifted lambda" (fun () ->
      rejects ~options:without_k
        {|
choose : ℕ → {n : ℕ} → zero ≡ n → Bool → ℕ
choose captured = λ { refl → λ { true → captured ; false → 0 } }

different : ∀ {n : ℕ} (p : zero ≡ n) → choose 1 p true ≡ choose 2 p true
different p = refl
|}
        "!=<")
