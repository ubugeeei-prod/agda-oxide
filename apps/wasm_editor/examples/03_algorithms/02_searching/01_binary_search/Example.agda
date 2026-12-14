module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

data Dec (A : Set) : Set where
  yes : A   → Dec A
  no  : ¬ A → Dec A

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

subst : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

infix 4 _≤_ _<_

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : Nat → Nat → Set
m < n = suc m ≤ n

≤-trans : ∀ {m n p} → m ≤ n → n ≤ p → m ≤ p
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-antisym : ∀ {m n} → m ≤ n → n ≤ m → m ≡ n
≤-antisym z≤n     z≤n     = refl
≤-antisym (s≤s p) (s≤s q) = cong suc (≤-antisym p q)

<⇒≤ : ∀ {m n} → m < n → m ≤ n
<⇒≤ (s≤s z≤n)     = z≤n
<⇒≤ (s≤s (s≤s p)) = s≤s (<⇒≤ (s≤s p))

m≤m+n : ∀ m n → m ≤ m + n
m≤m+n zero    n = z≤n
m≤m+n (suc m) n = s≤s (m≤m+n m n)

+-monoʳ : ∀ l {m n} → m ≤ n → l + m ≤ l + n
+-monoʳ zero    p = p
+-monoʳ (suc l) p = s≤s (+-monoʳ l p)

+-cancelˡ-< : ∀ m {e n} → m + e < m + n → e < n
+-cancelˡ-< zero    p       = p
+-cancelˡ-< (suc m) (s≤s p) = +-cancelˡ-< m p

+-identityʳ : ∀ n → n + zero ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

+-assoc : ∀ m n p → (m + n) + p ≡ m + (n + p)
+-assoc zero    n p = refl
+-assoc (suc m) n p = cong suc (+-assoc m n p)

_≤?_ : ∀ m n → Dec (m ≤ n)
zero  ≤? n     = yes z≤n
suc m ≤? zero  = no (λ ())
suc m ≤? suc n with m ≤? n
... | yes p = yes (s≤s p)
... | no ¬p = no (λ { (s≤s p) → ¬p p })

_≟_ : ∀ (m n : Nat) → Dec (m ≡ n)
zero  ≟ zero  = yes refl
zero  ≟ suc n = no (λ ())
suc m ≟ zero  = no (λ ())
suc m ≟ suc n with m ≟ n
... | yes p = yes (cong suc p)
... | no ¬p = no (λ { refl → ¬p refl })

-- d lies below m, or is m plus some e.
split : ∀ m d → (d < m) ⊎ Σ Nat (λ e → d ≡ m + e)
split zero    d       = inj₂ (d , refl)
split (suc m) zero    = inj₁ (s≤s z≤n)
split (suc m) (suc d) with split m d
... | inj₁ p       = inj₁ (s≤s p)
... | inj₂ (e , p) = inj₂ (e , cong suc p)

2^_ : Nat → Nat
2^ zero  = 1
2^ suc k = 2^ k + 2^ k

2^-positive : ∀ k → 0 < 2^ k
2^-positive zero    = s≤s z≤n
2^-positive (suc k) = ≤-trans (2^-positive k) (m≤m+n (2^ k) (2^ k))

-- Search the window [lo, lo + 2ᵏ) of a sorted array for a key. Each step
-- halves the window, so the recursion is structural on k: there is no fuel.
module Search (a : Nat → Nat) (key : Nat) where
  search : Nat → Nat → Maybe Nat
  search zero lo with a lo ≟ key
  ... | yes _ = just lo
  ... | no  _ = nothing
  search (suc k) lo with a (lo + 2^ k) ≤? key
  ... | yes _ = search k (lo + 2^ k)
  ... | no  _ = search k lo

  -- Soundness: a returned index holds the key.
  sound : ∀ k lo {i} → search k lo ≡ just i → a i ≡ key
  sound zero lo p with a lo ≟ key
  sound zero lo refl | yes e = e
  sound zero lo ()   | no  _
  sound (suc k) lo p with a (lo + 2^ k) ≤? key
  ... | yes _ = sound k (lo + 2^ k) p
  ... | no  _ = sound k lo p

  data Found : Maybe Nat → Set where
    found : ∀ {i} → Found (just i)

  -- Completeness: on a sorted array, a key in the window is found.
  complete : (∀ {i j} → i ≤ j → a i ≤ a j) →
             ∀ k lo d → d < 2^ k → a (lo + d) ≡ key → Found (search k lo)
  complete sorted zero lo zero (s≤s z≤n) e with a lo ≟ key
  ... | yes _ = found
  ... | no ¬e = ⊥-elim (¬e (trans (cong a (sym (+-identityʳ lo))) e))
    where ⊥-elim : ∀ {A : Set} → ⊥ → A
          ⊥-elim ()
  complete sorted (suc k) lo d d< e with a (lo + 2^ k) ≤? key | split (2^ k) d
  ... | yes p | inj₁ d<m =
    complete sorted k (lo + 2^ k) 0 (2^-positive k)
      (trans (cong a (+-identityʳ (lo + 2^ k)))
        (≤-antisym p (subst (_≤ a (lo + 2^ k)) e (sorted (+-monoʳ lo (<⇒≤ d<m))))))
  ... | yes p | inj₂ (f , refl) =
    complete sorted k (lo + 2^ k) f (+-cancelˡ-< (2^ k) d<)
      (trans (cong a (+-assoc lo (2^ k) f)) e)
  ... | no ¬p | inj₁ d<m = complete sorted k lo d d<m e
  ... | no ¬p | inj₂ (f , refl) with ¬p (subst (a (lo + 2^ k) ≤_) e
                                          (sorted (+-monoʳ lo (m≤m+n (2^ k) f))))
  ... | ()

  -- So a failed search proves the key absent from the window.
  absent : (∀ {i j} → i ≤ j → a i ≤ a j) →
           ∀ k lo → search k lo ≡ nothing → ∀ d → d < 2^ k → ¬ (a (lo + d) ≡ key)
  absent sorted k lo none d d< e with search k lo | complete sorted k lo d d< e
  absent sorted k lo () d d< e | just _ | found

-- The perfect squares, searched in the window [0, 16).
square : Nat → Nat
square i = i * i

root-of-49 : Search.search square 49 4 0 ≡ just 7
root-of-49 = refl

no-root-of-50 : Search.search square 50 4 0 ≡ nothing
no-root-of-50 = refl
