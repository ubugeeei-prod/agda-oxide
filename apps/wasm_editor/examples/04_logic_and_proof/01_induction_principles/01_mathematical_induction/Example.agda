module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Mathematical induction is the eliminator of the natural numbers: to
-- prove P n for every n, prove P 0 and that P n implies P (suc n).
-- Every proof below goes through this one principle rather than through
-- pattern matching, and strong induction is derived from it.

ind : (P : Nat → Set) → P zero → (∀ n → P n → P (suc n)) → ∀ n → P n
ind P base step zero    = base
ind P base step (suc n) = step n (ind P base step n)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- Laws of addition and multiplication, each by induction.
+-assoc : ∀ m n p → (m + n) + p ≡ m + (n + p)
+-assoc m n p = ind (λ m → (m + n) + p ≡ m + (n + p)) refl (λ _ ih → cong suc ih) m

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc m n = ind (λ m → m + suc n ≡ suc (m + n)) refl (λ _ ih → cong suc ih) m

+-zero : ∀ n → n + zero ≡ n
+-zero = ind (λ n → n + zero ≡ n) refl (λ _ ih → cong suc ih)

+-comm : ∀ m n → m + n ≡ n + m
+-comm m n = ind (λ m → m + n ≡ n + m) (sym (+-zero n))
  (λ m ih → trans (cong suc ih) (sym (+-suc n m))) m

*-suc : ∀ m n → m * suc n ≡ m + m * n
*-suc m n = ind (λ m → m * suc n ≡ m + m * n) refl
  (λ m ih → cong suc (trans (cong (n +_) ih)
    (trans (sym (+-assoc n m (m * n)))
    (trans (cong (_+ m * n) (+-comm n m)) (+-assoc m n (m * n)))))) m

-- The sum of the first n odd numbers is n².
odds : Nat → Nat
odds zero    = 0
odds (suc n) = suc (n + n) + odds n

odds-square : ∀ n → odds n ≡ n * n
odds-square = ind (λ n → odds n ≡ n * n) refl λ n ih →
  cong suc (trans (cong ((n + n) +_) ih)
           (trans (+-assoc n n (n * n)) (cong (n +_) (sym (*-suc n n)))))

-- Gauss: twice the sum 0 + 1 + … + n is n (n + 1).
sum-to : Nat → Nat
sum-to zero    = 0
sum-to (suc n) = suc n + sum-to n

shuffle : ∀ n s → (n + s) + (n + s) ≡ n + (n + (s + s))
shuffle n s =
  trans (+-assoc n s (n + s)) (cong (n +_)
    (trans (sym (+-assoc s n s)) (trans (cong (_+ s) (+-comm s n)) (+-assoc n s s))))

gauss : ∀ n → sum-to n + sum-to n ≡ n * suc n
gauss = ind (λ n → sum-to n + sum-to n ≡ n * suc n) refl λ n ih →
  cong suc (trans (+-suc (n + sum-to n) (n + sum-to n)) (cong suc
    (trans (shuffle n (sum-to n))
           (cong (n +_) (trans (cong (n +_) ih) (sym (*-suc n (suc n))))))))

-- Strong induction: the hypothesis covers every smaller number. It is
-- ordinary induction on "P holds below n".
data _<_ : Nat → Nat → Set where
  z<s : ∀ {n} → zero < suc n
  s<s : ∀ {m n} → m < n → suc m < suc n

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

<-suc : ∀ {m n} → m < suc n → (m < n) ⊎ (m ≡ n)
<-suc {zero}  {zero}  z<s      = inj₂ refl
<-suc {zero}  {suc n} z<s      = inj₁ z<s
<-suc {suc m} {suc n} (s<s p) with <-suc p
... | inj₁ q = inj₁ (s<s q)
... | inj₂ e = inj₂ (cong suc e)
<-suc {suc m} {zero}  (s<s ())

strong : (P : Nat → Set) → (∀ n → (∀ m → m < n → P m) → P n) → ∀ n → P n
strong P step n = step n (ind Below (λ m ()) next n)
  where
    Below : Nat → Set
    Below n = ∀ m → m < n → P m
    next : ∀ n → Below n → Below (suc n)
    next n below m h with <-suc h
    ... | inj₁ q    = below m q
    ... | inj₂ refl = step n below

-- Every amount of at least 8 can be paid with coins of 3 and 5. The
-- inductive step reuses the amount three below, not the one just below.
Payable : Nat → Set
Payable n = Σ Nat λ a → Σ Nat λ b → a * 3 + b * 5 ≡ n + 8

<-three : ∀ k → k < suc (suc (suc k))
<-three zero    = z<s
<-three (suc k) = s<s (<-three k)

add-three : ∀ {k} → Payable k → Payable (suc (suc (suc k)))
add-three (a , b , e) = suc a , b , cong (λ x → suc (suc (suc x))) e

postage : ∀ n → Payable n
postage = strong Payable λ where
  zero                _     → 1 , 1 , refl
  (suc zero)          _     → 3 , 0 , refl
  (suc (suc zero))    _     → 0 , 2 , refl
  (suc (suc (suc k))) below → add-three (below k (<-three k))

example : postage 6 ≡ (3 , 1 , refl)
example = refl
