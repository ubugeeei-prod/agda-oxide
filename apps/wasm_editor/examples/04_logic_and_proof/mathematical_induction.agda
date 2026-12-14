module mathematical_induction where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Mathematical induction is the eliminator of the natural numbers: to
-- prove P n for every n, prove P 0 and that P n implies P (suc n).
-- Every proof below goes through this one principle rather than through
-- pattern matching, and strong induction is derived from it.

------------------------------------------------------------------------
-- The principle

ind : (P : Nat → Set) → P zero → (∀ n → P n → P (suc n)) → ∀ n → P n
ind P base step zero    = base
ind P base step (suc n) = step n (ind P base step n)

------------------------------------------------------------------------
-- Equality

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

------------------------------------------------------------------------
-- The laws of addition and multiplication, each by induction

infixr 2 _≡⟨_⟩_
infix  3 _∎

_≡⟨_⟩_ : ∀ {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ p ⟩ q = trans p q

_∎ : ∀ {A : Set} (x : A) → x ≡ x
x ∎ = refl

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

*-zero : ∀ n → n * zero ≡ zero
*-zero = ind (λ n → n * zero ≡ zero) refl (λ _ ih → ih)

*-comm : ∀ m n → m * n ≡ n * m
*-comm m n = ind (λ m → m * n ≡ n * m) (sym (*-zero n))
  (λ m ih → trans (cong (n +_) ih) (sym (*-suc n m))) m

*-distribʳ-+ : ∀ m n p → (m + n) * p ≡ m * p + n * p
*-distribʳ-+ m n p = ind (λ m → (m + n) * p ≡ m * p + n * p) refl
  (λ m ih → trans (cong (p +_) ih) (sym (+-assoc p (m * p) (n * p)))) m

*-assoc : ∀ m n p → (m * n) * p ≡ m * (n * p)
*-assoc m n p = ind (λ m → (m * n) * p ≡ m * (n * p)) refl
  (λ m ih → trans (*-distribʳ-+ n (m * n) p) (cong (n * p +_) ih)) m

*-distribˡ-+ : ∀ m n p → m * (n + p) ≡ m * n + m * p
*-distribˡ-+ m n p =
  m * (n + p)       ≡⟨ *-comm m (n + p) ⟩
  (n + p) * m       ≡⟨ *-distribʳ-+ n p m ⟩
  n * m + p * m     ≡⟨ cong (_+ p * m) (*-comm n m) ⟩
  m * n + p * m     ≡⟨ cong (m * n +_) (*-comm p m) ⟩
  m * n + m * p     ∎

-- Rearranging four summands: (a + b) + (c + d) ≡ (a + c) + (b + d).
interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
interchange a b c d =
  (a + b) + (c + d)   ≡⟨ +-assoc a b (c + d) ⟩
  a + (b + (c + d))   ≡⟨ cong (a +_) (sym (+-assoc b c d)) ⟩
  a + ((b + c) + d)   ≡⟨ cong (λ x → a + (x + d)) (+-comm b c) ⟩
  a + ((c + b) + d)   ≡⟨ cong (a +_) (+-assoc c b d) ⟩
  a + (c + (b + d))   ≡⟨ sym (+-assoc a c (b + d)) ⟩
  (a + c) + (b + d)   ∎

------------------------------------------------------------------------
-- Sums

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

-- A geometric sum: 1 + 2 + 4 + … + 2ⁿ⁻¹ is one less than 2ⁿ.
2^_ : Nat → Nat
2^ zero  = 1
2^ suc n = 2^ n + 2^ n

powers : Nat → Nat
powers zero    = 0
powers (suc n) = 2^ n + powers n

geometric : ∀ n → suc (powers n) ≡ 2^ n
geometric = ind (λ n → suc (powers n) ≡ 2^ n) refl λ n ih →
  suc (2^ n + powers n)   ≡⟨ sym (+-suc (2^ n) (powers n)) ⟩
  2^ n + suc (powers n)   ≡⟨ cong (2^ n +_) ih ⟩
  2^ n + 2^ n             ∎

------------------------------------------------------------------------
-- Divisibility

infix 4 _∣_
_∣_ : Nat → Nat → Set
d ∣ n = Σ Nat λ k → k * d ≡ n

∣-refl : ∀ n → n ∣ n
∣-refl n = 1 , +-zero n

∣-trans : ∀ {d m n} → d ∣ m → m ∣ n → d ∣ n
∣-trans {d} (a , refl) (b , refl) = b * a , *-assoc b a d

∣-+ : ∀ {d m n} → d ∣ m → d ∣ n → d ∣ m + n
∣-+ {d} (a , refl) (b , refl) = a + b , *-distribʳ-+ a b d

∣-* : ∀ {d m} k → d ∣ m → d ∣ k * m
∣-* {d} k (a , refl) = k * a , *-assoc k a d

-- The product of two consecutive numbers is even, by Gauss's sum.
gauss-even : ∀ n → 2 ∣ n * suc n
gauss-even n = sum-to n , trans (*-comm (sum-to n) 2)
                                (trans (cong (sum-to n +_) (+-zero (sum-to n))) (gauss n))

-- Every power of 4 is one more than a multiple of 3.
4^_ : Nat → Nat
4^ zero  = 1
4^ suc n = 4 * 4^ n

four-powers : ∀ n → Σ Nat λ k → 4^ n ≡ suc (k * 3)
four-powers = ind (λ n → Σ Nat λ k → 4^ n ≡ suc (k * 3)) (0 , refl) λ where
  n (k , e) → 4 * k + 1 , (
    4 * 4^ n                 ≡⟨ cong (4 *_) e ⟩
    4 * suc (k * 3)          ≡⟨ *-suc 4 (k * 3) ⟩
    4 + 4 * (k * 3)          ≡⟨ cong (4 +_) (sym (*-assoc 4 k 3)) ⟩
    suc (3 + (4 * k) * 3)    ≡⟨ cong suc (+-comm 3 ((4 * k) * 3)) ⟩
    suc ((4 * k) * 3 + 3)    ≡⟨ cong suc (sym (*-distribʳ-+ (4 * k) 1 3)) ⟩
    suc ((4 * k + 1) * 3)    ∎)

------------------------------------------------------------------------
-- An inequality: Bernoulli's (1 + x)ⁿ ≥ 1 + n x

infix 4 _≤_
_≤_ : Nat → Nat → Set
m ≤ n = Σ Nat λ k → m + k ≡ n

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans {a} (k , refl) (l , refl) = k + l , sym (+-assoc a k l)

*-monoʳ : ∀ c {a b} → a ≤ b → c * a ≤ c * b
*-monoʳ c {a} (k , refl) = c * k , sym (*-distribˡ-+ c a k)

_^_ : Nat → Nat → Nat
x ^ zero  = 1
x ^ suc n = x * x ^ n

bernoulli : ∀ x n → 1 + n * x ≤ (1 + x) ^ n
bernoulli x = ind (λ n → 1 + n * x ≤ (1 + x) ^ n) (0 , refl) λ n ih →
  ≤-trans (x * (n * x) , step n) (*-monoʳ (1 + x) ih)
  where
    -- (1 + x)(1 + n x) = 1 + (x + n x) + x (n x)
    step : ∀ n → (1 + suc n * x) + x * (n * x) ≡ (1 + x) * (1 + n * x)
    step n = cong suc (
      (x + n * x) + x * (n * x)      ≡⟨ +-assoc x (n * x) (x * (n * x)) ⟩
      x + (n * x + x * (n * x))      ≡⟨ cong (x +_) (+-comm (n * x) (x * (n * x))) ⟩
      x + (x * (n * x) + n * x)      ≡⟨ sym (+-assoc x (x * (n * x)) (n * x)) ⟩
      (x + x * (n * x)) + n * x      ≡⟨ cong (_+ n * x) (sym (*-suc x (n * x))) ⟩
      x * suc (n * x) + n * x        ≡⟨ +-comm (x * suc (n * x)) (n * x) ⟩
      n * x + x * suc (n * x)        ∎)

------------------------------------------------------------------------
-- Strong induction: the hypothesis covers every smaller number. It is
-- ordinary induction on "P holds below n".
data _<_ : Nat → Nat → Set where
  z<s : ∀ {n} → zero < suc n
  s<s : ∀ {m n} → m < n → suc m < suc n

infixr 1 _⊎_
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

------------------------------------------------------------------------
-- The well-ordering principle, for decidable properties

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

data Dec (A : Set) : Set where
  yes : A → Dec A
  no  : ¬ A → Dec A

infixr 2 _×_
record _×_ (A B : Set) : Set where
  constructor _,,_
  field
    first  : A
    second : B

Least : (Nat → Set) → Set
Least P = Σ Nat λ m → P m × (∀ k → k < m → ¬ P k)

<-step : ∀ {m n} → m < n → m < suc n
<-step z<s     = z<s
<-step (s<s p) = s<s (<-step p)

<-self : ∀ n → n < suc n
<-self = ind (λ n → n < suc n) z<s (λ _ → s<s)

module _ (P : Nat → Set) (P? : ∀ n → Dec (P n)) where
  Search : Nat → Set
  Search n = Σ Nat (λ k → k < n × P k) ⊎ (∀ k → k < n → ¬ P k)

  -- Extend a search below n by deciding P n.
  extend : ∀ n → Search n → Search (suc n)
  extend n (inj₁ (k , (k<n ,, p))) = inj₁ (k , (<-step k<n ,, p))
  extend n (inj₂ none) with P? n
  ... | yes p = inj₁ (n , (<-self n ,, p))
  ... | no ¬p = inj₂ λ k h → below k (<-suc h)
    where
      below : ∀ k → (k < n) ⊎ (k ≡ n) → ¬ P k
      below k (inj₁ q)    = none k q
      below k (inj₂ refl) = ¬p

  -- Below n, either some number has P or none does.
  search : ∀ n → Search n
  search = ind Search (inj₂ λ k ()) extend

  found : ∀ n → P n → Search n → (∀ m → m < n → P m → Least P) → Least P
  found n p (inj₁ (k , (k<n ,, q))) below = below k k<n q
  found n p (inj₂ none)             below = n , (p ,, none)

  -- If some number has P, a least one does.
  least : ∀ n → P n → Least P
  least = strong (λ n → P n → Least P) λ n below p → found n p (search n) below

-- The least n with n² > 10, starting from the witness 7.
data T : Bool → Set where
  tt : T true

infix 4 _<ᵇ_
_<ᵇ_ : Nat → Nat → Bool
zero  <ᵇ zero  = false
zero  <ᵇ suc n = true
suc m <ᵇ zero  = false
suc m <ᵇ suc n = m <ᵇ n

T? : ∀ b → Dec (T b)
T? true  = yes tt
T? false = no λ ()

big-square : Nat → Set
big-square n = T (10 <ᵇ n * n)

least-big-square : fst (least big-square (λ n → T? (10 <ᵇ n * n)) 7 tt) ≡ 4
least-big-square = refl
