{-# OPTIONS --safe --without-K #-}

module natural_arithmetic where

open import Agda.Builtin.Nat using (zero; suc; _+_; _*_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using () renaming (_<_ to _<ᵇ_; _-_ to _∸_)
open import proof_prelude
  using ( sym; trans; cong; cong₂; ⊥; ⊥-elim; _⊎_; inj₁; inj₂; _×_; _,_
        ; if_then_else_; if-true; if-false; decide; _≤_; z≤n; s≤s; _<_
        ; ≤-refl; ≤-trans; ≤-step; ≤-<-absurd; compare; +-identityʳ; +-suc
        ; +-assoc; +-comm; ≤-+ʳ; +-monoʳ; +-monoˡ; +-cancelˡ; *-zeroʳ; *-suc
        ; *-distribˡ-+; *-distribʳ-+; *-assoc; *-comm; *-monoʳ; length )

open import natural_digits
  using ( trim; Canonical; nil; more; trim-canonical )

module Base (b : ℕ) where
  open natural_digits.Base b
    using ( k; value; Digits; ≤-+ˡ; interchange; low; high; low-bound; low-high
          ; low-exact; high-below; trim-value; trim-digits; pow; ≡-≤
          ; value-below; value-above; pow-mono; canonical; <ᵇ-true; <ᵇ-false
          ; Published; retarget; canonical-published; []; _∷_; exact; beyond )

  ----------------------------------------------------------------------
  -- add: one pass with a carry

  head0 : List ℕ → ℕ
  head0 [] = 0
  head0 (d ∷ ds) = d

  tail0 : List ℕ → List ℕ
  tail0 [] = []
  tail0 (d ∷ ds) = ds

  value-head : ∀ xs → value xs ≡ head0 xs + k * value (tail0 xs)
  value-head [] = sym (*-zeroʳ k)
  value-head (d ∷ ds) = refl

  head-digit : ∀ {xs} → Digits xs → head0 xs < k
  head-digit [] = s≤s z≤n
  head-digit (lt ∷ ds) = lt

  tail-digits : ∀ {xs} → Digits xs → Digits (tail0 xs)
  tail-digits [] = []
  tail-digits (lt ∷ ds) = ds

  tail-length : ∀ {xs n} → length xs ≤ suc n → length (tail0 xs) ≤ n
  tail-length {[]} le = z≤n
  tail-length {x ∷ xs} (s≤s le) = le

  max : ℕ → ℕ → ℕ
  max zero n = n
  max (suc m) zero = suc m
  max (suc m) (suc n) = suc (max m n)

  max-left : ∀ m n → m ≤ max m n
  max-left zero n = z≤n
  max-left (suc m) zero = ≤-refl (suc m)
  max-left (suc m) (suc n) = s≤s (max-left m n)

  max-right : ∀ m n → n ≤ max m n
  max-right zero n = ≤-refl n
  max-right (suc m) zero = z≤n
  max-right (suc m) (suc n) = s≤s (max-right m n)

  -- The loop of `add`: for each of the n positions from the least
  -- significant, v = digit x + digit y + carry, where a digit past the end
  -- is 0; the position gets `v land 255` and the carry becomes `v lsr 8`.
  add-loop : ℕ → ℕ → List ℕ → List ℕ → List ℕ
  add-loop zero c xs ys = []
  add-loop (suc n) c xs ys =
    low (head0 xs + head0 ys + c) ∷
    add-loop n (high (head0 xs + head0 ys + c)) (tail0 xs) (tail0 ys)

  -- `add` writes 1 + max lx ly positions and publishes the canonical
  -- result within [B] digits.
  add : ℕ → List ℕ → List ℕ → Maybe (List ℕ)
  add B xs ys = canonical B (add-loop (suc (max (length xs) (length ys))) 0 xs ys)

  add-loop-digits : ∀ n c xs ys → Digits (add-loop n c xs ys)
  add-loop-digits zero c xs ys = []
  add-loop-digits (suc n) c xs ys =
    low-bound (head0 xs + head0 ys + c) ∷ add-loop-digits n _ (tail0 xs) (tail0 ys)

  double : k * 2 ≡ k + k
  double = trans (*-suc k 1) (cong (k +_) (trans (*-suc k 0)
    (trans (cong (k +_) (*-zeroʳ k)) (+-identityʳ k))))

  -- With digits below the base and a carry of at most one, the sum is
  -- below 2k, so the next carry is at most one.
  carry-bound : ∀ x y c → x < k → y < k → c ≤ 1 → high (x + y + c) ≤ 1
  carry-bound x y c x< y< c≤ = high-below (x + y + c) 1
    (≤-trans (s≤s (+-monoʳ (x + y) c≤))
      (≤-trans (≡-≤ (cong suc (trans (+-assoc x y 1) (cong (x +_) (+-comm y 1)))))
        (≤-trans (+-monoˡ (suc y) x<)
          (≤-trans (+-monoʳ k y<) (≡-≤ (sym double))))))

  swap-middle : ∀ p q r s → (p + q) + (r + s) ≡ (p + r) + (q + s)
  swap-middle p q r s =
    trans (+-assoc p q (r + s))
      (trans (cong (p +_) (interchange q r s)) (sym (+-assoc p r (q + s))))

  rearrange : ∀ a b c x y → (a + b + c) + (x + y) ≡ c + (a + x) + (b + y)
  rearrange a b c x y =
    trans (cong (_+ (x + y)) (+-comm (a + b) c))
      (trans (+-assoc c (a + b) (x + y))
        (trans (cong (c +_) (swap-middle a b x y))
          (sym (+-assoc c (a + x) (b + y)))))

  -- The loop is exact: with enough positions it writes c + x + y.
  add-loop-value : ∀ n c xs ys → c ≤ 1 → Digits xs → Digits ys →
    length xs ≤ n → length ys ≤ n →
    value (add-loop (suc n) c xs ys) ≡ c + value xs + value ys
  add-loop-value zero c [] [] c≤ dx dy z≤n z≤n =
    trans (cong (λ l → l + k * 0) (Σ-fst (low-exact c c 0 c<k
      (sym (trans (cong (c +_) (*-zeroʳ k)) (+-identityʳ c))))))
      (trans (cong (c +_) (*-zeroʳ k)) (sym (+-identityʳ (c + 0))))
    where
    Σ-fst : ∀ {A B : Set} → A × B → A
    Σ-fst (a , b) = a
    c<k : c < k
    c<k = s≤s (≤-trans c≤ (s≤s z≤n))
  add-loop-value (suc n) c xs ys c≤ dx dy lx ly =
    trans (cong (λ r → low v + k * r)
      (add-loop-value n (high v) (tail0 xs) (tail0 ys)
        (carry-bound (head0 xs) (head0 ys) c (head-digit dx) (head-digit dy) c≤)
        (tail-digits dx) (tail-digits dy) (tail-length lx) (tail-length ly)))
      (trans (cong (low v +_) (trans (*-distribˡ-+ k (high v + value (tail0 xs)) (value (tail0 ys)))
        (cong (_+ k * value (tail0 ys)) (*-distribˡ-+ k (high v) (value (tail0 xs))))))
        (trans (sym (+-assoc (low v) (k * high v + k * value (tail0 xs)) (k * value (tail0 ys))))
          (trans (cong (_+ k * value (tail0 ys)) (sym (+-assoc (low v) (k * high v) (k * value (tail0 xs)))))
            (trans (cong (λ w → w + k * value (tail0 xs) + k * value (tail0 ys)) (sym (low-high v)))
              (trans (+-assoc v (k * value (tail0 xs)) (k * value (tail0 ys)))
                (trans (rearrange (head0 xs) (head0 ys) c (k * value (tail0 xs)) (k * value (tail0 ys)))
                  (cong₂ (λ p q → c + p + q) (sym (value-head xs)) (sym (value-head ys)))))))))
    where
    v = head0 xs + head0 ys + c

  -- So `add` publishes exactly the sum, canonical and within [B] digits,
  -- and refuses exactly when the sum needs more than [B] digits.
  add-published : ∀ B xs ys → Digits xs → Digits ys →
    Published B (value xs + value ys) (add B xs ys)
  add-published B xs ys dx dy =
    retarget (add-loop-value (max (length xs) (length ys)) 0 xs ys z≤n dx dy
        (max-left (length xs) (length ys)) (max-right (length xs) (length ys)))
      (canonical-published B _
        (add-loop-digits (suc (max (length xs) (length ys))) 0 xs ys))

  ----------------------------------------------------------------------
  -- mul: schoolbook rows with a carry below the base

  *-monoˡ : ∀ {m n} c → m ≤ n → m * c ≤ n * c
  *-monoˡ {m} {n} c le =
    ≤-trans (≡-≤ (*-comm m c)) (≤-trans (*-monoʳ c le) (≡-≤ (*-comm c n)))

  *-mono : ∀ {a b c d} → a ≤ b → c ≤ d → a * c ≤ b * d
  *-mono {a} {b} {c} {d} ab cd = ≤-trans (*-monoˡ c ab) (*-monoʳ b cd)

  -- (k - 1) + (k - 1)² + (k - 1) = k² - 1.
  square : ∀ m → suc (m + m * m + m) ≡ suc m * suc m
  square m = cong suc (trans (+-comm (m + m * m) m)
    (cong (m +_) (sym (*-suc m m))))

  -- One row writes a digit, a product of digits, and a carry below the
  -- base, so the next carry stays below the base.
  row-carry : ∀ a f y c → a < k → f < k → y < k → c < k →
    high (a + f * y + c) < k
  row-carry a f y c (s≤s a≤) (s≤s f≤) (s≤s y≤) (s≤s c≤) =
    s≤s (high-below (a + f * y + c) (suc b)
      (≤-trans (s≤s (+-mono (+-mono a≤ (*-mono f≤ y≤)) c≤))
        (≡-≤ (square (suc b)))))
    where
    +-mono : ∀ {p q r s} → p ≤ q → r ≤ s → p + r ≤ q + s
    +-mono {p} {q} {r} {s} pq rs = ≤-trans (+-monoˡ r pq) (+-monoʳ q rs)

  -- Row i of `mul`: for each digit of y from the least significant, add
  -- the window digit, factor · digit and the carry; the position after the
  -- window, which no earlier row has reached, gets the final carry.
  row : ℕ → ℕ → List ℕ → List ℕ → List ℕ
  row f c ws [] = c ∷ []
  row f c ws (y ∷ ys) =
    low (head0 ws + f * y + c) ∷ row f (high (head0 ws + f * y + c)) (tail0 ws) ys

  row-length : ∀ f c ws ys → length (row f c ws ys) ≡ suc (length ys)
  row-length f c ws [] = refl
  row-length f c ws (y ∷ ys) = cong suc (row-length f _ (tail0 ws) ys)

  row-digits : ∀ f c ws ys → f < k → c < k → Digits ws → Digits ys →
    Digits (row f c ws ys)
  row-digits f c ws [] f< c< dw dy = c< ∷ []
  row-digits f c ws (y ∷ ys) f< c< dw (y< ∷ dy) =
    low-bound (head0 ws + f * y + c) ∷ row-digits f _ (tail0 ws) ys f<
      (row-carry (head0 ws) f y c (head-digit dw) f< y< c<) (tail-digits dw) dy

  f-k : ∀ f v → f * (k * v) ≡ k * (f * v)
  f-k f v = trans (sym (*-assoc f k v))
    (trans (cong (_* v) (*-comm f k)) (*-assoc k f v))

  window-empty : ∀ {ws} → length ws ≤ 0 → value ws ≡ 0
  window-empty {[]} z≤n = refl

  -- A row adds factor · y to its window.
  row-value : ∀ f c ws ys → f < k → c < k → Digits ws → Digits ys →
    length ws ≤ length ys → value (row f c ws ys) ≡ c + value ws + f * value ys
  row-value f c ws [] f< c< dw dy le =
    trans (cong (c +_) (*-zeroʳ k))
      (sym (trans (cong (λ w → c + w + f * 0) (window-empty le))
        (trans (cong (λ p → c + 0 + p) (*-zeroʳ f)) (+-identityʳ (c + 0)))))
  row-value f c ws (y ∷ ys) f< c< dw (y< ∷ dy) le =
    trans (cong (λ r → low v + k * r)
      (row-value f (high v) (tail0 ws) ys f<
        (row-carry (head0 ws) f y c (head-digit dw) f< y< c<)
        (tail-digits dw) dy (shorter ws le)))
      (trans (cong (low v +_) (trans (*-distribˡ-+ k (high v + value (tail0 ws)) (f * value ys))
        (cong (_+ k * (f * value ys)) (*-distribˡ-+ k (high v) (value (tail0 ws))))))
        (trans (sym (+-assoc (low v) (k * high v + k * value (tail0 ws)) (k * (f * value ys))))
          (trans (cong (_+ k * (f * value ys)) (sym (+-assoc (low v) (k * high v) (k * value (tail0 ws)))))
            (trans (cong (λ w → w + k * value (tail0 ws) + k * (f * value ys)) (sym (low-high v)))
              (trans (+-assoc v (k * value (tail0 ws)) (k * (f * value ys)))
                (trans (rearrange (head0 ws) (f * y) c (k * value (tail0 ws)) (k * (f * value ys)))
                  (cong₂ (λ p q → c + p + q) (sym (value-head ws))
                    (trans (cong (f * y +_) (sym (f-k f (value ys))))
                      (sym (*-distribˡ-+ f y (k * value ys)))))))))))
    where
    v = head0 ws + f * y + c
    shorter : ∀ ws → length ws ≤ suc (length ys) → length (tail0 ws) ≤ length ys
    shorter [] le = z≤n
    shorter (w ∷ ws) (s≤s le) = le

  -- The rows from the least significant digit of x: the row's lowest
  -- position is final, and the rest becomes the next row's window.
  mul-loop : List ℕ → List ℕ → List ℕ → List ℕ
  mul-loop [] ys ws = ws
  mul-loop (x ∷ xs) ys ws =
    head0 (row x 0 ws ys) ∷ mul-loop xs ys (tail0 (row x 0 ws ys))

  zeros : ℕ → List ℕ
  zeros zero = []
  zeros (suc n) = 0 ∷ zeros n

  zeros-value : ∀ n → value (zeros n) ≡ 0
  zeros-value zero = refl
  zeros-value (suc n) = trans (cong (k *_) (zeros-value n)) (*-zeroʳ k)

  zeros-digits : ∀ n → Digits (zeros n)
  zeros-digits zero = []
  zeros-digits (suc n) = s≤s z≤n ∷ zeros-digits n

  zeros-length : ∀ n → length (zeros n) ≡ n
  zeros-length zero = refl
  zeros-length (suc n) = cong suc (zeros-length n)

  row-split : ∀ f ws ys → value (row f 0 ws ys) ≡
    head0 (row f 0 ws ys) + k * value (tail0 (row f 0 ws ys))
  row-split f ws [] = refl
  row-split f ws (y ∷ ys) = refl

  tail-row-length : ∀ f ws ys → length (tail0 (row f 0 ws ys)) ≡ length ys
  tail-row-length f ws [] = refl
  tail-row-length f ws (y ∷ ys) = row-length f _ (tail0 ws) ys

  mul-loop-digits : ∀ xs ys ws → Digits xs → Digits ys → Digits ws →
    Digits (mul-loop xs ys ws)
  mul-loop-digits [] ys ws dx dy dw = dw
  mul-loop-digits (x ∷ xs) ys ws (x< ∷ dx) dy dw =
    head-digit (row-digits x 0 ws ys x< (s≤s z≤n) dw dy) ∷
    mul-loop-digits xs ys _ dx dy (tail-digits (row-digits x 0 ws ys x< (s≤s z≤n) dw dy))

  -- The rows are exact: they add x · y to the window.
  mul-loop-value : ∀ xs ys ws → Digits xs → Digits ys → Digits ws →
    length ws ≡ length ys → value (mul-loop xs ys ws) ≡ value ws + value xs * value ys
  mul-loop-value [] ys ws dx dy dw le = sym (+-identityʳ (value ws))
  mul-loop-value (x ∷ xs) ys ws (x< ∷ dx) dy dw le =
    trans (cong (λ r → head0 (row x 0 ws ys) + k * r)
      (mul-loop-value xs ys (tail0 (row x 0 ws ys)) dx dy
        (tail-digits (row-digits x 0 ws ys x< (s≤s z≤n) dw dy)) (tail-row-length x ws ys)))
      (trans (cong (head0 (row x 0 ws ys) +_)
          (*-distribˡ-+ k (value (tail0 (row x 0 ws ys))) (value xs * value ys)))
        (trans (sym (+-assoc (head0 (row x 0 ws ys)) (k * value (tail0 (row x 0 ws ys)))
            (k * (value xs * value ys))))
          (trans (cong (_+ k * (value xs * value ys))
              (trans (sym (row-split x ws ys))
                (row-value x 0 ws ys x< (s≤s z≤n) dw dy (≡-≤ le))))
            (trans (+-assoc (value ws) (x * value ys) (k * (value xs * value ys)))
              (cong (value ws +_)
                (trans (cong (x * value ys +_) (sym (*-assoc k (value xs) (value ys))))
                  (sym (*-distribʳ-+ x (k * value xs) (value ys)))))))))

  pow-+ : ∀ m n → pow (m + n) ≡ pow m * pow n
  pow-+ zero n = sym (+-identityʳ (pow n))
  pow-+ (suc m) n = trans (cong (k *_) (pow-+ m n)) (sym (*-assoc k (pow m) (pow n)))

  pow-positive : ∀ n → 1 ≤ pow n
  pow-positive n = pow-mono {zero} {n} z≤n

  -- `mul` answers zero for an empty factor, refuses early when
  -- lx + ly - 1 > B, and otherwise runs the rows and publishes the
  -- canonical result. The early refusal loses nothing: x has at least
  -- k^(lx - 1) and y at least k^(ly - 1), so their product needs more than
  -- B digits.
  mul : ℕ → List ℕ → List ℕ → Maybe (List ℕ)
  mul B [] ys = just []
  mul B (x ∷ xs) [] = just []
  mul B (x ∷ xs) (y ∷ ys) =
    if B <ᵇ (length xs + suc (length ys)) then nothing
    else canonical B (mul-loop (x ∷ xs) (y ∷ ys) (zeros (suc (length ys))))

  mul-published : ∀ B xs ys → Canonical xs → Canonical ys → Digits xs → Digits ys →
    Published B (value xs * value ys) (mul B xs ys)
  mul-published B [] ys cx cy dx dy =
    exact [] nil [] refl (pow-positive B)
  mul-published B (x ∷ xs) [] cx cy dx dy =
    exact [] nil [] (sym (*-zeroʳ (value (x ∷ xs)))) (≤-trans (≡-≤ (cong suc (*-zeroʳ (value (x ∷ xs))))) (pow-positive B))
  mul-published B (x ∷ xs) (y ∷ ys) cx cy dx dy =
    decide (B <ᵇ (length xs + suc (length ys)))
      (λ early → subst-mul (if-true early)
        (beyond (≤-trans (pow-mono (shrink (<ᵇ-true _ _ early)))
          (≤-trans (≡-≤ (pow-+ (length xs) (length ys)))
            (*-mono (value-above cx) (value-above cy))))))
      (λ within → subst-mul (if-false within)
        (retarget (trans (mul-loop-value (x ∷ xs) (y ∷ ys) (zeros (suc (length ys))) dx dy
              (zeros-digits (suc (length ys))) (zeros-length (suc (length ys))))
            (cong (_+ value (x ∷ xs) * value (y ∷ ys)) (zeros-value (suc (length ys)))))
          (canonical-published B _ (mul-loop-digits (x ∷ xs) (y ∷ ys) (zeros (suc (length ys))) dx dy
            (zeros-digits (suc (length ys)))))))
    where
    subst-mul : ∀ {r s} → r ≡ s → Published B (value (x ∷ xs) * value (y ∷ ys)) s →
      Published B (value (x ∷ xs) * value (y ∷ ys)) r
    subst-mul refl p = p
    shrink : B < length xs + suc (length ys) → B ≤ length xs + length ys
    shrink lt = ≤-pred (≤-trans lt (≡-≤ (+-suc (length xs) (length ys))))
      where
      ≤-pred : ∀ {m n} → suc m ≤ suc n → m ≤ n
      ≤-pred (s≤s le) = le

  ----------------------------------------------------------------------
  -- compare: lengths first, then digits from the most significant

  data Order : Set where
    less same greater : Order

  compare-nat : ℕ → ℕ → Order
  compare-nat zero zero = same
  compare-nat zero (suc n) = less
  compare-nat (suc m) zero = greater
  compare-nat (suc m) (suc n) = compare-nat m n

  -- String.compare on equal-length strings: the first differing byte from
  -- the most significant decides, which is the last differing digit here.
  decide-digit : ℕ → ℕ → Order → Order
  decide-digit x y same = compare-nat x y
  decide-digit x y less = less
  decide-digit x y greater = greater

  compare-digits : List ℕ → List ℕ → Order
  compare-digits (x ∷ xs) (y ∷ ys) = decide-digit x y (compare-digits xs ys)
  compare-digits xs ys = same

  by-length : Order → List ℕ → List ℕ → Order
  by-length same xs ys = compare-digits xs ys
  by-length less xs ys = less
  by-length greater xs ys = greater

  order : List ℕ → List ℕ → Order
  order xs ys = by-length (compare-nat (length xs) (length ys)) xs ys

  -- What an order means for two numbers.
  data Agrees (m n : ℕ) : Order → Set where
    is-less : m < n → Agrees m n less
    is-same : m ≡ n → Agrees m n same
    is-greater : n < m → Agrees m n greater

  compare-nat-agrees : ∀ m n → Agrees m n (compare-nat m n)
  compare-nat-agrees zero zero = is-same refl
  compare-nat-agrees zero (suc n) = is-less (s≤s z≤n)
  compare-nat-agrees (suc m) zero = is-greater (s≤s z≤n)
  compare-nat-agrees (suc m) (suc n) = lift (compare-nat-agrees m n)
    where
    lift : ∀ {o} → Agrees m n o → Agrees (suc m) (suc n) o
    lift (is-less p) = is-less (s≤s p)
    lift (is-same p) = is-same (cong suc p)
    lift (is-greater p) = is-greater (s≤s p)

  -- A smaller more significant part decides, whatever the low digits are.
  dominate : ∀ {x y a c} → x < k → a < c → x + k * a < y + k * c
  dominate {x} {y} {a} {c} x< a<c =
    ≤-trans (+-monoˡ (k * a) x<)
      (≤-trans (≡-≤ (sym (*-suc k a)))
        (≤-trans (*-monoʳ k a<c) (≤-+ˡ y (k * c))))

  digits-agree : ∀ xs ys → Digits xs → Digits ys → length xs ≡ length ys →
    Agrees (value xs) (value ys) (compare-digits xs ys)
  digits-agree [] [] dx dy eq = is-same refl
  digits-agree (x ∷ xs) (y ∷ ys) (x< ∷ dx) (y< ∷ dy) eq =
    combine (compare-digits xs ys) (digits-agree xs ys dx dy (suc-injective eq))
    where
    suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
    suc-injective refl = refl
    combine : ∀ o → Agrees (value xs) (value ys) o →
      Agrees (value (x ∷ xs)) (value (y ∷ ys)) (decide-digit x y o)
    combine less (is-less p) = is-less (dominate {x} {y} x< p)
    combine greater (is-greater p) = is-greater (dominate {y} {x} y< p)
    combine same (is-same p) = same-tail (compare-nat-agrees x y)
      where
      same-tail : ∀ {o} → Agrees x y o → Agrees (value (x ∷ xs)) (value (y ∷ ys)) o
      same-tail (is-less q) = is-less (≤-trans (+-monoˡ (k * value xs) q)
        (≡-≤ (cong (λ v → y + k * v) p)))
      same-tail (is-same refl) = is-same (cong (λ v → x + k * v) p)
      same-tail (is-greater q) = is-greater (≤-trans (+-monoˡ (k * value ys) q)
        (≡-≤ (cong (λ v → x + k * v) (sym p))))

  -- A canonical number with fewer digits is smaller.
  shorter-less : ∀ xs ys → Digits xs → Canonical ys → length xs < length ys →
    value xs < value ys
  shorter-less xs (y ∷ ys) dx cy (s≤s le) =
    ≤-trans (value-below dx) (≤-trans (pow-mono le) (value-above cy))

  -- So `compare` is the numeric order on canonical encodings.
  order-agrees : ∀ xs ys → Canonical xs → Canonical ys → Digits xs → Digits ys →
    Agrees (value xs) (value ys) (order xs ys)
  order-agrees xs ys cx cy dx dy =
    from-length (compare-nat-agrees (length xs) (length ys))
    where
    from-length : ∀ {o} → Agrees (length xs) (length ys) o →
      Agrees (value xs) (value ys) (by-length o xs ys)
    from-length (is-less p) = is-less (shorter-less xs ys dx cy p)
    from-length (is-same p) = digits-agree xs ys dx dy p
    from-length (is-greater p) = is-greater (shorter-less ys xs dy cx p)

  ----------------------------------------------------------------------
  -- sub: saturating, one pass with a borrow

  -- v = x - y - borrow; a negative v stores v + k and borrows one.
  mutual
    sub-loop : ℕ → List ℕ → List ℕ → List ℕ
    sub-loop br [] ys = []
    sub-loop br (x ∷ xs) ys =
      borrow-step x (head0 ys + br) (x <ᵇ head0 ys + br) xs (tail0 ys)

    borrow-step : ℕ → ℕ → Bool → List ℕ → List ℕ → List ℕ
    borrow-step x t true xs ys = ((x + k) ∸ t) ∷ sub-loop 1 xs ys
    borrow-step x t false xs ys = (x ∸ t) ∷ sub-loop 0 xs ys

  -- `sub` answers zero unless x > y by `compare`.
  sub-after : Order → List ℕ → List ℕ → List ℕ
  sub-after greater xs ys = trim (sub-loop 0 xs ys)
  sub-after less xs ys = []
  sub-after same xs ys = []

  sub : List ℕ → List ℕ → List ℕ
  sub xs ys = sub-after (order xs ys) xs ys

  ∸-+ : ∀ {t x} → t ≤ x → (x ∸ t) + t ≡ x
  ∸-+ {zero} {x} z≤n = +-identityʳ x
  ∸-+ {suc t} {suc x} (s≤s le) = trans (+-suc (x ∸ t) t) (cong suc (∸-+ le))

  ∸-≤ : ∀ x t → x ∸ t ≤ x
  ∸-≤ x zero = ≤-refl x
  ∸-≤ zero (suc t) = z≤n
  ∸-≤ (suc x) (suc t) = ≤-step (∸-≤ x t)

  ∸-zero : ∀ {m n} → m ≤ n → m ∸ n ≡ 0
  ∸-zero {zero} {zero} z≤n = refl
  ∸-zero {zero} {suc n} z≤n = refl
  ∸-zero (s≤s le) = ∸-zero le

  +-∸ : ∀ r v x → r + v ≡ x → r ≡ x ∸ v
  +-∸ r zero x eq = trans (sym (+-identityʳ r)) eq
  +-∸ r (suc v) zero eq with trans (sym (+-suc r v)) eq
  ... | ()
  +-∸ r (suc v) (suc x) eq = +-∸ r v x (suc-injective (trans (sym (+-suc r v)) eq))
    where
    suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
    suc-injective refl = refl

  <-≤ : ∀ {m n} → m < n → m ≤ n
  <-≤ {zero} lt = z≤n
  <-≤ {suc m} (s≤s lt) = s≤s (<-≤ lt)

  -- The digit stored after a borrow is below the base.
  borrowed-digit : ∀ x t → x < t → t ≤ x + k → (x + k) ∸ t < k
  borrowed-digit x t lt room = settle (compare k ((x + k) ∸ t))
    where
    settle : (k ≤ (x + k) ∸ t) ⊎ ((x + k) ∸ t < k) → (x + k) ∸ t < k
    settle (inj₂ below) = below
    settle (inj₁ above) = ⊥-elim (≤-<-absurd
      (≤-trans (+-monoˡ t above) (≡-≤ (∸-+ room)))
      (≤-trans (≡-≤ (trans (cong suc (+-comm x k)) (sym (+-suc k x)))) (+-monoʳ k lt)))

  -- d + k·r + (h + k·a + c) = (d + (h + c)) + k·(r + a).
  regroup : ∀ d r h a c → (d + k * r) + (h + k * a + c) ≡ (d + (h + c)) + k * (r + a)
  regroup d r h a c =
    trans (cong ((d + k * r) +_) (trans (+-assoc h (k * a) c)
        (trans (cong (h +_) (+-comm (k * a) c)) (sym (+-assoc h c (k * a))))))
      (trans (swap-middle d (k * r) (h + c) (k * a))
        (cong ((d + (h + c)) +_) (sym (*-distribˡ-+ k r a))))

  -- A borrow never reaches past the base: t = digit + borrow ≤ k.
  step-room : ∀ {h br} → h < k → br ≤ 1 → h + br ≤ k
  step-room {h} {br} (s≤s h≤) br≤ =
    ≤-trans (+-monoʳ h br≤) (≤-trans (≡-≤ (+-comm h 1)) (s≤s h≤))

  -- The loop is exact: with y + borrow ≤ x it writes x - y - borrow.
  sub-loop-value : ∀ br xs ys → br ≤ 1 → Digits xs → Digits ys →
    value ys + br ≤ value xs →
    value (sub-loop br xs ys) + (value ys + br) ≡ value xs
  sub-loop-value br [] ys br≤ dx dy le = nothing-left le
    where
    nothing-left : ∀ {m} → m ≤ 0 → 0 + m ≡ 0
    nothing-left z≤n = refl
  sub-loop-value br (x ∷ xs) ys br≤ (x< ∷ dx) dy le =
    decide (x <ᵇ t) borrows fits
    where
    h = head0 ys
    a = value (tail0 ys)
    t = h + br
    swap-br : h + k * a + br ≡ t + k * a
    swap-br = trans (+-assoc h (k * a) br)
      (trans (cong (h +_) (+-comm (k * a) br)) (sym (+-assoc h br (k * a))))
    le′ : t + k * a ≤ x + k * value xs
    le′ = ≤-trans (≡-≤ (sym (trans (cong (_+ br) (value-head ys)) swap-br))) le
    goal-shape : ∀ d r → (d + k * r) + (value ys + br) ≡ (d + t) + k * (r + a)
    goal-shape d r =
      trans (cong (λ v → (d + k * r) + (v + br)) (value-head ys)) (regroup d r h a br)
    borrows : (x <ᵇ t) ≡ true → value (sub-loop br (x ∷ xs) ys) + (value ys + br) ≡ value (x ∷ xs)
    borrows b = trans (cong (λ l → value l + (value ys + br)) step)
      (trans (goal-shape ((x + k) ∸ t) (value r))
        (trans (cong (_+ k * (value r + a)) (∸-+ room))
          (trans (+-assoc x k (k * (value r + a)))
            (cong (x +_) (trans (sym (*-suc k (value r + a)))
              (cong (k *_) (trans (sym (+-suc (value r) a))
                (trans (cong (value r +_) (+-comm 1 a)) rest))))))))
      where
      lt : x < t
      lt = <ᵇ-true x t b
      room : t ≤ x + k
      room = ≤-trans (step-room (head-digit dy) br≤) (≤-+ˡ x k)
      tail-bound : a + 1 ≤ value xs
      tail-bound = settle (compare (suc a) (value xs))
        where
        settle : (suc a ≤ value xs) ⊎ (value xs < suc a) → a + 1 ≤ value xs
        settle (inj₁ ok) = ≤-trans (≡-≤ (+-comm a 1)) ok
        settle (inj₂ (s≤s small)) = ⊥-elim (≤-<-absurd le′
          (≤-trans (+-monoˡ (k * value xs) lt) (+-monoʳ t (*-monoʳ k small))))
      r = sub-loop 1 xs (tail0 ys)
      rest : value r + (a + 1) ≡ value xs
      rest = sub-loop-value 1 xs (tail0 ys) (≤-refl 1) dx (tail-digits dy) tail-bound
      step : sub-loop br (x ∷ xs) ys ≡ ((x + k) ∸ t) ∷ r
      step = cong (λ c → borrow-step x t c xs (tail0 ys)) b
    fits : (x <ᵇ t) ≡ false → value (sub-loop br (x ∷ xs) ys) + (value ys + br) ≡ value (x ∷ xs)
    fits f = trans (cong (λ l → value l + (value ys + br)) step)
      (trans (goal-shape (x ∸ t) (value r))
        (trans (cong (_+ k * (value r + a)) (∸-+ enough))
          (cong (λ v → x + k * v)
            (trans (cong (value r +_) (sym (+-identityʳ a))) rest))))
      where
      enough : t ≤ x
      enough = <ᵇ-false x t f
      tail-bound : a + 0 ≤ value xs
      tail-bound = settle (compare a (value xs))
        where
        settle : (a ≤ value xs) ⊎ (value xs < a) → a + 0 ≤ value xs
        settle (inj₁ ok) = ≤-trans (≡-≤ (+-identityʳ a)) ok
        settle (inj₂ small) = ⊥-elim (≤-<-absurd le′ (dominate {x} {t} x< small))
      r = sub-loop 0 xs (tail0 ys)
      rest : value r + (a + 0) ≡ value xs
      rest = sub-loop-value 0 xs (tail0 ys) z≤n dx (tail-digits dy) tail-bound
      step : sub-loop br (x ∷ xs) ys ≡ (x ∸ t) ∷ r
      step = cong (λ c → borrow-step x t c xs (tail0 ys)) f

  sub-loop-digits : ∀ br xs ys → br ≤ 1 → Digits xs → Digits ys →
    Digits (sub-loop br xs ys)
  sub-loop-digits br [] ys br≤ dx dy = []
  sub-loop-digits br (x ∷ xs) ys br≤ (x< ∷ dx) dy =
    decide (x <ᵇ head0 ys + br)
      (λ b → subst-digits (cong (λ c → borrow-step x (head0 ys + br) c xs (tail0 ys)) b)
        (borrowed-digit x _ (<ᵇ-true x _ b)
            (≤-trans (step-room (head-digit dy) br≤) (≤-+ˡ x k))
          ∷ sub-loop-digits 1 xs (tail0 ys) (≤-refl 1) dx (tail-digits dy)))
      (λ f → subst-digits (cong (λ c → borrow-step x (head0 ys + br) c xs (tail0 ys)) f)
        (≤-trans (s≤s (∸-≤ x (head0 ys + br))) x< ∷ sub-loop-digits 0 xs (tail0 ys) z≤n dx (tail-digits dy)))
    where
    subst-digits : ∀ {l l′} → l ≡ l′ → Digits l′ → Digits l
    subst-digits refl d = d

  -- So `sub` is exact subtraction saturated at zero, published
  -- canonically.
  sub-value : ∀ xs ys → Canonical xs → Canonical ys → Digits xs → Digits ys →
    value (sub xs ys) ≡ value xs ∸ value ys
  sub-value xs ys cx cy dx dy = by-order (order-agrees xs ys cx cy dx dy)
    where
    by-order : ∀ {o} → Agrees (value xs) (value ys) o →
      value (sub-after o xs ys) ≡ value xs ∸ value ys
    by-order (is-less p) = sym (∸-zero (<-≤ p))
    by-order (is-same p) = sym (∸-zero (≡-≤ p))
    by-order (is-greater p) =
      trans (trim-value (sub-loop 0 xs ys))
        (+-∸ (value (sub-loop 0 xs ys)) (value ys) (value xs)
          (trans (cong (value (sub-loop 0 xs ys) +_) (sym (+-identityʳ (value ys))))
            (sub-loop-value 0 xs ys z≤n dx dy
              (≤-trans (≡-≤ (+-identityʳ (value ys))) (<-≤ p)))))

  sub-canonical : ∀ xs ys → Canonical xs → Canonical ys → Digits xs → Digits ys →
    Canonical (sub xs ys) × Digits (sub xs ys)
  sub-canonical xs ys cx cy dx dy = by-order (order xs ys)
    where
    by-order : ∀ o → Canonical (sub-after o xs ys) × Digits (sub-after o xs ys)
    by-order greater = trim-canonical (sub-loop 0 xs ys) , trim-digits (sub-loop-digits 0 xs ys z≤n dx dy)
    by-order less = nil , []
    by-order same = nil , []
