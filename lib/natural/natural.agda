{-# OPTIONS --safe --without-K #-}

-- The canonical encoding of natural.ml. A value is its base-256 digits.
-- natural.ml stores them most significant first; this model lists them
-- least significant first, so the leading zeros of the implementation are
-- the trailing zeros here. Trimming them keeps the value, yields the
-- canonical form, and leaves a canonical list unchanged. Zero is the empty
-- list. The Base module below models the arithmetic loops and proves them
-- exact within the bound.
module natural where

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

decode : List ℕ → ℕ
decode [] = 0
decode (d ∷ ds) = d + 256 * decode ds

-- Prepend a digit to a trimmed rest without creating a final zero.
cons : ℕ → List ℕ → List ℕ
cons zero [] = []
cons (suc d) [] = suc d ∷ []
cons d (r ∷ rs) = d ∷ r ∷ rs

trim : List ℕ → List ℕ
trim [] = []
trim (d ∷ ds) = cons d (trim ds)

-- The most significant digit, the last one listed, is not zero.
data Canonical : List ℕ → Set where
  nil : Canonical []
  top : ∀ d → Canonical (suc d ∷ [])
  more : ∀ d r rs → Canonical (r ∷ rs) → Canonical (d ∷ r ∷ rs)

decode-cons : ∀ d r → decode (cons d r) ≡ d + 256 * decode r
decode-cons zero [] = refl
decode-cons (suc d) [] = refl
decode-cons zero (r ∷ rs) = refl
decode-cons (suc d) (r ∷ rs) = refl

trim-decode : ∀ ds → decode (trim ds) ≡ decode ds
trim-decode [] = refl
trim-decode (d ∷ ds) rewrite decode-cons d (trim ds) | trim-decode ds = refl

cons-canonical : ∀ d r → Canonical r → Canonical (cons d r)
cons-canonical zero [] nil = nil
cons-canonical (suc d) [] nil = top d
cons-canonical zero (r ∷ rs) c = more zero r rs c
cons-canonical (suc d) (r ∷ rs) c = more (suc d) r rs c

trim-canonical : ∀ ds → Canonical (trim ds)
trim-canonical [] = nil
trim-canonical (d ∷ ds) = cons-canonical d (trim ds) (trim-canonical ds)

trim-canonical-identity : ∀ {ds} → Canonical ds → trim ds ≡ ds
trim-canonical-identity nil = refl
trim-canonical-identity (top d) = refl
trim-canonical-identity (more zero r rs c) rewrite trim-canonical-identity c = refl
trim-canonical-identity (more (suc d) r rs c) rewrite trim-canonical-identity c = refl

-- Zero has exactly the empty encoding among canonical lists.
shifted-zero : ∀ n → 256 * n ≡ 0 → n ≡ 0
shifted-zero zero _ = refl
shifted-zero (suc n) ()

zero-empty : ∀ {ds} → Canonical ds → decode ds ≡ 0 → ds ≡ []
zero-empty nil _ = refl
zero-empty (top d) ()
zero-empty (more zero r rs c) p with zero-empty c (shifted-zero (decode (r ∷ rs)) p)
... | ()
zero-empty (more (suc d) r rs c) ()

------------------------------------------------------------------------
-- Digits in a base of at least two

-- The proofs below hold in every base k = 2 + b and are used with
-- b = 254, k = 256. Stating them for a variable base keeps the literal 256
-- folded.
module Base (b : ℕ) where

  k : ℕ
  k = suc (suc b)

  value : List ℕ → ℕ
  value [] = 0
  value (d ∷ ds) = d + k * value ds

  data Digits : List ℕ → Set where
    [] : Digits []
    _∷_ : ∀ {d ds} → d < k → Digits ds → Digits (d ∷ ds)

  ≤-+ˡ : ∀ d m → m ≤ d + m
  ≤-+ˡ zero m = ≤-refl m
  ≤-+ˡ (suc d) m = ≤-step (≤-+ˡ d m)

  interchange : ∀ l m n → l + (m + n) ≡ m + (l + n)
  interchange l m n =
    trans (sym (+-assoc l m n))
      (trans (cong (λ x → x + n) (+-comm l m)) (+-assoc m l n))

  ----------------------------------------------------------------------
  -- `n land 255` and `n lsr 8`: the low digit and the carry

  record Split (v : ℕ) : Set where
    constructor split
    field
      low high : ℕ
      low-bound : low < k
      equation : v ≡ low + k * high

  -- A digit below the base is either the top digit k - 1 or not.
  top-or-below : ∀ l → l ≤ suc b → (l < suc b) ⊎ (l ≡ suc b)
  top-or-below l le = settle (compare (suc l) (suc b))
    where
    settle : (suc l ≤ suc b) ⊎ (suc b < suc l) → (l < suc b) ⊎ (l ≡ suc b)
    settle (inj₁ below) = inj₁ below
    settle (inj₂ (s≤s above)) = inj₂ (antisym le above)
      where
      antisym : ∀ {m n} → m ≤ n → n ≤ m → m ≡ n
      antisym z≤n z≤n = refl
      antisym (s≤s p) (s≤s q) = cong suc (antisym p q)

  -- Counting up to v: below the top digit the low digit grows; at the top
  -- it wraps to zero and the carry grows.
  divide : ∀ v → Split v
  divide zero = split 0 0 (s≤s z≤n) (sym (*-zeroʳ k))
  divide (suc v) = next (divide v)
    where
    next : Split v → Split (suc v)
    next (split l h (s≤s le) eq) = wrap (top-or-below l le)
      where
      wrap : (l < suc b) ⊎ (l ≡ suc b) → Split (suc v)
      wrap (inj₁ below) = split (suc l) h (s≤s below) (cong suc eq)
      wrap (inj₂ refl) =
        split 0 (suc h) (s≤s z≤n) (trans (cong suc eq) (sym (*-suc k h)))

  low high : ℕ → ℕ
  low v = Split.low (divide v)
  high v = Split.high (divide v)

  low-bound : ∀ v → low v < k
  low-bound v = Split.low-bound (divide v)

  low-high : ∀ v → v ≡ low v + k * high v
  low-high v = Split.equation (divide v)

  -- The split is unique: a digit below the base and a carry determine
  -- the number, and the number determines both.
  past-digit : ∀ {l} l′ x → l < k → l ≡ l′ + (k + x) → ⊥
  past-digit l′ x lt eq =
    ≤-<-absurd (≤-trans (≤-+ʳ k x) (≤-trans (≤-+ˡ l′ (k + x)) (≡-≤ (sym eq)))) lt
    where
    ≡-≤ : ∀ {m n} → m ≡ n → m ≤ n
    ≡-≤ {m} refl = ≤-refl m

  split-unique : ∀ {l l′} h h′ → l < k → l′ < k →
    l + k * h ≡ l′ + k * h′ → (l ≡ l′) × (h ≡ h′)
  split-unique {l} {l′} zero zero lt lt′ eq =
    trans (sym (+-identityʳ l))
      (trans (cong (l +_) (sym (*-zeroʳ k)))
        (trans eq (trans (cong (l′ +_) (*-zeroʳ k)) (+-identityʳ l′)))) , refl
  split-unique {l} {l′} zero (suc h′) lt lt′ eq = ⊥-elim (past-digit l′ (k * h′) lt
    (trans (sym (+-identityʳ l))
      (trans (cong (l +_) (sym (*-zeroʳ k))) (trans eq (cong (l′ +_) (*-suc k h′))))))
  split-unique {l} {l′} (suc h) zero lt lt′ eq = ⊥-elim (past-digit l (k * h) lt′
    (trans (sym (+-identityʳ l′))
      (trans (cong (l′ +_) (sym (*-zeroʳ k)))
        (trans (sym eq) (cong (l +_) (*-suc k h))))))
  split-unique {l} {l′} (suc h) (suc h′) lt lt′ eq =
    lift (split-unique h h′ lt lt′ (+-cancelˡ k
      (trans (sym (interchange l k (k * h)))
        (trans (cong (l +_) (sym (*-suc k h)))
          (trans eq (trans (cong (l′ +_) (*-suc k h′)) (interchange l′ k (k * h′))))))))
    where
    lift : (l ≡ l′) × (h ≡ h′) → (l ≡ l′) × (suc h ≡ suc h′)
    lift (same , carry) = same , cong suc carry

  -- So the computed digit and carry are those of any split.
  low-exact : ∀ v l h → l < k → v ≡ l + k * h → (low v ≡ l) × (high v ≡ h)
  low-exact v l h lt eq =
    split-unique (high v) h (low-bound v) lt (trans (sym (low-high v)) eq)

  -- A carry is small when the number is: v < k · (c + 1) gives a carry of
  -- at most c.
  high-below : ∀ v c → v < k * suc c → high v ≤ c
  high-below v c lt = settle (compare (high v) c)
    where
    settle : (high v ≤ c) ⊎ (c < high v) → high v ≤ c
    settle (inj₁ le) = le
    settle (inj₂ over) = ⊥-elim (≤-<-absurd
      (≤-trans (*-monoʳ k over)
        (≤-trans (≤-+ˡ (low v) (k * high v)) (≡-≤ (sym (low-high v))))) lt)
      where
      ≡-≤ : ∀ {m n} → m ≡ n → m ≤ n
      ≡-≤ {m} refl = ≤-refl m

  ----------------------------------------------------------------------
  -- Canonical encodings

  cons-value : ∀ d r → value (cons d r) ≡ d + k * value r
  cons-value zero [] = sym (*-zeroʳ k)
  cons-value (suc d) [] = refl
  cons-value zero (r ∷ rs) = refl
  cons-value (suc d) (r ∷ rs) = refl

  trim-value : ∀ ds → value (trim ds) ≡ value ds
  trim-value [] = refl
  trim-value (d ∷ ds) =
    trans (cons-value d (trim ds)) (cong (λ v → d + k * v) (trim-value ds))

  cons-digits : ∀ {d r} → d < k → Digits r → Digits (cons d r)
  cons-digits {zero} {[]} lt [] = []
  cons-digits {suc d} {[]} lt [] = lt ∷ []
  cons-digits {zero} {r ∷ rs} lt ds = lt ∷ ds
  cons-digits {suc d} {r ∷ rs} lt ds = lt ∷ ds

  trim-digits : ∀ {ds} → Digits ds → Digits (trim ds)
  trim-digits [] = []
  trim-digits (lt ∷ ds) = cons-digits lt (trim-digits ds)

  tail-canonical : ∀ {d ds} → Canonical (d ∷ ds) → Canonical ds
  tail-canonical (top d) = nil
  tail-canonical (more d r rs c) = c

  positive : ∀ {d ds} → Canonical (d ∷ ds) → 1 ≤ value (d ∷ ds)
  positive (top d) = s≤s z≤n
  positive (more d r rs c) =
    ≤-trans (lift (positive c)) (≤-+ˡ d (k * value (r ∷ rs)))
    where
    lift : ∀ {v} → 1 ≤ v → 1 ≤ k * v
    lift {suc v} p = ≤-trans (s≤s z≤n) (≤-trans (≤-+ʳ k (k * v)) (≡-≤ (sym (*-suc k v))))
      where
      ≡-≤ : ∀ {m n} → m ≡ n → m ≤ n
      ≡-≤ {m} refl = ≤-refl m

  -- Canonical encodings are unique: two canonical digit lists with the
  -- same value are the same list, so equal numbers have equal strings.
  canonical-unique : ∀ {xs ys} → Canonical xs → Canonical ys → Digits xs →
    Digits ys → value xs ≡ value ys → xs ≡ ys
  canonical-unique nil nil [] [] eq = refl
  canonical-unique nil (top d) [] ys ()
  canonical-unique nil (more d r rs c) [] ys eq =
    ⊥-elim (≤-<-absurd (≤-trans (positive (more d r rs c)) (≡-≤ (sym eq))) (s≤s z≤n))
    where
    ≡-≤ : ∀ {m n} → m ≡ n → m ≤ n
    ≡-≤ {m} refl = ≤-refl m
  canonical-unique (top d) nil xs [] ()
  canonical-unique (more d r rs c) nil xs [] eq =
    ⊥-elim (≤-<-absurd (≤-trans (positive (more d r rs c)) (≡-≤ eq)) (s≤s z≤n))
    where
    ≡-≤ : ∀ {m n} → m ≡ n → m ≤ n
    ≡-≤ {m} refl = ≤-refl m
  canonical-unique {x ∷ xs} {y ∷ ys} cx cy (x< ∷ dx) (y< ∷ dy) eq =
    join (split-unique (value xs) (value ys) x< y< eq)
    where
    join : (x ≡ y) × (value xs ≡ value ys) → x ∷ xs ≡ y ∷ ys
    join (refl , rest) =
      cong (x ∷_) (canonical-unique (tail-canonical cx) (tail-canonical cy) dx dy rest)

  ----------------------------------------------------------------------
  -- Length and value

  pow : ℕ → ℕ
  pow zero = 1
  pow (suc n) = k * pow n

  ≡-≤ : ∀ {m n} → m ≡ n → m ≤ n
  ≡-≤ {m} refl = ≤-refl m

  -- n digits hold a value below k^n …
  value-below : ∀ {ds} → Digits ds → value ds < pow (length ds)
  value-below [] = s≤s z≤n
  value-below {d ∷ ds} (lt ∷ rest) =
    ≤-trans (+-monoˡ (k * value ds) lt)
      (≤-trans (≡-≤ (sym (*-suc k (value ds)))) (*-monoʳ k (value-below rest)))

  -- … and a canonical list of n + 1 digits holds at least k^n.
  value-above : ∀ {d ds} → Canonical (d ∷ ds) → pow (length ds) ≤ value (d ∷ ds)
  value-above (top d) = s≤s z≤n
  value-above (more d r rs c) =
    ≤-trans (*-monoʳ k (value-above c)) (≤-+ˡ d (k * value (r ∷ rs)))

  pow-grows : ∀ n → pow n ≤ pow (suc n)
  pow-grows n = ≤-+ʳ (pow n) (suc b * pow n)

  pow-mono : ∀ {m n} → m ≤ n → pow m ≤ pow n
  pow-mono {zero} {zero} z≤n = ≤-refl 1
  pow-mono {zero} {suc n} z≤n = ≤-trans (pow-mono {zero} {n} z≤n) (pow-grows n)
  pow-mono (s≤s le) = *-monoʳ k (pow-mono le)

  -- A canonical list fits B digits exactly when its value is below k^B.
  fits-below : ∀ {ds} B → Digits ds → length ds ≤ B → value ds < pow B
  fits-below B ds le = ≤-trans (value-below ds) (pow-mono le)

  past-above : ∀ {ds} B → Canonical ds → B < length ds → pow B ≤ value ds
  past-above {d ∷ ds} B c (s≤s le) = ≤-trans (pow-mono le) (value-above c)

  -- `canonical`: trim, then refuse more than [B] digits.
  canonical : ℕ → List ℕ → Maybe (List ℕ)
  canonical B out = if B <ᵇ length (trim out) then nothing else just (trim out)

  <ᵇ-true : ∀ m n → (m <ᵇ n) ≡ true → m < n
  <ᵇ-true zero (suc n) p = s≤s z≤n
  <ᵇ-true (suc m) (suc n) p = s≤s (<ᵇ-true m n p)

  <ᵇ-false : ∀ m n → (m <ᵇ n) ≡ false → n ≤ m
  <ᵇ-false m zero p = z≤n
  <ᵇ-false (suc m) (suc n) p = s≤s (<ᵇ-false m n p)

  -- A published result is canonical, keeps its digits and value, and fits
  -- the bound; a refusal means the value needs more than B digits.
  data Published (B v : ℕ) : Maybe (List ℕ) → Set where
    exact : ∀ zs → Canonical zs → Digits zs → value zs ≡ v → v < pow B →
      Published B v (just zs)
    beyond : pow B ≤ v → Published B v nothing

  retarget : ∀ {B v w r} → v ≡ w → Published B v r → Published B w r
  retarget refl p = p

  canonical-published : ∀ B out → Digits out →
    Published B (value out) (canonical B out)
  canonical-published B out ds =
    decide (B <ᵇ length (trim out))
      (λ over → subst-published (if-true over)
        (beyond (≤-trans (past-above B (trim-canonical out) (<ᵇ-true _ _ over))
          (≡-≤ (trim-value out)))))
      (λ within → subst-published (if-false within)
        (exact (trim out) (trim-canonical out) (trim-digits ds) (trim-value out)
          (≤-trans (≡-≤ (cong suc (sym (trim-value out))))
            (fits-below B (trim-digits ds) (<ᵇ-false _ _ within)))))
    where
    subst-published : ∀ {r s} → r ≡ s → Published B (value out) s →
      Published B (value out) r
    subst-published refl p = p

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

  ----------------------------------------------------------------------
  -- div_mod: byte-wise long division with a binary-searched digit

  -- `scale x d` for a byte d: one pass of v = digit · d + carry, then
  -- the final carry; zero for d = 0.
  scale-loop : ℕ → ℕ → List ℕ → List ℕ
  scale-loop d c [] = c ∷ []
  scale-loop d c (x ∷ xs) = low (x * d + c) ∷ scale-loop d (high (x * d + c)) xs

  scale : List ℕ → ℕ → List ℕ
  scale xs zero = []
  scale xs (suc d) = trim (scale-loop (suc d) 0 xs)

  -- The pass is the row of `mul` over an empty window.
  scale-row : ∀ d c xs → scale-loop d c xs ≡ row d c [] xs
  scale-row d c [] = refl
  scale-row d c (x ∷ xs) =
    trans (cong (λ v → low v ∷ scale-loop d (high v) xs) (cong (_+ c) (*-comm x d)))
      (cong (low (d * x + c) ∷_) (scale-row d (high (d * x + c)) xs))

  scale-value : ∀ xs d → d < k → Digits xs → value (scale xs d) ≡ value xs * d
  scale-value xs zero d< dx = sym (*-zeroʳ (value xs))
  scale-value xs (suc d) d< dx =
    trans (trim-value (scale-loop (suc d) 0 xs))
      (trans (cong value (scale-row (suc d) 0 xs))
        (trans (row-value (suc d) 0 [] xs d< (s≤s z≤n) [] dx z≤n)
          (*-comm (suc d) (value xs))))

  scale-canonical : ∀ xs d → d < k → Digits xs →
    Canonical (scale xs d) × Digits (scale xs d)
  scale-canonical xs zero d< dx = nil , []
  scale-canonical xs (suc d) d< dx =
    trim-canonical (scale-loop (suc d) 0 xs) ,
    trim-digits (subst-digits (scale-row (suc d) 0 xs) (row-digits (suc d) 0 [] xs d< (s≤s z≤n) [] dx))
    where
    subst-digits : ∀ {l l′} → l ≡ l′ → Digits l′ → Digits l
    subst-digits refl d = d

  -- `shift_in r byte`: k · r + byte, canonical.
  shift-in : List ℕ → ℕ → List ℕ
  shift-in [] zero = []
  shift-in [] (suc d) = suc d ∷ []
  shift-in (r ∷ rs) d = d ∷ r ∷ rs

  shift-in-value : ∀ r d → value (shift-in r d) ≡ d + k * value r
  shift-in-value [] zero = sym (*-zeroʳ k)
  shift-in-value [] (suc d) = refl
  shift-in-value (r ∷ rs) d = refl

  shift-in-canonical : ∀ r d → Canonical r → d < k → Digits r →
    Canonical (shift-in r d) × Digits (shift-in r d)
  shift-in-canonical [] zero cr d< dr = nil , []
  shift-in-canonical [] (suc d) cr d< dr = top d , (d< ∷ [])
  shift-in-canonical (r ∷ rs) d cr d< dr = more d r rs cr , (d< ∷ dr)

  -- The binary search: the largest q in low .. high that passes the test.
  half : ℕ → ℕ
  half zero = zero
  half (suc zero) = zero
  half (suc (suc n)) = suc (half n)

  -- `search low high`: if low >= high then low, else probe the middle
  -- (low + high + 1) / 2 and keep the half that can hold the answer. The
  -- fuel bounds the recursion; the bound below shows it never runs out.
  mutual
    search : (ℕ → Bool) → ℕ → ℕ → ℕ → ℕ
    search test zero low high = low
    search test (suc fuel) low high =
      if low <ᵇ high then probe test fuel low high (half (low + high + 1)) (test (half (low + high + 1)))
      else low

    probe : (ℕ → Bool) → ℕ → ℕ → ℕ → ℕ → Bool → ℕ
    probe test fuel low high middle true = search test fuel middle high
    probe test fuel low high middle false = search test fuel low (middle ∸ 1)

  half-double : ∀ n → half (n + n) ≡ n
  half-double zero = refl
  half-double (suc n) = trans (cong half (cong suc (+-suc n n))) (cong suc (half-double n))

  half-mono : ∀ {m n} → m ≤ n → half m ≤ half n
  half-mono {zero} le = z≤n
  half-mono {suc zero} le = z≤n
  half-mono {suc (suc m)} (s≤s (s≤s le)) = s≤s (half-mono le)

  -- For low < high the middle lies in low + 1 .. high.
  middle-sum : ∀ low high → low + high + 1 ≡ suc (low + high)
  middle-sum low high =
    trans (+-assoc low high 1) (trans (cong (low +_) (+-comm high 1)) (+-suc low high))

  middle-above : ∀ low high → low < high → low < half (low + high + 1)
  middle-above low high lt =
    ≤-trans (≡-≤ (sym (half-double (suc low))))
      (half-mono (≤-trans (s≤s (+-monoʳ low lt)) (≡-≤ (sym (middle-sum low high)))))

  middle-below : ∀ low high → low < high → half (low + high + 1) ≤ high
  middle-below low high lt =
    ≤-trans (half-mono (≤-trans (≡-≤ (middle-sum low high)) (+-monoˡ high lt)))
      (≡-≤ (half-double high))

  -- What the search returns: a passing digit that is the peak digit or
  -- whose successor, itself a digit, fails.
  data Next (test : ℕ → Bool) (peak r : ℕ) : Set where
    at-top : r ≡ peak → Next test peak r
    fails-next : suc r ≤ peak → test (suc r) ≡ false → Next test peak r

  record Found (test : ℕ → Bool) (peak r : ℕ) : Set where
    constructor found
    field
      passes : test r ≡ true
      next : Next test peak r
      within : r ≤ peak

  antisym : ∀ {m n} → m ≤ n → n ≤ m → m ≡ n
  antisym z≤n z≤n = refl
  antisym (s≤s p) (s≤s q) = cong suc (antisym p q)

  search-found : ∀ test peak fuel low high → test low ≡ true →
    Next test peak high → low ≤ high → high ≤ peak → high < low + fuel →
    Found test peak (search test fuel low high)
  search-found test peak zero low high pass next le top-le fuel-lt =
    ⊥-elim (≤-<-absurd le (≤-trans fuel-lt (≡-≤ (+-identityʳ low))))
  search-found test peak (suc fuel) low high pass next le top-le fuel-lt =
    decide (low <ᵇ high)
      (λ lt → trans-found (if-true lt) (middle (<ᵇ-true low high lt)))
      (λ ge → trans-found (if-false ge)
        (settle (antisym le (<ᵇ-false low high ge))))
    where
    trans-found : ∀ {r s} → r ≡ s → Found test peak s → Found test peak r
    trans-found refl f = f
    settle : low ≡ high → Found test peak low
    settle refl = found pass next le′
      where
      le′ = top-le
    middle : low < high → Found test peak
      (probe test fuel low high (half (low + high + 1)) (test (half (low + high + 1))))
    middle lt = decide (test m)
        (λ yes → trans-found (cong (probe test fuel low high m) yes)
          (search-found test peak fuel m high yes next (middle-below low high lt) top-le
            (≤-trans fuel-lt (≤-trans (≡-≤ (+-suc low fuel)) (+-monoˡ fuel (middle-above low high lt))))))
        (λ no → trans-found (cong (probe test fuel low high m) no)
          (search-found test peak fuel low (m ∸ 1) pass
            (fails-next (≤-trans (≡-≤ (suc-pred m-pos)) (≤-trans (middle-below low high lt) top-le))
              (trans (cong test (suc-pred m-pos)) no))
            (pred-≥ (middle-above low high lt))
            (≤-trans (∸-≤ m 1) (≤-trans (middle-below low high lt) top-le))
            (≤-trans (≡-≤ (suc-pred m-pos))
              (≤-trans (middle-below low high lt) (≤-pred-fuel (≤-trans fuel-lt (≡-≤ (+-suc low fuel))))))))
      where
      m = half (low + high + 1)
      suc′ : ℕ → ℕ
      suc′ n = suc n
      m-pos : 1 ≤ m
      m-pos = ≤-trans (s≤s z≤n) (middle-above low high lt)
      suc-pred : ∀ {n} → 1 ≤ n → suc (n ∸ 1) ≡ n
      suc-pred {suc n} p = cong suc (∸-zero-r n)
        where
        ∸-zero-r : ∀ n → n ∸ 0 ≡ n
        ∸-zero-r n = refl
      pred-≥ : ∀ {l n} → l < n → l ≤ n ∸ 1
      pred-≥ {l} {suc n} (s≤s p) = p
      pred-below : ∀ {n} → 1 ≤ n → n ∸ 1 < n
      pred-below {suc n} p = ≤-refl (suc n)
      ≤-pred-fuel : high < suc (low + fuel) → high ≤ low + fuel
      ≤-pred-fuel (s≤s p) = p

  not-greater : Order → Bool
  not-greater less = true
  not-greater same = true
  not-greater greater = false

  -- The test of the search: `compare (scale y q) current <= 0`.
  fits-test : List ℕ → List ℕ → ℕ → Bool
  fits-test ys current q = not-greater (order (scale ys q) current)

  -- The quotient digit: search 0 .. k - 1.
  digit : List ℕ → List ℕ → ℕ
  digit ys current = search (fits-test ys current) k 0 (suc b)

  record Division : Set where
    constructor division
    field
      quotient remainder : List ℕ

  -- One byte, most significant first: bring it down, find the digit, and
  -- subtract its multiple.
  div-step : List ℕ → ℕ → Division → Division
  div-step ys x (division qs r) =
    division (digit ys (shift-in r x) ∷ qs)
      (sub (shift-in r x) (scale ys (digit ys (shift-in r x))))

  -- Recursing on the least significant digit last processes the bytes
  -- from the most significant, as the loop over i = 0 .. lx - 1 does.
  div-loop : List ℕ → List ℕ → Division
  div-loop ys [] = division [] []
  div-loop ys (x ∷ xs) = div-step ys x (div-loop ys xs)

  -- The test against the numeric order, for a digit q.
  module Test (ys current : List ℕ) (cy : Canonical ys) (dy : Digits ys)
              (cc : Canonical current) (dc : Digits current) where

    agrees : ∀ q → q < k →
      Agrees (value ys * q) (value current) (order (scale ys q) current)
    agrees q q< = retarget-agrees (scale-value ys q q< dy)
      (order-agrees (scale ys q) current (Σ-fst (scale-canonical ys q q< dy)) cc
        (Σ-snd (scale-canonical ys q q< dy)) dc)
      where
      Σ-fst : ∀ {A B : Set} → A × B → A
      Σ-fst (a , b) = a
      Σ-snd : ∀ {A B : Set} → A × B → B
      Σ-snd (a , b) = b
      retarget-agrees : ∀ {m m′ n o} → m ≡ m′ → Agrees m n o → Agrees m′ n o
      retarget-agrees refl a = a

    passes-sound : ∀ q → q < k → fits-test ys current q ≡ true →
      value ys * q ≤ value current
    passes-sound q q< p = from (agrees q q<) p
      where
      from : ∀ {o} → Agrees (value ys * q) (value current) o → not-greater o ≡ true →
        value ys * q ≤ value current
      from (is-less lt) p = <-≤ lt
      from (is-same eq) p = ≡-≤ eq

    passes-complete : ∀ q → q < k → value ys * q ≤ value current →
      fits-test ys current q ≡ true
    passes-complete q q< le = from (agrees q q<)
      where
      from : ∀ {o} → Agrees (value ys * q) (value current) o → not-greater o ≡ true
      from (is-less lt) = refl
      from (is-same eq) = refl
      from (is-greater gt) = ⊥-elim (≤-<-absurd le gt)

    fails-sound : ∀ q → q < k → fits-test ys current q ≡ false →
      value current < value ys * q
    fails-sound q q< p = from (agrees q q<) p
      where
      from : ∀ {o} → Agrees (value ys * q) (value current) o → not-greater o ≡ false →
        value current < value ys * q
      from (is-greater gt) p = gt

  record Exact-division (ys xs : List ℕ) (d : Division) : Set where
    constructor exact-division
    field
      equation : value (Division.quotient d) * value ys + value (Division.remainder d) ≡ value xs
      reduced : value (Division.remainder d) < value ys
      remainder-canonical : Canonical (Division.remainder d)
      remainder-digits : Digits (Division.remainder d)
      quotient-digits : Digits (Division.quotient d)

  ∸-below : ∀ {c a v} → a ≤ c → c < v + a → c ∸ a < v
  ∸-below {c} {a} {v} le lt with compare v (c ∸ a)
  ... | inj₂ below = below
  ... | inj₁ above = ⊥-elim (≤-<-absurd
        (≤-trans (+-monoˡ a above) (≡-≤ (∸-+ le))) lt)

  step-valid : ∀ ys x xs → Canonical ys → Digits ys → 1 ≤ value ys → x < k →
    ∀ d → Exact-division ys xs d → Exact-division ys (x ∷ xs) (div-step ys x d)
  step-valid ys x xs cy dy positive x< (division qs r)
      (exact-division eq red cr dr dq) =
    exact-division equation′ reduced′ (Σ-fst sub-ok) (Σ-snd sub-ok) (q< ∷ dq)
    where
    Σ-fst : ∀ {A B : Set} → A × B → A
    Σ-fst (a , b) = a
    Σ-snd : ∀ {A B : Set} → A × B → B
    Σ-snd (a , b) = b
    c = shift-in r x
    cc = Σ-fst (shift-in-canonical r x cr x< dr)
    dc = Σ-snd (shift-in-canonical r x cr x< dr)
    open Test ys c cy dy cc dc using (passes-sound; passes-complete; fails-sound)
    test = fits-test ys c
    q = digit ys c
    zero-passes : test 0 ≡ true
    zero-passes = passes-complete 0 (s≤s z≤n) (≤-trans (≡-≤ (*-zeroʳ (value ys))) z≤n)
    found-q : Found test (suc b) q
    found-q = search-found test (suc b) k 0 (suc b) zero-passes (at-top refl) z≤n
      (≤-refl (suc b)) (≤-refl k)
    q< : q < k
    q< = s≤s (Found.within found-q)
    below : value ys * q ≤ value c
    below = passes-sound q q< (Found.passes found-q)
    -- The current value is below k · y, so the next digit always fails.
    current-below : value c < value ys * k
    current-below =
      ≤-trans (≡-≤ (cong suc (shift-in-value r x)))
        (≤-trans (+-monoˡ (k * value r) x<)
          (≤-trans (≡-≤ (sym (*-suc k (value r))))
            (≤-trans (*-monoʳ k red) (≡-≤ (*-comm k (value ys))))))
    above : value c < value ys * suc q
    above = from (Found.next found-q)
      where
      from : Next test (suc b) q → value c < value ys * suc q
      from (at-top eq) = ≤-trans current-below (≡-≤ (cong (λ n → value ys * suc n) (sym eq)))
      from (fails-next next< fails) = fails-sound (suc q) (s≤s next<) fails
    sub-ok = sub-canonical c (scale ys q) cc
      (Σ-fst (scale-canonical ys q q< dy)) dc (Σ-snd (scale-canonical ys q q< dy))
    r′-value : value (sub c (scale ys q)) ≡ value c ∸ value ys * q
    r′-value = trans (sub-value c (scale ys q) cc (Σ-fst (scale-canonical ys q q< dy)) dc
        (Σ-snd (scale-canonical ys q q< dy)))
      (cong (value c ∸_) (scale-value ys q q< dy))
    reduced′ : value (sub c (scale ys q)) < value ys
    reduced′ = ≤-trans (≡-≤ (cong suc r′-value))
      (∸-below below (≤-trans above (≡-≤ (*-suc (value ys) q))))
    equation′ : value (q ∷ qs) * value ys + value (sub c (scale ys q)) ≡ value (x ∷ xs)
    equation′ =
      trans (cong (value (q ∷ qs) * value ys +_) r′-value)
        (trans (cong (_+ (value c ∸ value ys * q))
            (trans (*-distribʳ-+ q (k * value qs) (value ys))
              (cong₂ _+_ (*-comm q (value ys)) (*-assoc k (value qs) (value ys)))))
          (trans (+-assoc (value ys * q) (k * (value qs * value ys)) (value c ∸ value ys * q))
            (trans (cong (value ys * q +_) (+-comm (k * (value qs * value ys)) (value c ∸ value ys * q)))
              (trans (sym (+-assoc (value ys * q) (value c ∸ value ys * q) (k * (value qs * value ys))))
                (trans (cong (_+ k * (value qs * value ys))
                    (trans (+-comm (value ys * q) (value c ∸ value ys * q)) (∸-+ below)))
                  (trans (cong (_+ k * (value qs * value ys)) (shift-in-value r x))
                    (trans (+-assoc x (k * value r) (k * (value qs * value ys)))
                      (cong (x +_) (trans (sym (*-distribˡ-+ k (value r) (value qs * value ys)))
                        (cong (k *_) (trans (+-comm (value r) (value qs * value ys)) eq)))))))))))

  div-loop-valid : ∀ ys xs → Canonical ys → Digits ys → 1 ≤ value ys → Digits xs →
    Exact-division ys xs (div-loop ys xs)
  div-loop-valid ys [] cy dy positive dx = exact-division refl positive nil [] []
  div-loop-valid ys (x ∷ xs) cy dy positive (x< ∷ dx) =
    step-valid ys x xs cy dy positive x< (div-loop ys xs)
      (div-loop-valid ys xs cy dy positive dx)

  -- `div_mod`: None for a zero divisor, (0, x) when x < y, and otherwise
  -- the trimmed quotient and the remainder of the loop.
  finish : Division → Division
  finish (division qs r) = division (trim qs) r

  after-order : Order → List ℕ → List ℕ → Division
  after-order less xs ys = division [] xs
  after-order same xs ys = finish (div-loop ys xs)
  after-order greater xs ys = finish (div-loop ys xs)

  div-mod : List ℕ → List ℕ → Maybe Division
  div-mod xs [] = nothing
  div-mod xs (y ∷ ys) = just (after-order (order xs (y ∷ ys)) xs (y ∷ ys))

  -- None exactly for a zero divisor: the only canonical zero is empty.
  div-mod-zero : ∀ xs → div-mod xs [] ≡ nothing
  div-mod-zero xs = refl

  -- Otherwise x = q · y + r with r < y, both canonical.
  record Quotient (ys xs : List ℕ) (d : Division) : Set where
    constructor quotient-of
    field
      division-exact : Exact-division ys xs d
      quotient-canonical : Canonical (Division.quotient d)

  finish-valid : ∀ ys xs d → Exact-division ys xs d → Quotient ys xs (finish d)
  finish-valid ys xs (division qs r) (exact-division eq red cr dr dq) =
    quotient-of (exact-division
        (trans (cong (λ v → v * value ys + value r) (trim-value qs)) eq)
        red cr dr (trim-digits dq))
      (trim-canonical qs)

  div-mod-exact : ∀ xs y ys → Canonical xs → Canonical (y ∷ ys) → Digits xs →
    Digits (y ∷ ys) → Quotient (y ∷ ys) xs (after-order (order xs (y ∷ ys)) xs (y ∷ ys))
  div-mod-exact xs y ys cx cy dx dy = by-order (order-agrees xs (y ∷ ys) cx cy dx dy)
    where
    loop = finish-valid (y ∷ ys) xs (div-loop (y ∷ ys) xs)
      (div-loop-valid (y ∷ ys) xs cy dy (positive cy) dx)
    by-order : ∀ {o} → Agrees (value xs) (value (y ∷ ys)) o →
      Quotient (y ∷ ys) xs (after-order o xs (y ∷ ys))
    by-order (is-less lt) = quotient-of (exact-division refl lt cx dx []) nil
    by-order (is-same eq) = loop
    by-order (is-greater gt) = loop

  ----------------------------------------------------------------------
  -- of_int, to_int, of_word, low_word

  -- `of_int` and the halves of `of_word`: c bytes from the least
  -- significant, each `rest land 255` before `rest lsr 8`.
  bytes-of : ℕ → ℕ → List ℕ
  bytes-of zero n = []
  bytes-of (suc c) n = low n ∷ bytes-of c (high n)

  high-under : ∀ n m → n < k * m → high n < m
  high-under n m lt = settle (compare m (high n))
    where
    settle : (m ≤ high n) ⊎ (high n < m) → high n < m
    settle (inj₂ below) = below
    settle (inj₁ above) = ⊥-elim (≤-<-absurd
      (≤-trans (*-monoʳ k above) (≤-trans (≤-+ˡ (low n) (k * high n)) (≡-≤ (sym (low-high n)))))
      lt)

  bytes-of-value : ∀ c n → n < pow c → value (bytes-of c n) ≡ n
  bytes-of-value zero zero lt = refl
  bytes-of-value zero (suc n) (s≤s ())
  bytes-of-value (suc c) n lt =
    trans (cong (λ v → low n + k * v) (bytes-of-value c (high n) (high-under n (pow c) lt)))
      (sym (low-high n))

  bytes-of-digits : ∀ c n → Digits (bytes-of c n)
  bytes-of-digits zero n = []
  bytes-of-digits (suc c) n = low-bound n ∷ bytes-of-digits c (high n)

  of-int : ℕ → List ℕ
  of-int n = trim (bytes-of 8 n)

  -- Every n below k^8, max_int included, is read back canonically.
  of-int-value : ∀ n → n < pow 8 → value (of-int n) ≡ n
  of-int-value n lt = trans (trim-value (bytes-of 8 n)) (bytes-of-value 8 n lt)

  of-int-canonical : ∀ n → Canonical (of-int n) × Digits (of-int n)
  of-int-canonical n = trim-canonical (bytes-of 8 n) , trim-digits (bytes-of-digits 8 n)

  -- `to_int`: refuse more than 8 bytes, then read from the most
  -- significant with `n lsl 8 lor byte`, refusing when the prefix already
  -- exceeds the guard `max_int lsr 8`. A shift of a prefix within the guard
  -- cannot overflow: it is at most guard · k + (k - 1).
  continue-read : ℕ → ℕ → Maybe ℕ → Maybe ℕ
  continue-read g x nothing = nothing
  continue-read g x (just n) = if g <ᵇ n then nothing else just (n * k + x)

  guard-read : ℕ → List ℕ → Maybe ℕ
  guard-read g [] = just 0
  guard-read g (x ∷ xs) = continue-read g x (guard-read g xs)

  to-int : ℕ → List ℕ → Maybe ℕ
  to-int g xs = if 8 <ᵇ length xs then nothing else guard-read g xs

  -- The largest readable value for a guard g.
  limit : ℕ → ℕ
  limit g = g * k + suc b

  data Read (g v : ℕ) : Maybe ℕ → Set where
    fits : v ≤ limit g → Read g v (just v)
    over : limit g < v → Read g v nothing

  ≤-*k : ∀ v → v ≤ k * v
  ≤-*k v = ≤-trans (≤-+ʳ v (suc b * v)) (≤-refl (k * v))

  guard-read-exact : ∀ g xs → Digits xs → Read g (value xs) (guard-read g xs)
  guard-read-exact g [] [] = fits z≤n
  guard-read-exact g (x ∷ xs) (x< ∷ dx) = step (guard-read-exact g xs dx)
    where
    v = value xs
    grows : limit g < v → limit g < x + k * v
    grows lt = ≤-trans lt (≤-trans (≤-*k v) (≤-+ˡ x (k * v)))
    step : ∀ {r} → Read g v r → Read g (x + k * v) (continue-read g x r)
    step (over lt) = over (grows lt)
    step {just v} (fits le) =
      decide (g <ᵇ v)
        (λ big → subst-read (if-true big)
          (over (≤-trans (s≤s (+-monoˡ (suc b) (≡-≤ (*-comm g k))))
            (≤-trans (≡-≤ (cong suc (+-comm (k * g) (suc b))))
              (≤-trans (≡-≤ (sym (*-suc k g)))
                (≤-trans (*-monoʳ k (<ᵇ-true g v big)) (≤-+ˡ x (k * v))))))))
        (λ small → subst-read (if-false small)
          (retarget-read (trans (+-comm (v * k) x) (cong (x +_) (*-comm v k)))
            (fits (≤-trans (+-monoˡ (k * v) (≤-pred′ x<))
              (≤-trans (+-monoʳ (suc b) (*-monoʳ k (<ᵇ-false g v small)))
                (≡-≤ (trans (+-comm (suc b) (k * g)) (cong (_+ suc b) (*-comm k g)))))))))
      where
      ≤-pred′ : ∀ {m n} → suc m ≤ suc n → m ≤ n
      ≤-pred′ (s≤s p) = p
      subst-read : ∀ {r s} → r ≡ s → Read g (x + k * v) s → Read g (x + k * v) r
      subst-read refl p = p
      retarget-read : ∀ {w w′} → w ≡ w′ → Read g w′ (just w′) → Read g w′ (just w)
      retarget-read refl p = p

  -- With the length check: a canonical value of more than 8 bytes is at
  -- least k^8, past the limit, so the check refuses nothing readable.
  to-int-exact : ∀ g xs → Canonical xs → Digits xs → limit g < pow 8 →
    Read g (value xs) (to-int g xs)
  to-int-exact g xs cx dx small =
    decide (8 <ᵇ length xs)
      (λ long → subst-read (if-true long)
        (over (≤-trans small (past-above 8 cx (<ᵇ-true 8 (length xs) long)))))
      (λ short → subst-read (if-false short) (guard-read-exact g xs dx))
    where
    subst-read : ∀ {r s} → r ≡ s → Read g (value xs) s → Read g (value xs) r
    subst-read refl p = p

  -- `of_word ~high ~low`: four bytes of each half, the low half least
  -- significant, then trim.
  infixr 5 _++ᵈ_
  _++ᵈ_ : List ℕ → List ℕ → List ℕ
  [] ++ᵈ ys = ys
  (x ∷ xs) ++ᵈ ys = x ∷ (xs ++ᵈ ys)

  value-++ : ∀ xs ys → value (xs ++ᵈ ys) ≡ value xs + pow (length xs) * value ys
  value-++ [] ys = sym (+-identityʳ (value ys))
  value-++ (x ∷ xs) ys =
    trans (cong (λ v → x + k * v) (value-++ xs ys))
      (trans (cong (x +_) (*-distribˡ-+ k (value xs) (pow (length xs) * value ys)))
        (trans (sym (+-assoc x (k * value xs) (k * (pow (length xs) * value ys))))
          (cong (value (x ∷ xs) +_) (sym (*-assoc k (pow (length xs)) (value ys))))))

  bytes-of-length : ∀ c n → length (bytes-of c n) ≡ c
  bytes-of-length zero n = refl
  bytes-of-length (suc c) n = cong suc (bytes-of-length c (high n))

  -- Two halves of c bytes each; `of_word` uses c = 4. The proofs are
  -- stated for a variable c: an instance at the literal 4 stops ag2o with
  -- an exhausted resource in this file (decision 1325).
  halves : ℕ → ℕ → ℕ → List ℕ
  halves c high′ low′ = trim (bytes-of c low′ ++ᵈ bytes-of c high′)

  halves-value : ∀ c high′ low′ → high′ < pow c → low′ < pow c →
    value (halves c high′ low′) ≡ low′ + pow c * high′
  halves-value c high′ low′ h< l< =
    trans (trim-value (bytes-of c low′ ++ᵈ bytes-of c high′))
      (trans (value-++ (bytes-of c low′) (bytes-of c high′))
        (trans (cong (λ a → a + pow (length (bytes-of c low′)) * value (bytes-of c high′))
                 (bytes-of-value c low′ l<))
          (trans (cong (λ n → low′ + pow n * value (bytes-of c high′)) (bytes-of-length c low′))
            (cong (λ v → low′ + pow c * v) (bytes-of-value c high′ h<)))))

  of-word : ℕ → ℕ → List ℕ
  of-word = halves 4


  -- `low_word`: the bytes at big-endian positions length - 8 .. - 5 and
  -- length - 4 .. - 1, each `byte (last - 3) lsl 24 lor … lor byte last`
  -- with 0 before the start. The shifted bytes do not overlap, so `lor` is
  -- their sum: the value of the four digits from the least significant.
  take : ℕ → List ℕ → List ℕ
  take zero xs = []
  take (suc n) [] = []
  take (suc n) (x ∷ xs) = x ∷ take n xs

  drop : ℕ → List ℕ → List ℕ
  drop zero xs = xs
  drop (suc n) [] = []
  drop (suc n) (x ∷ xs) = drop n xs

  halves-of : ℕ → List ℕ → ℕ × ℕ
  halves-of c xs = value (take c (drop c xs)) , value (take c xs)

  low-word : List ℕ → ℕ × ℕ
  low-word = halves-of 4

  value-take-drop : ∀ n xs → value xs ≡ value (take n xs) + pow n * value (drop n xs)
  value-take-drop zero xs = sym (+-identityʳ (value xs))
  value-take-drop (suc n) [] = sym (*-zeroʳ (pow (suc n)))
  value-take-drop (suc n) (x ∷ xs) =
    trans (cong (λ v → x + k * v) (value-take-drop n xs))
      (trans (cong (x +_) (*-distribˡ-+ k (value (take n xs)) (pow n * value (drop n xs))))
        (trans (sym (+-assoc x (k * value (take n xs)) (k * (pow n * value (drop n xs)))))
          (cong (value (take (suc n) (x ∷ xs)) +_) (sym (*-assoc k (pow n) (value (drop n xs)))))))

  drop-drop : ∀ m n xs → drop m (drop n xs) ≡ drop (n + m) xs
  drop-drop m zero xs = refl
  drop-drop zero (suc n) [] = refl
  drop-drop (suc m) (suc n) [] = refl
  drop-drop m (suc n) (x ∷ xs) = drop-drop m n xs

  -- The halves and the bytes above them recompose the value: with c = 4
  -- the result is the value modulo 2^64.
  halves-split : ∀ c xs → value xs ≡
    value (take c xs) + pow c * value (take c (drop c xs)) + pow (c + c) * value (drop (c + c) xs)
  halves-split c xs =
    trans (value-take-drop c xs)
      (trans (cong (λ v → value (take c xs) + pow c * v) (value-take-drop c (drop c xs)))
        (trans (cong (value (take c xs) +_)
            (trans (*-distribˡ-+ (pow c) (value (take c (drop c xs))) (pow c * value (drop c (drop c xs))))
              (cong (pow c * value (take c (drop c xs)) +_)
                (trans (sym (*-assoc (pow c) (pow c) (value (drop c (drop c xs)))))
                  (cong₂ _*_ (sym (pow-+ c c)) (cong value (drop-drop c c xs)))))))
          (sym (+-assoc (value (take c xs)) (pow c * value (take c (drop c xs))) (pow (c + c) * value (drop (c + c) xs))))))

  take-length : ∀ n xs → length (take n xs) ≤ n
  take-length zero xs = z≤n
  take-length (suc n) [] = z≤n
  take-length (suc n) (x ∷ xs) = s≤s (take-length n xs)

  take-digits : ∀ n {xs} → Digits xs → Digits (take n xs)
  take-digits zero dx = []
  take-digits (suc n) [] = []
  take-digits (suc n) (lt ∷ dx) = lt ∷ take-digits n dx

  drop-digits : ∀ n {xs} → Digits xs → Digits (drop n xs)
  drop-digits zero dx = dx
  drop-digits (suc n) [] = []
  drop-digits (suc n) (lt ∷ dx) = drop-digits n dx

  -- Each half is below k^c, 2^32 for c = 4.
  half-bound : ∀ c xs → Digits xs → value (take c xs) < pow c
  half-bound c xs dx = ≤-trans (value-below (take-digits c dx)) (pow-mono (take-length c xs))

  -- A split in any base is unique.
  unique-at : ∀ m {a c} p q → a < m → c < m → a + m * p ≡ c + m * q → (a ≡ c) × (p ≡ q)
  unique-at m {a} {c} zero zero a< c< eq =
    trans (sym (+-identityʳ a)) (trans (cong (a +_) (sym (*-zeroʳ m)))
      (trans eq (trans (cong (c +_) (*-zeroʳ m)) (+-identityʳ c)))) , refl
  unique-at m {a} {c} zero (suc q) a< c< eq = ⊥-elim (≤-<-absurd
    (≤-trans (≤-+ʳ m (m * q)) (≤-trans (≤-+ˡ c (m + m * q))
      (≡-≤ (sym (trans (sym (+-identityʳ a)) (trans (cong (a +_) (sym (*-zeroʳ m)))
        (trans eq (cong (c +_) (*-suc m q))))))))) a<)
  unique-at m {a} {c} (suc p) zero a< c< eq = ⊥-elim (≤-<-absurd
    (≤-trans (≤-+ʳ m (m * p)) (≤-trans (≤-+ˡ a (m + m * p))
      (≡-≤ (sym (trans (sym (+-identityʳ c)) (trans (cong (c +_) (sym (*-zeroʳ m)))
        (trans (sym eq) (cong (a +_) (*-suc m p))))))))) c<)
  unique-at m {a} {c} (suc p) (suc q) a< c< eq =
    lift (unique-at m p q a< c< (+-cancelˡ m
      (trans (sym (interchange a m (m * p)))
        (trans (cong (a +_) (sym (*-suc m p)))
          (trans eq (trans (cong (c +_) (*-suc m q)) (interchange c m (m * q))))))))
    where
    lift : (a ≡ c) × (p ≡ q) → (a ≡ c) × (suc p ≡ suc q)
    lift (equal , rest) = equal , cong suc rest

  trim-length : ∀ xs → length (trim xs) ≤ length xs
  trim-length [] = z≤n
  trim-length (x ∷ xs) = cons-length x (trim xs) (trim-length xs)
    where
    cons-length : ∀ d r → length r ≤ length xs → length (cons d r) ≤ suc (length xs)
    cons-length zero [] le = z≤n
    cons-length (suc d) [] le = s≤s z≤n
    cons-length zero (r ∷ rs) le = s≤s le
    cons-length (suc d) (r ∷ rs) le = s≤s le

  drop-past : ∀ n xs → length xs ≤ n → drop n xs ≡ []
  drop-past zero [] le = refl
  drop-past (suc n) [] le = refl
  drop-past (suc n) (x ∷ xs) (s≤s le) = drop-past n xs le

  length-++ᵈ : ∀ xs ys → length (xs ++ᵈ ys) ≡ length xs + length ys
  length-++ᵈ [] ys = refl
  length-++ᵈ (x ∷ xs) ys = cong suc (length-++ᵈ xs ys)

  -- `low_word (of_word ~high ~low)` returns the two halves.
  halves-round-trip : ∀ c high′ low′ → high′ < pow c → low′ < pow c →
    halves-of c (halves c high′ low′) ≡ (high′ , low′)
  halves-round-trip c high′ low′ h< l< = join (unique-at (pow c) hi high′ lo-bound l< equation)
    where
    w = halves c high′ low′
    dw : Digits w
    dw = trim-digits (digits-++ (bytes-of-digits c low′) (bytes-of-digits c high′))
      where
      digits-++ : ∀ {xs ys} → Digits xs → Digits ys → Digits (xs ++ᵈ ys)
      digits-++ [] dy = dy
      digits-++ (lt ∷ dx) dy = lt ∷ digits-++ dx dy
    lo = value (take c w)
    hi = value (take c (drop c w))
    lo-bound : lo < pow c
    lo-bound = half-bound c w dw
    short : drop (c + c) w ≡ []
    short = drop-past (c + c) w (≤-trans (trim-length _)
      (≡-≤ (trans (length-++ᵈ (bytes-of c low′) (bytes-of c high′))
        (cong₂ _+_ (bytes-of-length c low′) (bytes-of-length c high′)))))
    equation : lo + pow c * hi ≡ low′ + pow c * high′
    equation =
      trans (sym (trans (halves-split c w)
          (trans (cong (λ r → lo + pow c * hi + pow (c + c) * value r) short)
            (trans (cong (lo + pow c * hi +_) (*-zeroʳ (pow (c + c)))) (+-identityʳ (lo + pow c * hi))))))
        (halves-value c high′ low′ h< l<)
    join : (lo ≡ low′) × (hi ≡ high′) → halves-of c w ≡ (high′ , low′)
    join (l , h) = cong₂ _,_ h l

  ----------------------------------------------------------------------
  -- The canonical digits of a number, by repeated division

  -- `go` of `to_string`: stop at zero, otherwise keep the low digit and
  -- continue with the quotient. The fuel is the number itself.
  digits-of : ℕ → ℕ → List ℕ
  digits-of zero v = []
  digits-of (suc f) zero = []
  digits-of (suc f) (suc v) = low (suc v) ∷ digits-of f (high (suc v))

  double-≤ : ∀ h → h + h ≤ k * h
  double-≤ h = +-monoʳ h (≤-trans (≤-+ʳ h (b * h)) (≤-refl (suc b * h)))

  -- The carry of a positive number is smaller than it.
  high-smaller : ∀ v → high (suc v) ≤ v
  high-smaller v = halve (high (suc v))
    (≤-trans (double-≤ (high (suc v)))
      (≤-trans (≤-+ˡ (low (suc v)) (k * high (suc v))) (≡-≤ (sym (low-high (suc v))))))
    where
    halve : ∀ h → h + h ≤ suc v → h ≤ v
    halve zero p = z≤n
    halve (suc h) (s≤s p) = ≤-trans (≤-+ˡ h (suc h)) p

  digits-of-value : ∀ f v → v ≤ f → value (digits-of f v) ≡ v
  digits-of-value zero zero le = refl
  digits-of-value (suc f) zero le = refl
  digits-of-value (suc f) (suc v) (s≤s le) =
    trans (cong (λ r → low (suc v) + k * r)
      (digits-of-value f (high (suc v)) (≤-trans (high-smaller v) le)))
      (sym (low-high (suc v)))

  digits-of-digits : ∀ f v → Digits (digits-of f v)
  digits-of-digits zero v = []
  digits-of-digits (suc f) zero = []
  digits-of-digits (suc f) (suc v) = low-bound (suc v) ∷ digits-of-digits f (high (suc v))

  -- The digits are canonical: the most significant one is not zero.
  digits-of-canonical : ∀ f v → v ≤ f → Canonical (digits-of f v)
  digits-of-canonical zero zero le = nil
  digits-of-canonical (suc f) zero le = nil
  digits-of-canonical (suc f) (suc v) (s≤s le) =
    settle (high (suc v)) refl (≤-trans (high-smaller v) le)
    where
    subst-canonical : ∀ {xs ys} → xs ≡ ys → Canonical ys → Canonical xs
    subst-canonical refl c = c
    settle : ∀ h → high (suc v) ≡ h → h ≤ f →
      Canonical (low (suc v) ∷ digits-of f (high (suc v)))
    settle zero eq hf = subst-canonical (cong₂ _∷_ only (cong (digits-of f) eq′)) (top-of f)
      where
      eq′ : high (suc v) ≡ 0
      eq′ = eq
      only : low (suc v) ≡ suc v
      only = sym (trans (low-high (suc v))
        (trans (cong (λ h → low (suc v) + k * h) eq) (trans (cong (low (suc v) +_) (*-zeroʳ k)) (+-identityʳ (low (suc v))))))
      top-of : ∀ f → Canonical (suc v ∷ digits-of f 0)
      top-of zero = top v
      top-of (suc f) = top v
    settle (suc h) eq hf =
      subst-canonical (cong (λ r → low (suc v) ∷ digits-of f r) eq)
        (more-of f (suc h) hf (digits-of-canonical f (suc h) hf))
      where
      more-of : ∀ f n → suc h ≤ f → Canonical (digits-of f (suc h)) →
        Canonical (low (suc v) ∷ digits-of f (suc h))
      more-of (suc f′) n le′ c = more (low (suc v)) _ _ c

  -- The canonical digits are the unique canonical encoding of the value.
  digits-of-unique : ∀ xs → Canonical xs → Digits xs →
    digits-of (value xs) (value xs) ≡ xs
  digits-of-unique xs cx dx =
    canonical-unique (digits-of-canonical (value xs) (value xs) (≤-refl (value xs))) cx
      (digits-of-digits (value xs) (value xs)) dx
      (digits-of-value (value xs) (value xs) (≤-refl (value xs)))

------------------------------------------------------------------------
-- Bytes

-- natural.ml works in base 256 with max_bytes = 4096.
module Bytes = Base 254

bytes-value : ∀ ds → Bytes.value ds ≡ decode ds
bytes-value [] = refl
bytes-value (d ∷ ds) = cong (λ v → d + 256 * v) (bytes-value ds)

max-bytes : ℕ
max-bytes = 4096

-- 255 + 1 carries into a second byte, and with a one-byte bound it is
-- refused.
carry-into-byte : Bytes.add max-bytes (255 ∷ []) (1 ∷ []) ≡ just (0 ∷ 1 ∷ [])
carry-into-byte = refl

carry-past-bound : Bytes.add 1 (255 ∷ []) (1 ∷ []) ≡ nothing
carry-past-bound = refl

-- A product that carries into a second byte: 16 · 16 = 256. The digit
-- split counts up to its argument, so the examples stay small.
product-carries : Bytes.mul max-bytes (16 ∷ []) (16 ∷ []) ≡ just (0 ∷ 1 ∷ [])
product-carries = refl

-- 256 - 1 borrows across a byte; 5 - 9 saturates at zero.
borrow-across-byte : Bytes.sub (0 ∷ 1 ∷ []) (1 ∷ []) ≡ (255 ∷ [])
borrow-across-byte = refl

saturates : Bytes.sub (5 ∷ []) (9 ∷ []) ≡ []
saturates = refl

-- Division by zero is refused. Evaluated divisions are left to the
-- executable cases: the model's digit split counts up to its argument, and
-- every probe of the binary search splits a product of up to k² - 1.
divides-by-zero : Bytes.div-mod (7 ∷ []) [] ≡ nothing
divides-by-zero = refl

-- The constants of to_int, of_word and low_word on 64-bit hosts: the guard
-- max_int lsr 8, the limit it gives, which is max_int itself, below 2^64,
-- and the halves of 2^32.
max-int-guard : ℕ
max-int-guard = 18014398509481983

guard-limit : Bytes.limit max-int-guard ≡ 4611686018427387903
guard-limit = refl

limit-below-word : (Bytes.limit max-int-guard <ᵇ Bytes.pow 8) ≡ true
limit-below-word = refl

half-word : Bytes.pow 4 ≡ 4294967296
half-word = refl

-- So to_int reads exactly the canonical values up to max_int.
to-int-bytes : ∀ xs → Canonical xs → Bytes.Digits xs →
  Bytes.Read max-int-guard (Bytes.value xs) (Bytes.to-int max-int-guard xs)
to-int-bytes xs cx dx =
  Bytes.to-int-exact max-int-guard xs cx dx
    (Bytes.<ᵇ-true (Bytes.limit max-int-guard) (Bytes.pow 8) limit-below-word)

-- of_word ~high ~low writes both halves of 32 bits, and low_word reads them
-- back.
word-round-trip : ∀ high low → high < Bytes.pow 4 → low < Bytes.pow 4 →
  Bytes.low-word (Bytes.of-word high low) ≡ (high , low)
word-round-trip = Bytes.halves-round-trip 4

-- of_int reads back every n below 2^64, max_int included.
of-int-bytes : ∀ n → n < Bytes.pow 8 → Bytes.value (Bytes.of-int n) ≡ n
of-int-bytes = Bytes.of-int-value

------------------------------------------------------------------------
-- of_digits

-- `of_digits ~radix` over character codes. A digit is '0'..'9', 'A'..'F'
-- or 'a'..'f', and anything else counts as 16, which no radix admits. An
-- underscore directly after a digit is skipped, and the input must end
-- after a digit. Each digit takes `mul value radix` and then `add … digit`.
-- By `mul-published` and `add-published`, each refuses exactly when its
-- result reaches 2^(8 · max_bytes); `checked` stands for that limit L.
module Numerals where

  open import Agda.Builtin.Nat using (_==_)

  and : Bool → Bool → Bool
  and true b = b
  and false b = false

  within : ℕ → ℕ → ℕ → Bool
  within low high c = and (low <ᵇ suc c) (c <ᵇ suc high)

  digit-of : ℕ → ℕ
  digit-of c =
    if within 48 57 c then c ∸ 48
    else (if within 65 70 c then c ∸ 55
    else (if within 97 102 c then c ∸ 87 else 16))

  underscore : ℕ
  underscore = 95

  checked : ℕ → ℕ → Maybe ℕ
  checked L w = if w <ᵇ L then just w else nothing

  mutual
    -- The loop with the bound, as natural.ml runs it.
    loop : ℕ → ℕ → List ℕ → Bool → ℕ → Maybe ℕ
    loop r L [] after v = if after then just v else nothing
    loop r L (c ∷ cs) after v = skip-or-digit r L c cs v (and after (c == underscore))

    skip-or-digit : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool → Maybe ℕ
    skip-or-digit r L c cs v true = loop r L cs false v
    skip-or-digit r L c cs v false =
      if digit-of c <ᵇ r then scaled r L cs (digit-of c) (checked L (v * r)) else nothing

    scaled : ℕ → ℕ → List ℕ → ℕ → Maybe ℕ → Maybe ℕ
    scaled r L cs n nothing = nothing
    scaled r L cs n (just s) = added r L cs (checked L (s + n))

    added : ℕ → ℕ → List ℕ → Maybe ℕ → Maybe ℕ
    added r L cs nothing = nothing
    added r L cs (just w) = loop r L cs true w

  of-digits : ℕ → ℕ → List ℕ → Maybe ℕ
  of-digits r L cs =
    if r <ᵇ 2 then nothing else (if 16 <ᵇ r then nothing else loop r L cs false 0)

  mutual
    -- The same grammar and value with no bound.
    parse : ℕ → List ℕ → Bool → ℕ → Maybe ℕ
    parse r [] after v = if after then just v else nothing
    parse r (c ∷ cs) after v = parse-step r c cs v (and after (c == underscore))

    parse-step : ℕ → ℕ → List ℕ → ℕ → Bool → Maybe ℕ
    parse-step r c cs v true = parse r cs false v
    parse-step r c cs v false =
      if digit-of c <ᵇ r then parse r cs true (v * r + digit-of c) else nothing

  bound : ℕ → Maybe ℕ → Maybe ℕ
  bound L nothing = nothing
  bound L (just w) = checked L w

  -- The accumulator only grows, for a radix of at least one.
  ≤-*r : ∀ v r → 1 ≤ r → v ≤ v * r
  ≤-*r v (suc r) p = ≤-trans (≡-≤′ (sym (+-identityʳ v)))
    (≤-trans (+-monoʳ v z≤n) (≡-≤′ (sym (*-suc v r))))
    where
    ≡-≤′ : ∀ {m n} → m ≡ n → m ≤ n
    ≡-≤′ {m} refl = ≤-refl m

  data Grows (v : ℕ) : Maybe ℕ → Set where
    none : Grows v nothing
    some : ∀ {w} → v ≤ w → Grows v (just w)

  mutual
    parse-grows : ∀ r cs after v → 1 ≤ r → Grows v (parse r cs after v)
    parse-grows r [] true v p = some (≤-refl v)
    parse-grows r [] false v p = none
    parse-grows r (c ∷ cs) after v p =
      step-grows r c cs v p (and after (c == underscore))

    step-grows : ∀ r c cs v → 1 ≤ r → ∀ b → Grows v (parse-step r c cs v b)
    step-grows r c cs v p true = parse-grows r cs false v p
    step-grows r c cs v p false =
      decide (digit-of c <ᵇ r)
        (λ ok → subst-grows (if-true ok)
          (weaken (≤-trans (≤-*r v r p) (≤-+ʳ (v * r) (digit-of c)))
            (parse-grows r cs true (v * r + digit-of c) p)))
        (λ bad → subst-grows (if-false bad) none)
      where
      subst-grows : ∀ {m n} → m ≡ n → Grows v n → Grows v m
      subst-grows refl g = g
      weaken : ∀ {u m} → v ≤ u → Grows u m → Grows v m
      weaken le none = none
      weaken le (some p) = some (≤-trans le p)

  <ᵇ-true′ : ∀ m n → (m <ᵇ n) ≡ true → m < n
  <ᵇ-true′ zero (suc n) p = s≤s z≤n
  <ᵇ-true′ (suc m) (suc n) p = s≤s (<ᵇ-true′ m n p)

  <ᵇ-false′ : ∀ m n → (m <ᵇ n) ≡ false → n ≤ m
  <ᵇ-false′ m zero p = z≤n
  <ᵇ-false′ (suc m) (suc n) p = s≤s (<ᵇ-false′ m n p)

  ≤-<ᵇ′ : ∀ {m n} → n ≤ m → (m <ᵇ n) ≡ false
  ≤-<ᵇ′ {m} {zero} z≤n = refl
  ≤-<ᵇ′ (s≤s p) = ≤-<ᵇ′ p

  -- A result at or past the limit is refused.
  past-bound : ∀ L {u} m → L ≤ u → Grows u m → bound L m ≡ nothing
  past-bound L m le none = refl
  past-bound L (just w) le (some p) = if-false (≤-<ᵇ′ (≤-trans le p))

  -- The bound is exact: the bounded loop is the unbounded parse with its
  -- result checked against the limit. A refusal from mul or add happens
  -- exactly when the final value would reach the limit.
  mutual
    loop-exact : ∀ r L cs after v → 1 ≤ r → v < L →
      loop r L cs after v ≡ bound L (parse r cs after v)
    loop-exact r L [] true v p lt = sym (if-true (<ᵇ-true″ lt))
      where
      <ᵇ-true″ : ∀ {m n} → m < n → (m <ᵇ n) ≡ true
      <ᵇ-true″ {zero} {suc n} (s≤s le) = refl
      <ᵇ-true″ {suc m} {suc n} (s≤s le) = <ᵇ-true″ le
    loop-exact r L [] false v p lt = refl
    loop-exact r L (c ∷ cs) after v p lt =
      step-exact r L c cs v p lt (and after (c == underscore))

    step-exact : ∀ r L c cs v → 1 ≤ r → v < L → ∀ b →
      skip-or-digit r L c cs v b ≡ bound L (parse-step r c cs v b)
    step-exact r L c cs v p lt true = loop-exact r L cs false v p lt
    step-exact r L c cs v p lt false =
      decide (digit-of c <ᵇ r)
        (λ ok → trans (if-true ok) (trans (digit-exact ok) (cong (bound L) (sym (if-true ok)))))
        (λ bad → trans (if-false bad) (cong (bound L) (sym (if-false bad))))
      where
      n = digit-of c
      digit-exact : (n <ᵇ r) ≡ true →
        scaled r L cs n (checked L (v * r)) ≡ bound L (parse r cs true (v * r + n))
      digit-exact ok =
        decide (v * r <ᵇ L)
          (λ s< → trans (cong (scaled r L cs n) (if-true s<))
            (decide (v * r + n <ᵇ L)
              (λ w< → trans (cong (added r L cs) (if-true w<))
                (loop-exact r L cs true (v * r + n) p (<ᵇ-true′ _ _ w<)))
              (λ w≥ → trans (cong (added r L cs) (if-false w≥))
                (sym (past-bound L (parse r cs true (v * r + n)) (<ᵇ-false′ _ _ w≥)
                  (parse-grows r cs true (v * r + n) p))))))
          (λ s≥ → trans (cong (scaled r L cs n) (if-false s≥))
            (sym (past-bound L (parse r cs true (v * r + n))
              (≤-trans (<ᵇ-false′ _ _ s≥) (≤-+ʳ (v * r) n))
              (parse-grows r cs true (v * r + n) p))))

  -- The grammar: an empty input and a trailing underscore are refused, a
  -- leading or doubled underscore is not a digit in any radix up to 16,
  -- and an underscore between two digits does not change the value.
  empty-refused : ∀ r v → parse r [] false v ≡ nothing
  empty-refused r v = refl

  underscore-not-digit : ∀ r → r ≤ 16 → (digit-of underscore <ᵇ r) ≡ false
  underscore-not-digit r le = ≤-<ᵇ′ le

  leading-underscore : ∀ r cs v → r ≤ 16 → parse r (underscore ∷ cs) false v ≡ nothing
  leading-underscore r cs v le = if-false (underscore-not-digit r le)

  doubled-underscore : ∀ r cs v → r ≤ 16 →
    parse r (underscore ∷ underscore ∷ cs) true v ≡ nothing
  doubled-underscore r cs v le = if-false (underscore-not-digit r le)

  -- A digit reads the same after a digit or after a skipped underscore.
  digit-any-state : ∀ r c cs v → (c == underscore) ≡ false →
    parse r (c ∷ cs) true v ≡ parse r (c ∷ cs) false v
  digit-any-state r c cs v not-sep = cong (parse-step r c cs v) not-sep

  separator-neutral : ∀ r c cs v → (c == underscore) ≡ false →
    parse r (underscore ∷ c ∷ cs) true v ≡ parse r (c ∷ cs) true v
  separator-neutral r c cs v not-sep = sym (digit-any-state r c cs v not-sep)

  -- With the radix check: radixes outside 2 .. 16 are refused.
  radix-small : ∀ L cs → of-digits 1 L cs ≡ nothing
  radix-small L cs = refl

  radix-large : ∀ L cs → of-digits 17 L cs ≡ nothing
  radix-large L cs = refl

  -- "1_0" in radix 10 is ten; "f" in radix 16 is fifteen.
  ten : of-digits 10 1000 (49 ∷ 95 ∷ 48 ∷ []) ≡ just 10
  ten = refl

  fifteen : of-digits 16 1000 (102 ∷ []) ≡ just 15
  fifteen = refl

  -- The limit: 1000 in radix 10 is refused with a limit of 1000.
  at-limit : of-digits 10 1000 (49 ∷ 48 ∷ 48 ∷ 48 ∷ []) ≡ nothing
  at-limit = refl

------------------------------------------------------------------------
-- to_string

-- `to_string` divides by 10^9 until zero, which yields the canonical
-- base-10^9 digits, and prints the most significant chunk with
-- string_of_int and every other with %09d. Digits are listed from the
-- least significant: %09d of a chunk is its nine decimal digits, and
-- string_of_int of the top chunk is the same digits trimmed.
-- Both bases are parameters: the digit base k = 2 + d and the chunk base
-- 2 + c, with the hypothesis that a chunk holds nine digits. natural.ml
-- uses d = 8 and c = 999999998, which `chunk-is-billion` checks.
-- Instantiating either base at a literal makes ag2o unfold a product such
-- as `1000000000 * v` for a variable v one step at a time (decision 1333).
chunk-is-billion : Base.pow 8 9 ≡ suc (suc 999999998)
chunk-is-billion = refl

module ToString (d c : ℕ) (chunk-power : Base.pow d 9 ≡ suc (suc c)) where

  module Decimal = Base d
  module Chunks = Base c

  render : List ℕ → List ℕ
  render [] = 0 ∷ []
  render (d ∷ []) = trim (Decimal.bytes-of 9 d)
  render (d ∷ e ∷ es) = Decimal._++ᵈ_ (Decimal.bytes-of 9 d) (render (e ∷ es))

  to-string : ℕ → List ℕ
  to-string zero = 0 ∷ []
  to-string (suc v) = render (Chunks.digits-of (suc v) (suc v))

  render-value : ∀ d ds → Chunks.Digits (d ∷ ds) →
    Decimal.value (render (d ∷ ds)) ≡ Chunks.value (d ∷ ds)
  render-value d [] (d< Chunks.∷ Chunks.[]) =
    trans (Decimal.trim-value (Decimal.bytes-of 9 d))
      (trans (Decimal.bytes-of-value 9 d (≤-trans d< (Decimal.≡-≤ (sym chunk-power))))
        (sym (trans (cong (d +_) (*-zeroʳ Chunks.k)) (+-identityʳ d))))
  render-value d (e ∷ es) (d< Chunks.∷ de) =
    trans (Decimal.value-++ (Decimal.bytes-of 9 d) (render (e ∷ es)))
      (trans (cong₂ (λ a n → a + Decimal.pow n * Decimal.value (render (e ∷ es)))
          (Decimal.bytes-of-value 9 d (≤-trans d< (Decimal.≡-≤ (sym chunk-power))))
          (Decimal.bytes-of-length 9 d))
        (cong₂ (λ p v → d + p * v) chunk-power (render-value e es de)))

  render-digits : ∀ d ds → Decimal.Digits (render (d ∷ ds))
  render-digits d [] = Decimal.trim-digits (Decimal.bytes-of-digits 9 d)
  render-digits d (e ∷ es) = append (Decimal.bytes-of-digits 9 d) (render-digits e es)
    where
    append : ∀ {xs ys} → Decimal.Digits xs → Decimal.Digits ys → Decimal.Digits (Decimal._++ᵈ_ xs ys)
    append Decimal.[] dy = dy
    append (lt Decimal.∷ dx) dy = lt Decimal.∷ append dx dy

  -- A canonical list after any digits stays canonical.
  canonical-append : ∀ xs {y ys} → Canonical (y ∷ ys) → Canonical (Decimal._++ᵈ_ xs (y ∷ ys))
  canonical-append [] c = c
  canonical-append (x ∷ []) {y} {ys} c = more x y ys c
  canonical-append (x ∷ x′ ∷ xs) {y} {ys} c =
    more x x′ (Decimal._++ᵈ_ xs (y ∷ ys)) (canonical-append (x′ ∷ xs) c)

  data Shape (zs : List ℕ) : Set where
    cons-shape : ∀ y ys → zs ≡ y ∷ ys → Canonical (y ∷ ys) → Shape zs

  shape-of : ∀ zs → Canonical zs → 1 ≤ Decimal.value zs → Shape zs
  shape-of [] c ()
  shape-of (y ∷ ys) c p = cons-shape y ys refl c

  render-canonical : ∀ d ds → Canonical (d ∷ ds) → Chunks.Digits (d ∷ ds) →
    Canonical (render (d ∷ ds))
  render-canonical d [] c dd = trim-canonical (Decimal.bytes-of 9 d)
  render-canonical d (e ∷ es) (more d e es c) (d< Chunks.∷ de) =
    attach (shape-of (render (e ∷ es)) (render-canonical e es c de)
      (≤-trans (Chunks.positive c) (Decimal.≡-≤ (sym (render-value e es de)))))
    where
    attach : Shape (render (e ∷ es)) → Canonical (render (d ∷ e ∷ es))
    attach (cons-shape y ys eq c′) =
      subst-canonical (cong (Decimal._++ᵈ_ (Decimal.bytes-of 9 d)) eq)
        (canonical-append (Decimal.bytes-of 9 d) c′)
      where
      subst-canonical : ∀ {xs ys} → xs ≡ ys → Canonical ys → Canonical xs
      subst-canonical refl c = c

  -- So to_string prints exactly the decimal digits of the value without
  -- leading zeros: the unique canonical decimal encoding, or "0".
  to-string-zero : to-string 0 ≡ 0 ∷ []
  to-string-zero = refl

  chunks-of : ∀ v → Canonical (Chunks.digits-of (suc v) (suc v)) × Chunks.Digits (Chunks.digits-of (suc v) (suc v))
  chunks-of v =
    Chunks.digits-of-canonical (suc v) (suc v) (≤-refl (suc v)) ,
    Chunks.digits-of-digits (suc v) (suc v)

  to-string-value : ∀ v → Decimal.value (to-string (suc v)) ≡ suc v
  to-string-value v = at (Chunks.digits-of (suc v) (suc v)) refl
    where
    at : ∀ cs → Chunks.digits-of (suc v) (suc v) ≡ cs → Decimal.value (render cs) ≡ suc v
    at [] eq = ⊥-elim (absurd (trans (sym (Chunks.digits-of-value (suc v) (suc v) (≤-refl (suc v))))
      (cong Chunks.value eq)))
      where
      absurd : suc v ≡ 0 → ⊥
      absurd ()
    at (d ∷ ds) eq =
      trans (render-value d ds (subst-digits eq (Chunks.digits-of-digits (suc v) (suc v))))
        (trans (cong Chunks.value (sym eq)) (Chunks.digits-of-value (suc v) (suc v) (≤-refl (suc v))))
      where
      subst-digits : ∀ {xs ys} → xs ≡ ys → Chunks.Digits xs → Chunks.Digits ys
      subst-digits refl d = d

  to-string-canonical : ∀ v → Canonical (to-string (suc v)) × Decimal.Digits (to-string (suc v))
  to-string-canonical v = at (Chunks.digits-of (suc v) (suc v)) refl
    where
    at : ∀ cs → Chunks.digits-of (suc v) (suc v) ≡ cs →
      Canonical (render cs) × Decimal.Digits (render cs)
    at [] eq = ⊥-elim (absurd (trans (sym (Chunks.digits-of-value (suc v) (suc v) (≤-refl (suc v))))
      (cong Chunks.value eq)))
      where
      absurd : suc v ≡ 0 → ⊥
      absurd ()
    at (d ∷ ds) eq =
      render-canonical d ds (subst-c eq (Chunks.digits-of-canonical (suc v) (suc v) (≤-refl (suc v))))
        (subst-d eq (Chunks.digits-of-digits (suc v) (suc v))) ,
      render-digits d ds
      where
      subst-c : ∀ {xs ys} → xs ≡ ys → Canonical xs → Canonical ys
      subst-c refl c = c
      subst-d : ∀ {xs ys} → xs ≡ ys → Chunks.Digits xs → Chunks.Digits ys
      subst-d refl d = d

  to-string-unique : ∀ v xs → Canonical xs → Decimal.Digits xs →
    Decimal.value xs ≡ suc v → to-string (suc v) ≡ xs
  to-string-unique v xs cx dx eq = pick (to-string-canonical v)
    where
    pick : Canonical (to-string (suc v)) × Decimal.Digits (to-string (suc v)) → to-string (suc v) ≡ xs
    pick (c , d) = Decimal.canonical-unique c cx d dx (trans (to-string-value v) (sym eq))
