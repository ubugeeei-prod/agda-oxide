{-# OPTIONS --safe --without-K #-}

module natural_division where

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
  using ( trim; Canonical; nil; top; more; trim-canonical )
import natural_arithmetic

module Base (b : ℕ) where
  open natural_digits.Base b
    using ( k; value; Digits; low; high; trim-value; trim-digits; positive; ≡-≤
          ; canonical; <ᵇ-true; <ᵇ-false; []; _∷_ )
  open natural_arithmetic.Base b
    using ( row; row-digits; row-value; Order; order; Agrees; order-agrees; sub
          ; ∸-+; ∸-≤; <-≤; sub-value; sub-canonical; less; same; greater
          ; is-less; is-same; is-greater )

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
