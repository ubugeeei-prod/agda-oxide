{-# OPTIONS --safe --without-K #-}

module natural_words where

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
  using ( cons; trim; Canonical; nil; top; more; trim-canonical )
import natural_arithmetic

module Base (b : ℕ) where
  open natural_digits.Base b
    using ( k; value; Digits; ≤-+ˡ; interchange; split; low; high; low-bound
          ; low-high; trim-value; trim-digits; positive; canonical-unique; pow
          ; ≡-≤; value-below; pow-mono; past-above; canonical; <ᵇ-true; <ᵇ-false
          ; []; _∷_ )
  open natural_arithmetic.Base b
    using ( pow-+ )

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
