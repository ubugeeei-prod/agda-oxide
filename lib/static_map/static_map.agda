{-# OPTIONS --safe --without-K #-}

module static_map where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Nat using (zero; suc; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Nat using (_+_) renaming (_-_ to _∸_)

open import static_map_placement public
  using ( Key; ⊥; Compare; verify; hit-implies-equal; hit-preserves-value
        ; placed-member-is-found; Code; Slots; address; _∨_; _∧_; equal-key
        ; cong; sym; trans; ⊥-elim; ==-sound; ==-refl; equal-key-refl
        ; equal-key-sound; Table; table; find; Placed; placed-found
        ; found-stored; _∈_; AllPlaced; update-code; write; update-other
        ; update-same; write-other; write-same; occupied; marked; fits; commit
        ; ∨-false-left; ∨-false-right; true≢false; not-proposed
        ; proposed-unmarked; marks-head; commit-holds; _⊎_; _++_; split-member
        ; nothing≢just; outside-vacant; place-group; place-single; Attempt
        ; attempt; choose; stamp; serial-fits; Agree; agree-stamp; serial-agrees
        ; _≤_; ≤-refl; ≤-step; ≡-≤; earlier; Stamped; fresh; stamp-stamped
        ; serial-stamped; lift; seek; serial-seek; serial-seek-agrees; same
        ; different; vacant; single; displaced; placed; here; there; left; right
        ; z≤n; s≤s )
open import static_map_words public
  using ( Word; bit; word-value; pow2; _<_; +-suc; +-zero; ≤-trans; +-mono
        ; doubled; word-below; land; ones; ∧-true; zeros; masked-below
        ; ones-value; fill; shift; lsr; above; above-below; fill-value
        ; above-empty; above-fill; lsr-above; ∸-∸; shifted-below; _⊕_; lxor; mix
        ; unmix; blank; cong₂; ⊕-assoc; ⊕-self; ⊕-false; lxor-assoc; lxor-self
        ; lxor-blank; blank-lxor; fill-lxor; shift-lxor; lsr-lxor; lsr-lsr
        ; shift-fill; lsr-fill; shift-blank; lsr-blank; lsr-width; split
        ; lsr-past; unmix-mix; mix-injective; []; _∷_ )

------------------------------------------------------------------------
-- Admission: the key limits and the duplicate scan of `build`

-- `build` refuses an input before placing anything: more than max_keys
-- keys, then, key by key in input order, a key longer than max_key_bytes
-- or one that would bring the total past max_total_bytes, and finally, over
-- the keys sorted by String.compare, a key equal to its predecessor. The
-- model reads keys through their lengths in input order and their
-- identities in sorted order. It does not model the sort itself.

open import Agda.Builtin.Nat using () renaming (_<_ to _<ᵇ_)

data Refusal : Set where
  too-many-keys key-too-long too-many-key-bytes : Refusal
  duplicate : Nat → Refusal

data Admitted : Set where
  admitted : Admitted
  refused : Refusal → Admitted

if_then_else_ : ∀ {A : Set} → Bool → A → A → A
if true then x else y = x
if false then x else y = y

if-true : ∀ {A : Set} {b} {x y : A} → b ≡ true → (if b then x else y) ≡ x
if-true refl = refl

if-false : ∀ {A : Set} {b} {x y : A} → b ≡ false → (if b then x else y) ≡ y
if-false refl = refl

decide : ∀ {A : Set} (b : Bool) → (b ≡ true → A) → (b ≡ false → A) → A
decide true t f = t refl
decide false t f = f refl

refused≢admitted : ∀ {r} → refused r ≡ admitted → ⊥
refused≢admitted ()

count-keys : List Nat → Nat
count-keys [] = zero
count-keys (_ ∷ xs) = suc (count-keys xs)

total : List Nat → Nat
total [] = zero
total (l ∷ ls) = l + total ls

-- The Bool comparison against the inductive order.
<ᵇ-false : ∀ m n → (m <ᵇ n) ≡ false → n ≤ m
<ᵇ-false m zero p = z≤n
<ᵇ-false zero (suc n) ()
<ᵇ-false (suc m) (suc n) p = s≤s (<ᵇ-false m n p)

≤-<ᵇ : ∀ {m n} → n ≤ m → (m <ᵇ n) ≡ false
≤-<ᵇ {m} {zero} z≤n = refl
≤-<ᵇ (s≤s p) = ≤-<ᵇ p

-- What remains below a limit: l fits in max - t exactly when t + l fits
-- in max, for t ≤ max.
remaining : ∀ {t max} l → t ≤ max → l ≤ max ∸ t → t + l ≤ max
remaining {zero} {max} l z≤n le = le
remaining {suc t} {suc max} l (s≤s tm) le = s≤s (remaining l tm le)

remaining⁻¹ : ∀ t {max} l → t + l ≤ max → l ≤ max ∸ t
remaining⁻¹ zero l le = le
remaining⁻¹ (suc t) {suc max} l (s≤s le) = remaining⁻¹ t l le

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

≤-+ : ∀ a b → a ≤ a + b
≤-+ zero b = z≤n
≤-+ (suc a) b = s≤s (≤-+ a b)

subst-≤ : ∀ {a b c} → a ≡ b → a ≤ c → b ≤ c
subst-≤ refl le = le

data All (P : Nat → Set) : List Nat → Set where
  [] : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

infixr 2 _×_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

module Admission (max-keys max-key-bytes max-total-bytes : Nat) where

  -- The length pass. [t] is the byte count so far. Comparing a length
  -- with what remains, max_total_bytes - t, keeps the running total within
  -- the limit before every comparison.
  lengths : Nat → List Nat → Admitted
  lengths t [] = admitted
  lengths t (l ∷ ls) =
    if max-key-bytes <ᵇ l then refused key-too-long
    else (if (max-total-bytes ∸ t) <ᵇ l then refused too-many-key-bytes
          else lengths (t + l) ls)

  Fits : Nat → Set
  Fits l = l ≤ max-key-bytes

  -- Every key within its limit and the total within its limit pass.
  lengths-admit : ∀ t ls → All Fits ls → t + total ls ≤ max-total-bytes →
    lengths t ls ≡ admitted
  lengths-admit t [] fits le = refl
  lengths-admit t (l ∷ ls) (fit ∷ rest) le =
    trans (if-false (≤-<ᵇ fit))
      (trans (if-false (≤-<ᵇ (remaining⁻¹ t l (≤-trans (≤-+ (t + l) (total ls)) le′))))
        (lengths-admit (t + l) ls rest le′))
    where
    le′ : (t + l) + total ls ≤ max-total-bytes
    le′ = subst-≤ (sym (+-assoc t l (total ls))) le

  -- And nothing else passes: an admitted input has every key within its
  -- limit and the total within its limit.
  lengths-sound : ∀ t ls → t ≤ max-total-bytes → lengths t ls ≡ admitted →
    All Fits ls × (t + total ls ≤ max-total-bytes)
  lengths-sound t [] tm p = [] , subst-≤ (sym (+-zero t)) tm
  lengths-sound t (l ∷ ls) tm p =
    decide (max-key-bytes <ᵇ l)
      (λ long → ⊥-elim (refused≢admitted (trans (sym (if-true long)) p)))
      λ short → decide ((max-total-bytes ∸ t) <ᵇ l)
        (λ over → ⊥-elim (refused≢admitted
          (trans (sym (trans (if-false short) (if-true over))) p)))
        λ within → step short within
          (lengths-sound (t + l) ls
            (remaining l tm (<ᵇ-false _ _ within))
            (trans (sym (trans (if-false short) (if-false within))) p))
    where
    step : (max-key-bytes <ᵇ l) ≡ false → ((max-total-bytes ∸ t) <ᵇ l) ≡ false →
      All Fits ls × ((t + l) + total ls ≤ max-total-bytes) →
      All Fits (l ∷ ls) × (t + total (l ∷ ls) ≤ max-total-bytes)
    step short within (fits , le) =
      (<ᵇ-false _ _ short ∷ fits) , subst-≤ (+-assoc t l (total ls)) le

  -- The scan after sorting: the first key equal to its predecessor.
  repeated : List Nat → Maybe Nat
  repeated [] = nothing
  repeated (x ∷ []) = nothing
  repeated (x ∷ y ∷ ys) = if y == x then just y else repeated (y ∷ ys)

  -- `build` checks the count, then the lengths, then duplicates.
  after-lengths : Admitted → Maybe Nat → Admitted
  after-lengths admitted nothing = admitted
  after-lengths admitted (just key) = refused (duplicate key)
  after-lengths (refused r) found = refused r

  admit : List Nat → List Nat → Admitted
  admit ls sorted =
    if max-keys <ᵇ count-keys ls then refused too-many-keys
    else after-lengths (lengths 0 ls) (repeated sorted)

  -- Sorted keys, keys that are pairwise distinct, and a key that occurs at
  -- least twice.
  data Sorted : List Nat → Set where
    none : Sorted []
    one : ∀ x → Sorted (x ∷ [])
    more : ∀ {x y ys} → x ≤ y → Sorted (y ∷ ys) → Sorted (x ∷ y ∷ ys)

  data Strict : List Nat → Set where
    none : Strict []
    one : ∀ x → Strict (x ∷ [])
    more : ∀ {x y ys} → x < y → Strict (y ∷ ys) → Strict (x ∷ y ∷ ys)

  data Fresh (x : Nat) : List Nat → Set where
    [] : Fresh x []
    _∷_ : ∀ {y ys} → (x ≡ y → ⊥) → Fresh x ys → Fresh x (y ∷ ys)

  data Distinct : List Nat → Set where
    [] : Distinct []
    _∷_ : ∀ {x xs} → Fresh x xs → Distinct xs → Distinct (x ∷ xs)

  data _∈ⁿ_ (k : Nat) : List Nat → Set where
    here : ∀ {xs} → k ∈ⁿ (k ∷ xs)
    there : ∀ {x xs} → k ∈ⁿ xs → k ∈ⁿ (x ∷ xs)

  data Twice (k : Nat) : List Nat → Set where
    here : ∀ {xs} → k ∈ⁿ xs → Twice k (k ∷ xs)
    there : ∀ {x xs} → Twice k xs → Twice k (x ∷ xs)

  -- A reported duplicate occurs at least twice, sorted or not.
  repeated-sound : ∀ xs {k} → repeated xs ≡ just k → Twice k xs
  repeated-sound [] ()
  repeated-sound (x ∷ []) ()
  repeated-sound (x ∷ y ∷ ys) p =
    decide (y == x)
      (λ same → adjacent (==-sound y x same)
        (trans (sym (if-true same)) p))
      λ differ → there (repeated-sound (y ∷ ys)
        (trans (sym (if-false differ)) p))
    where
    adjacent : ∀ {k} → y ≡ x → just y ≡ just k → Twice k (x ∷ y ∷ ys)
    adjacent refl refl = here here

  fresh-absent : ∀ {k xs} → Fresh k xs → k ∈ⁿ xs → ⊥
  fresh-absent (differ ∷ rest) here = differ refl
  fresh-absent (differ ∷ rest) (there p) = fresh-absent rest p

  twice-not-distinct : ∀ {k xs} → Twice k xs → Distinct xs → ⊥
  twice-not-distinct (here p) (fresh ∷ rest) = fresh-absent fresh p
  twice-not-distinct (there p) (fresh ∷ rest) = twice-not-distinct p rest

  -- So distinct keys never report a duplicate.
  distinct-unrepeated : ∀ xs → Distinct xs → repeated xs ≡ nothing
  distinct-unrepeated xs d = settle (repeated xs) refl
    where
    settle : (m : Maybe Nat) → repeated xs ≡ m → m ≡ nothing
    settle nothing p = refl
    settle (just k) p = ⊥-elim (twice-not-distinct (repeated-sound xs p) d)

  -- On sorted keys the adjacent scan is complete: when it reports nothing,
  -- the keys increase strictly and so are distinct.
  ≤-differ : ∀ {x y} → x ≤ y → (y == x) ≡ false → x < y
  ≤-differ {zero} {zero} z≤n ()
  ≤-differ {zero} {suc y} z≤n p = s≤s z≤n
  ≤-differ (s≤s le) p = s≤s (≤-differ le p)

  increasing : ∀ xs → Sorted xs → repeated xs ≡ nothing → Strict xs
  increasing [] none p = none
  increasing (x ∷ []) (one x) p = one x
  increasing (x ∷ y ∷ ys) (more le sorted) p =
    decide (y == x)
      (λ same → ⊥-elim (nothing≢just (trans (sym p) (if-true same))))
      λ differ → more (≤-differ le differ)
        (increasing (y ∷ ys) sorted (trans (sym (if-false differ)) p))

  <-irrefl : ∀ {x y} → x < y → x ≡ y → ⊥
  <-irrefl {suc x} (s≤s lt) refl = <-irrefl lt refl

  -- Below every later key, so different from each.
  below-fresh : ∀ {x y ys} → x < y → Strict (y ∷ ys) → Fresh x (y ∷ ys)
  below-fresh {x} {y} {[]} lt (one y) = (<-irrefl lt) ∷ []
  below-fresh {x} {y} {z ∷ zs} lt (more yz rest) =
    (<-irrefl lt) ∷ below-fresh (≤-trans lt (≤-step′ yz)) rest
    where
    ≤-step′ : ∀ {m n} → m < n → m ≤ n
    ≤-step′ (s≤s z≤n) = z≤n
    ≤-step′ (s≤s (s≤s le)) = s≤s (≤-step′ (s≤s le))

  strict-distinct : ∀ xs → Strict xs → Distinct xs
  strict-distinct [] none = []
  strict-distinct (x ∷ []) (one x) = [] ∷ []
  strict-distinct (x ∷ y ∷ ys) (more lt rest) =
    below-fresh lt rest ∷ strict-distinct (y ∷ ys) rest

  sorted-unrepeated : ∀ xs → Sorted xs → repeated xs ≡ nothing → Distinct xs
  sorted-unrepeated xs sorted p = strict-distinct xs (increasing xs sorted p)

  -- `build` admits exactly the inputs within all three limits whose sorted
  -- keys are distinct.
  Within : List Nat → List Nat → Set
  Within ls sorted =
    (count-keys ls ≤ max-keys) × (All Fits ls ×
      ((total ls ≤ max-total-bytes) × Distinct sorted))

  admit-complete : ∀ ls sorted → Within ls sorted → admit ls sorted ≡ admitted
  admit-complete ls sorted (few , (fits , (small , distinct))) =
    trans (if-false (≤-<ᵇ few))
      (trans (cong (λ a → after-lengths a (repeated sorted))
                (lengths-admit 0 ls fits small))
        (cong (after-lengths admitted) (distinct-unrepeated sorted distinct)))

  admit-sound : ∀ ls sorted → Sorted sorted → admit ls sorted ≡ admitted →
    Within ls sorted
  admit-sound ls sorted ordered p =
    decide (max-keys <ᵇ count-keys ls)
      (λ many → ⊥-elim (refused≢admitted (trans (sym (if-true many)) p)))
      λ few → passed few (lengths 0 ls) refl (repeated sorted) refl
        (trans (sym (if-false few)) p)
    where
    passed : (max-keys <ᵇ count-keys ls) ≡ false →
      (a : Admitted) → lengths 0 ls ≡ a → (m : Maybe Nat) → repeated sorted ≡ m →
      after-lengths (lengths 0 ls) (repeated sorted) ≡ admitted → Within ls sorted
    passed few admitted la nothing rm q =
      pack (lengths-sound 0 ls z≤n la)
      where
      pack : All Fits ls × (0 + total ls ≤ max-total-bytes) → Within ls sorted
      pack (fits , small) =
        <ᵇ-false _ _ few , (fits , (small , sorted-unrepeated sorted ordered rm))
    passed few admitted la (just k) rm q
      rewrite la | rm = ⊥-elim (refused≢admitted q)
    passed few (refused r) la m rm q
      rewrite la = ⊥-elim (refused≢admitted q)

  -- `build` sorts a copy with Array.sort and String.compare, whose contract
  -- is a sorted permutation of its input. Distinctness does not depend on
  -- the order, so the adjacent scan over any sorted permutation reports a
  -- duplicate exactly when the input has one.
  data Perm : List Nat → List Nat → Set where
    stop : Perm [] []
    skip : ∀ x {xs ys} → Perm xs ys → Perm (x ∷ xs) (x ∷ ys)
    swap : ∀ x y {xs ys} → Perm xs ys → Perm (x ∷ y ∷ xs) (y ∷ x ∷ ys)
    chain : ∀ {xs ys zs} → Perm xs ys → Perm ys zs → Perm xs zs

  perm-sym : ∀ {xs ys} → Perm xs ys → Perm ys xs
  perm-sym stop = stop
  perm-sym (skip x p) = skip x (perm-sym p)
  perm-sym (swap x y p) = swap y x (perm-sym p)
  perm-sym (chain p q) = chain (perm-sym q) (perm-sym p)

  bump : Bool → Nat → Nat
  bump true n = suc n
  bump false n = n

  occurrences : Nat → List Nat → Nat
  occurrences k [] = zero
  occurrences k (x ∷ xs) = bump (x == k) (occurrences k xs)

  bump-commute : ∀ a c n → bump a (bump c n) ≡ bump c (bump a n)
  bump-commute true true n = refl
  bump-commute true false n = refl
  bump-commute false true n = refl
  bump-commute false false n = refl

  occurrences-perm : ∀ k {xs ys} → Perm xs ys → occurrences k xs ≡ occurrences k ys
  occurrences-perm k stop = refl
  occurrences-perm k (skip x p) = cong (bump (x == k)) (occurrences-perm k p)
  occurrences-perm k (swap x y {xs} {ys} p) =
    trans (bump-commute (x == k) (y == k) (occurrences k xs))
      (cong (λ n → bump (y == k) (bump (x == k) n)) (occurrences-perm k p))
  occurrences-perm k (chain p q) = trans (occurrences-perm k p) (occurrences-perm k q)

  -- Distinct keys occur at most once each, and conversely.
  fresh-none : ∀ {x xs} → Fresh x xs → occurrences x xs ≡ zero
  fresh-none [] = refl
  fresh-none {x} {y ∷ ys} (differ ∷ rest) =
    decide (y == x)
      (λ same → ⊥-elim (differ (sym (==-sound y x same))))
      (λ other → trans (cong (λ b → bump b (occurrences x ys)) other) (fresh-none rest))

  none-fresh : ∀ x xs → occurrences x xs ≡ zero → Fresh x xs
  none-fresh x [] p = []
  none-fresh x (y ∷ ys) p =
    decide (y == x)
      (λ same → ⊥-elim (zero≢suc (trans (sym p) (cong (λ b → bump b (occurrences x ys)) same))))
      (λ other → (λ eq → true≢false (trans (sym (eq-true eq)) other))
        ∷ none-fresh x ys (trans (sym (cong (λ b → bump b (occurrences x ys)) other)) p))
    where
    zero≢suc : ∀ {n} → zero ≡ suc n → ⊥
    zero≢suc ()
    eq-true : x ≡ y → (y == x) ≡ true
    eq-true refl = ==-refl x

  AtMostOnce : List Nat → Set
  AtMostOnce xs = ∀ k → occurrences k xs ≤ 1

  distinct-once : ∀ {xs} → Distinct xs → AtMostOnce xs
  distinct-once [] k = z≤n
  distinct-once {x ∷ xs} (fresh ∷ rest) k =
    decide (x == k)
      (λ same → subst-≤′ (cong (λ b → bump b (occurrences k xs)) same)
        (s≤s (≤-trans (≡-≤′ (trans (cong (λ m → occurrences m xs) (sym (==-sound x k same))) (fresh-none fresh))) z≤n)))
      (λ other → subst-≤′ (cong (λ b → bump b (occurrences k xs)) other) (distinct-once rest k))
    where
    subst-≤′ : ∀ {m n o} → m ≡ n → n ≤ o → m ≤ o
    subst-≤′ refl p = p
    ≡-≤′ : ∀ {m n} → m ≡ n → m ≤ n
    ≡-≤′ {m} refl = ≤-refl m

  once-distinct : ∀ xs → AtMostOnce xs → Distinct xs
  once-distinct [] once = []
  once-distinct (x ∷ xs) once =
    none-fresh x xs (squeeze (≤-trans (≡-≤′ (sym (cong (λ b → bump b (occurrences x xs)) (==-refl x))))
        (once x)))
      ∷ once-distinct xs (λ k → ≤-trans (grows (x == k) (occurrences k xs)) (once k))
    where
    ≡-≤′ : ∀ {m n} → m ≡ n → m ≤ n
    ≡-≤′ {m} refl = ≤-refl m
    grows : ∀ b n → n ≤ bump b n
    grows true n = ≤-step (≤-refl n)
    grows false n = ≤-refl n
    squeeze : ∀ {n} → suc n ≤ 1 → n ≡ zero
    squeeze (s≤s z≤n) = refl

  distinct-perm : ∀ {xs ys} → Perm xs ys → Distinct xs → Distinct ys
  distinct-perm {xs} {ys} p d =
    once-distinct ys (λ k → ≤-trans (≡-≤′ (sym (occurrences-perm k p))) (distinct-once d k))
    where
    ≡-≤′ : ∀ {m n} → m ≡ n → m ≤ n
    ≡-≤′ {m} refl = ≤-refl m

  -- So `build` admits exactly the inputs within the limits whose keys are
  -- distinct, whatever their order: the sort only lets the scan see
  -- duplicates side by side.
  admit-input-complete : ∀ ls input sorted → Perm input sorted →
    (count-keys ls ≤ max-keys) → All Fits ls → total ls ≤ max-total-bytes →
    Distinct input → admit ls sorted ≡ admitted
  admit-input-complete ls input sorted p few fits small d =
    admit-complete ls sorted (few , (fits , (small , distinct-perm p d)))

  admit-input-sound : ∀ ls input sorted → Perm input sorted → Sorted sorted →
    admit ls sorted ≡ admitted → Distinct input
  admit-input-sound ls input sorted p ordered ok = from (admit-sound ls sorted ordered ok)
    where
    from : Within ls sorted → Distinct input
    from (few , (fits , (small , d))) = distinct-perm (perm-sym p) d

-- The documented limits: 4,096 bytes per key and 1 MiB in total. 256 keys
-- of 4,096 bytes fill the total exactly; one more byte is refused.
module Documented = Admission 32768 4096 1048576

replicate-n : Nat → Nat → List Nat
replicate-n zero x = []
replicate-n (suc n) x = x ∷ replicate-n n x

_++ⁿ_ : List Nat → List Nat → List Nat
[] ++ⁿ ys = ys
(x ∷ xs) ++ⁿ ys = x ∷ (xs ++ⁿ ys)

longest-key : Documented.lengths 0 (4096 ∷ []) ≡ admitted
longest-key = refl

key-past-limit : Documented.lengths 0 (4097 ∷ []) ≡ refused key-too-long
key-past-limit = refl

full-total : Documented.lengths 0 (replicate-n 256 4096) ≡ admitted
full-total = refl

past-total : Documented.lengths 0 (replicate-n 256 4096 ++ⁿ (1 ∷ [])) ≡
  refused too-many-key-bytes
past-total = refl

------------------------------------------------------------------------
-- The placement-probe budget

-- `layout` keeps one counter, [probes], for the whole build. `fits` checks
-- `!probes = 0` and raises Search_exhausted before each slot test, then
-- decrements it. Every seed and every displacement share the counter. The
-- model writes the search once, as a program of slot tests, and gives it
-- two meanings: `run`, which threads the counter as `layout` does, and
-- `cost`, which counts the tests with no limit. Slot-test outcomes are
-- taken as given; the hash functions and the slot state are not modelled.
module Probes where

  data Probe (A : Set) : Set where
    done : A → Nat → Probe A
    exhausted : Probe A

  data Prog : Set → Set₁ where
    ret : ∀ {A} → A → Prog A
    -- One slot test, charged before it is made.
    probe : ∀ {A} → Prog A → Prog A
    bind : ∀ {A B} → Prog B → (B → Prog A) → Prog A

  mutual
    run : ∀ {A} → Prog A → Nat → Probe A
    run (ret a) p = done a p
    run (probe m) zero = exhausted
    run (probe m) (suc p) = run m p
    run (bind m k) p = continue (run m p) k

    continue : ∀ {A B} → Probe B → (B → Prog A) → Probe A
    continue (done b q) k = run (k b) q
    continue exhausted k = exhausted

  value : ∀ {A} → Prog A → A
  value (ret a) = a
  value (probe m) = value m
  value (bind m k) = value (k (value m))

  cost : ∀ {A} → Prog A → Nat
  cost (ret a) = zero
  cost (probe m) = suc (cost m)
  cost (bind m k) = cost m + cost (k (value m))

  -- The answer of a budget of p for a search that needs c tests.
  charge : ∀ {A} → Nat → Nat → A → Probe A
  charge c p a = if p <ᵇ c then exhausted else done a (p ∸ c)

  continue-charge : ∀ {A B} c₁ c₂ p (b : B) (a : A) (k : B → Prog A) →
    (∀ q → run (k b) q ≡ charge c₂ q a) →
    continue (charge c₁ p b) k ≡ charge (c₁ + c₂) p a
  continue-charge zero c₂ p b a k rest = rest p
  continue-charge (suc c₁) c₂ zero b a k rest = refl
  continue-charge (suc c₁) c₂ (suc p) b a k rest =
    continue-charge c₁ c₂ p b a k rest

  -- The budget is exact: with p probes the search returns the unbounded
  -- result and p - c probes left when it needs c ≤ p tests, and stops with
  -- Search_exhausted exactly when it needs more.
  run-exact : ∀ {A} (m : Prog A) p → run m p ≡ charge (cost m) p (value m)
  run-exact (ret a) p = refl
  run-exact (probe m) zero = refl
  run-exact (probe m) (suc p) = run-exact m p
  run-exact (bind m k) p =
    trans (cong (λ r → continue r k) (run-exact m p))
      (continue-charge (cost m) (cost (k (value m))) p (value m)
        (value (k (value m))) k (run-exact (k (value m))))

  within-budget : ∀ {A} (m : Prog A) p → (p <ᵇ cost m) ≡ false →
    run m p ≡ done (value m) (p ∸ cost m)
  within-budget m p fits = trans (run-exact m p) (if-false fits)

  past-budget : ∀ {A} (m : Prog A) p → (p <ᵇ cost m) ≡ true →
    run m p ≡ exhausted
  past-budget m p over = trans (run-exact m p) (if-true over)

  -- `fits` for one displacement: one test per key of the bucket, in link
  -- order, stopping at the first slot that is taken or proposed. A test
  -- outcome `true` means the slot is free.
  try-displacement : List Bool → Prog Bool
  try-displacement [] = ret true
  try-displacement (true ∷ rest) = probe (try-displacement rest)
  try-displacement (false ∷ rest) = probe (ret false)

  -- `seek` tries displacements 0, 1, … in order up to displacement_limit;
  -- running out raises Retry, here [nothing].
  mutual
    seek-displacement : Nat → List (List Bool) → Prog (Maybe Nat)
    seek-displacement d [] = ret nothing
    seek-displacement d (tests ∷ later) =
      bind (try-displacement tests) (found d later)

    found : Nat → List (List Bool) → Bool → Prog (Maybe Nat)
    found d later true = ret (just d)
    found d later false = seek-displacement (suc d) later

  -- A bucket of one key takes the next empty slot without a slot test.
  data Bucket : Set where
    single : Bucket
    group : List (List Bool) → Bucket

  -- `place`: the buckets in order; a Retry abandons the seed.
  mutual
    place : List Bucket → Prog Bool
    place [] = ret true
    place (single ∷ buckets) = place buckets
    place (group attempts ∷ buckets) =
      bind (seek-displacement 0 attempts) (after-bucket buckets)

    after-bucket : List Bucket → Maybe Nat → Prog Bool
    after-bucket buckets (just d) = place buckets
    after-bucket buckets nothing = ret false

  -- `try_seed`: the seeds in order, up to seed_limit; running out is
  -- Search_exhausted, here [false].
  mutual
    try-seeds : List (List Bucket) → Prog Bool
    try-seeds [] = ret false
    try-seeds (buckets ∷ seeds) = bind (place buckets) (after-seed seeds)

    after-seed : List (List Bucket) → Bool → Prog Bool
    after-seed seeds true = ret true
    after-seed seeds false = try-seeds seeds

  -- So a build succeeds exactly when the seeds yield a placement within
  -- the probe budget, and every refusal is Search_exhausted: from the
  -- counter, or from running out of seeds.
  data Outcome : Set where
    placed : Outcome
    search-exhausted : Outcome

  build : Nat → List (List Bucket) → Outcome
  build max-probes seeds = outcome (run (try-seeds seeds) max-probes)
    where
    outcome : Probe Bool → Outcome
    outcome (done true remaining) = placed
    outcome (done false remaining) = search-exhausted
    outcome exhausted = search-exhausted

  build-placed : ∀ max-probes seeds →
    (max-probes <ᵇ cost (try-seeds seeds)) ≡ false →
    value (try-seeds seeds) ≡ true → build max-probes seeds ≡ placed
  build-placed max-probes seeds fits found
    rewrite within-budget (try-seeds seeds) max-probes fits | found = refl

  build-over-budget : ∀ max-probes seeds →
    (max-probes <ᵇ cost (try-seeds seeds)) ≡ true →
    build max-probes seeds ≡ search-exhausted
  build-over-budget max-probes seeds over
    rewrite past-budget (try-seeds seeds) max-probes over = refl

  -- Buckets of one key need no slot test, so a budget of zero places them,
  -- as the native case with max_probes 0 checks.
  singles : Nat → List Bucket
  singles zero = []
  singles (suc n) = single ∷ singles n

  singles-free : ∀ n → cost (place (singles n)) ≡ zero
  singles-free zero = refl
  singles-free (suc n) = singles-free n

  singles-fit : ∀ n → value (place (singles n)) ≡ true
  singles-fit zero = refl
  singles-fit (suc n) = singles-fit n

  singles-placed : ∀ n → build 0 (singles n ∷ []) ≡ placed
  singles-placed n = build-placed 0 (singles n ∷ [])
    (cong (λ c → 0 <ᵇ c)
      (trans (cong (λ c → c + cost (after-seed [] (value (place (singles n)))))
                (singles-free n))
        (cong (λ v → cost (after-seed [] v)) (singles-fit n))))
    (cong (λ v → value (after-seed [] v)) (singles-fit n))
