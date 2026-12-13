{-# OPTIONS --safe --without-K #-}

module intern where

open import Agda.Builtin.Nat using (zero; suc; _+_; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A store gives each spelling (a sequence of bytes) one identity. The model
-- keeps the entries in a list, newest first, and numbers them densely.

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

infix 4 _≤_ _<_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

<-irrefl : ∀ {n} → n < n → ⊥
<-irrefl (s≤s p) = <-irrefl p

------------------------------------------------------------------------
-- Spellings are compared exactly

infixr 6 _∧_

_∧_ : Bool → Bool → Bool
true ∧ b = b
false ∧ b = false

infix 4 _≟_

_≟_ : List ℕ → List ℕ → Bool
[] ≟ [] = true
[] ≟ (_ ∷ _) = false
(_ ∷ _) ≟ [] = false
(x ∷ xs) ≟ (y ∷ ys) = (x == y) ∧ (xs ≟ ys)

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero zero p = refl
==-sound (suc m) (suc n) p rewrite ==-sound m n p = refl

-- A spelling always matches itself, so a stored spelling is found again.
≟-refl : ∀ xs → (xs ≟ xs) ≡ true
≟-refl [] = refl
≟-refl (x ∷ xs) rewrite ==-refl x = ≟-refl xs

-- A match means the same length and the same bytes: no two different
-- spellings are ever confused, whatever their hashes.
≟-sound : ∀ xs ys → (xs ≟ ys) ≡ true → xs ≡ ys
≟-sound [] [] p = refl
≟-sound (x ∷ xs) (y ∷ ys) p with x == y in same
... | true rewrite ==-sound x y same | ≟-sound xs ys p = refl

-- Comparing cached hashes first only skips entries that cannot match.
hash-filter : ∀ (hash : List ℕ → ℕ) xs ys →
  ((hash xs == hash ys) ∧ (xs ≟ ys)) ≡ (xs ≟ ys)
hash-filter hash xs ys with xs ≟ ys in same
... | true rewrite ≟-sound xs ys same | ==-refl (hash ys) = refl
... | false with hash xs == hash ys
...   | true = refl
...   | false = refl

------------------------------------------------------------------------
-- Lookup and insertion

data Entry : Set where
  entry : (identity : ℕ) (spelling : List ℕ) → Entry

size : List Entry → ℕ
size [] = zero
size (_ ∷ es) = suc (size es)

lookup : List ℕ → List Entry → Maybe ℕ
lookup bs [] = nothing
lookup bs (entry i s ∷ es) with bs ≟ s
... | true = just i
... | false = lookup bs es

record Interned : Set where
  constructor interned
  field
    identity : ℕ
    entries : List Entry

open Interned using (identity; entries)

-- A hit returns the existing identity and the same store. A miss numbers the
-- new entry with the current count.
intern : List ℕ → List Entry → Interned
intern bs es with lookup bs es
... | just i = interned i es
... | nothing = interned (size es) (entry (size es) bs ∷ es)

-- Interning is canonical: the returned identity is the one later lookups and
-- later interns of the same spelling find.
intern-found : ∀ bs es →
  lookup bs (entries (intern bs es)) ≡ just (identity (intern bs es))
intern-found bs es with lookup bs es in found
... | just i = found
... | nothing rewrite ≟-refl bs = refl

-- A hit changes nothing, so it needs no entry or byte budget.
intern-hit : ∀ bs es i → lookup bs es ≡ just i → intern bs es ≡ interned i es
intern-hit bs es i found rewrite found = refl

hit≢miss : ∀ {m : Maybe ℕ} {i} → m ≡ just i → m ≡ nothing → ⊥
hit≢miss refl ()

insert-stable : ∀ bs cs es i j → lookup bs es ≡ nothing →
  lookup cs es ≡ just i → lookup cs (entry j bs ∷ es) ≡ just i
insert-stable bs cs es i j miss found with cs ≟ bs in same
... | false = found
... | true with ≟-sound cs bs same
...   | refl = ⊥-elim (hit≢miss found miss)

-- Interning any spelling never changes the identity of a published one.
intern-stable : ∀ bs cs es i →
  lookup cs es ≡ just i → lookup cs (entries (intern bs es)) ≡ just i
intern-stable bs cs es i found with lookup bs es in miss
... | just _ = found
... | nothing = insert-stable bs cs es i (size es) miss found

------------------------------------------------------------------------
-- Dense identities

-- Stores built by `intern` number their entries 0, 1, 2, … in insertion order.
data Dense : List Entry → Set where
  empty : Dense []
  insert : ∀ {es} s → Dense es → Dense (entry (size es) s ∷ es)

intern-dense : ∀ bs es → Dense es → Dense (entries (intern bs es))
intern-dense bs es d with lookup bs es
... | just _ = d
... | nothing = insert bs d

-- Every identity is below the count, so it indexes a table of that size.
lookup-bounded : ∀ bs {es} i → Dense es → lookup bs es ≡ just i → i < size es
lookup-bounded bs i (insert {es} s d) found with bs ≟ s
lookup-bounded bs .(size es) (insert {es} s d) refl | true = ≤-refl (suc (size es))
lookup-bounded bs i (insert {es} s d) found | false =
  ≤-step (lookup-bounded bs i d found)

-- One identity names one spelling: different spellings get different symbols.
lookup-injective : ∀ as bs {es} i → Dense es →
  lookup as es ≡ just i → lookup bs es ≡ just i → as ≡ bs
lookup-injective as bs i (insert {es} s d) p q with as ≟ s in left | bs ≟ s in right
lookup-injective as bs i (insert {es} s d) p q | true | true
  rewrite ≟-sound as s left | ≟-sound bs s right = refl
lookup-injective as bs .(size es) (insert {es} s d) refl q | true | false =
  ⊥-elim (<-irrefl (lookup-bounded bs (size es) d q))
lookup-injective as bs .(size es) (insert {es} s d) p refl | false | true =
  ⊥-elim (<-irrefl (lookup-bounded as (size es) d p))
lookup-injective as bs i (insert {es} s d) p q | false | false =
  lookup-injective as bs i d p q

------------------------------------------------------------------------
-- Quotas

-- One immutable quota: spend `requested` out of `remaining`, or refuse.
reserve : ℕ → ℕ → Maybe ℕ
reserve remaining zero = just remaining
reserve zero (suc requested) = nothing
reserve (suc remaining) (suc requested) = reserve remaining requested

-- A granted reservation never adds credit …
reserve-≤ : ∀ remaining requested left →
  reserve remaining requested ≡ just left → left ≤ remaining
reserve-≤ remaining zero .remaining refl = ≤-refl remaining
reserve-≤ (suc remaining) (suc requested) left granted =
  ≤-step (reserve-≤ remaining requested left granted)

-- … and spends exactly what was requested.
reserve-conserves : ∀ remaining requested left →
  reserve remaining requested ≡ just left → requested + left ≡ remaining
reserve-conserves remaining zero .remaining refl = refl
reserve-conserves (suc remaining) (suc requested) left granted
  rewrite reserve-conserves remaining requested left granted = refl

charge : ℕ → ℕ → ℕ
charge remaining requested with reserve remaining requested
... | just left = left
... | nothing = remaining

-- A refused reservation leaves the credit untouched.
charge-refused : ∀ remaining requested →
  reserve remaining requested ≡ nothing → charge remaining requested ≡ remaining
charge-refused remaining requested refused rewrite refused = refl

-- This is a list model. It does not prove that the OxCaml store refines it:
-- the bucket array and its indexing by hash, the separate entry, byte, and
-- spelling quotas, machine integers, owner checks, and exception atomicity
-- are covered by the executable tests. The next section models how growth
-- moves chains, separately from this list model.

------------------------------------------------------------------------
-- Growth splits collision chains

-- `grow` doubles the bucket array and moves every symbol, chain by chain
-- and in chain order, to the front of the new chain at `hash land (2s - 1)`.
-- `intern` refuses to extend a chain that already has `max_bucket_length`
-- symbols. The model represents a symbol by its hash, the old array by its
-- chains in index order, and the new array as a function from index to
-- chain. It takes the old and new bucket functions and a `down` map with
-- `old h ≡ down (new h)` as inputs: for power-of-two sizes s and 2s,
-- `(h land (2s - 1)) land (s - 1) = h land (s - 1)`, which module
-- `Doubling` at the end of the file proves on a word model. It proves that if every old
-- chain holds only symbols of its own bucket, each new chain is no longer
-- than the old chain it came from, every symbol stays findable in the chain
-- its new index selects, and so growth keeps the collision-chain limit. The
-- arrays' sizes, the growth trigger, and hash computation are not
-- modelled; this is not a refinement proof of intern.ml.

module Growth (old new down : ℕ → ℕ) (split : ∀ h → old h ≡ down (new h)) where

  Chains : Set
  Chains = List (List ℕ)

  length : List ℕ → ℕ
  length [] = 0
  length (_ ∷ xs) = suc (length xs)

  Table : Set
  Table = ℕ → List ℕ

  -- `buckets.(index) <- symbol :: buckets.(index)` with `index = new h`.
  push : ℕ → Table → Table
  push h t j with j == new h
  ... | true = h ∷ t j
  ... | false = t j

  move-chain : List ℕ → Table → Table
  move-chain [] t = t
  move-chain (h ∷ c) t = move-chain c (push h t)

  move : Chains → Table → Table
  move [] t = t
  move (c ∷ cs) t = move cs (move-chain c t)

  grow : Chains → Table
  grow cs = move cs (λ _ → [])

  -- Every symbol of the chain at position i has old bucket i.
  data Own (i : ℕ) : List ℕ → Set where
    [] : Own i []
    _∷_ : ∀ {h c} → old h ≡ i → Own i c → Own i (h ∷ c)

  data Placed : ℕ → Chains → Set where
    [] : ∀ {i} → Placed i []
    _∷_ : ∀ {i c cs} → Own i c → Placed (suc i) cs → Placed i (c ∷ cs)

  chain-at : ℕ → Chains → ℕ → List ℕ
  chain-at i [] n = []
  chain-at i (c ∷ cs) n with n == i
  ... | true = c
  ... | false = chain-at (suc i) cs n

  count : ℕ → List ℕ → ℕ
  count j [] = 0
  count j (h ∷ c) with new h == j
  ... | true = suc (count j c)
  ... | false = count j c

  counts : ℕ → Chains → ℕ
  counts j [] = 0
  counts j (c ∷ cs) = count j c + counts j cs

  sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
  cong f refl = refl

  ==-sound′ : ∀ m n → (m == n) ≡ true → m ≡ n
  ==-sound′ zero zero p = refl
  ==-sound′ (suc m) (suc n) p = cong suc (==-sound′ m n p)

  ==-refl′ : ∀ n → (n == n) ≡ true
  ==-refl′ zero = refl
  ==-refl′ (suc n) = ==-refl′ n

  +-suc : ∀ m n → m + suc n ≡ suc (m + n)
  +-suc zero n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  ≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
  ≤-trans z≤n q = z≤n
  ≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

  ≡-≤ : ∀ {m n} → m ≡ n → m ≤ n
  ≡-≤ {m} refl = ≤-refl m

  -- Moving a chain adds to the new chain at j exactly the symbols bound for j.
  push-length : ∀ h t j → length (push h t j) ≡ (count j (h ∷ []) + length (t j))
  push-length h t j with j == new h in at | new h == j in back
  ... | true | true = refl
  ... | false | false = refl
  ... | true | false = absurd (trans (sym back) (trans (cong (_== j) (sym (==-sound′ j (new h) at))) (==-refl′ j)))
    where
    absurd : false ≡ true → length (h ∷ t j) ≡ length (t j)
    absurd ()
  ... | false | true = absurd (trans (sym at) (trans (cong (j ==_) (==-sound′ (new h) j back)) (==-refl′ j)))
    where
    absurd : false ≡ true → length (t j) ≡ suc (length (t j))
    absurd ()

  count-cons : ∀ j h c → count j (h ∷ c) ≡ (count j (h ∷ []) + count j c)
  count-cons j h c with new h == j
  ... | true = refl
  ... | false = refl

  +-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
  +-assoc zero b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-comm : ∀ a b → a + b ≡ b + a
  +-comm zero zero = refl
  +-comm zero (suc b) = cong suc (+-comm zero b)
  +-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))

  move-chain-length : ∀ c t j → length (move-chain c t j) ≡ (count j c + length (t j))
  move-chain-length [] t j = refl
  move-chain-length (h ∷ c) t j =
    trans (move-chain-length c (push h t) j)
      (trans (cong (count j c +_) (push-length h t j))
        (trans (sym (+-assoc (count j c) (count j (h ∷ [])) (length (t j))))
          (cong (_+ length (t j))
            (trans (+-comm (count j c) (count j (h ∷ []))) (sym (count-cons j h c))))))

  move-length : ∀ cs t j → length (move cs t j) ≡ (counts j cs + length (t j))
  move-length [] t j = refl
  move-length (c ∷ cs) t j =
    trans (move-length cs (move-chain c t) j)
      (trans (cong (counts j cs +_) (move-chain-length c t j))
        (trans (sym (+-assoc (counts j cs) (count j c) (length (t j))))
          (cong (_+ length (t j)) (+-comm (counts j cs) (count j c)))))

  -- A chain contributes nothing to a new bucket it cannot reach …
  count-other : ∀ i j c → Own i c → (down j == i) ≡ false → count j c ≡ 0
  count-other i j [] [] other = refl
  count-other i j (h ∷ c) (mine ∷ rest) other with new h == j in at
  ... | false = count-other i j c rest other
  ... | true = absurd (trans (sym other)
        (trans (cong (_== i) (trans (cong down (sym (==-sound′ (new h) j at))) (sym (trans (split h) refl))))
          (trans (cong (old h ==_) (sym mine)) (==-refl′ (old h)))))
    where
    absurd : false ≡ true → suc (count j c) ≡ 0
    absurd ()

  -- … and at most its own length to the one it can.
  count-≤ : ∀ j c → count j c ≤ length c
  count-≤ j [] = z≤n
  count-≤ j (h ∷ c) with new h == j
  ... | true = s≤s (count-≤ j c)
  ... | false = ≤-step (count-≤ j c)

  ≢-above : ∀ m n → suc m ≤ n → (m == n) ≡ false
  ≢-above zero (suc n) p = refl
  ≢-above (suc m) (suc n) (s≤s p) = ≢-above m n p

  -- Chains after position i hold buckets above i.
  counts-past : ∀ i j cs → Placed (suc i) cs → down j ≡ i → counts j cs ≡ 0
  counts-past i j [] [] at = refl
  counts-past i j (c ∷ cs) (mine ∷ rest) at =
    trans (cong (_+ counts j cs)
            (count-other (suc i) j c mine (trans (cong (_== suc i) at) (≢-above i (suc i) (≤-refl (suc i))))))
      (counts-past′ (suc i) cs rest (≤-step (≤-refl (suc i))))
    where
    counts-past′ : ∀ k cs → Placed (suc k) cs → suc i ≤ suc k → counts j cs ≡ 0
    counts-past′ k [] [] p = refl
    counts-past′ k (c ∷ cs) (mine ∷ rest) p =
      trans (cong (_+ counts j cs)
              (count-other (suc k) j c mine (trans (cong (_== suc k) at) (≢-above i (suc k) p))))
        (counts-past′ (suc k) cs rest (≤-step p))

  +-zero : ∀ a → a + 0 ≡ a
  +-zero zero = refl
  +-zero (suc a) = cong suc (+-zero a)

  counts-≤ : ∀ i j cs → Placed i cs → counts j cs ≤ length (chain-at i cs (down j))
  counts-≤ i j [] [] = z≤n
  counts-≤ i j (c ∷ cs) (mine ∷ rest) with down j == i in at
  ... | true =
    ≤-trans (≡-≤ (cong (count j c +_) (counts-past i j cs rest (==-sound′ (down j) i at))))
      (≤-trans (≡-≤ (+-zero (count j c))) (count-≤ j c))
  ... | false =
    ≤-trans (≡-≤ (cong (_+ counts j cs) (count-other i j c mine at)))
      (counts-≤ (suc i) j cs rest)

  -- Each new chain is no longer than the old chain at its lower index.
  grow-shorter : ∀ cs j → Placed 0 cs → length (grow cs j) ≤ length (chain-at 0 cs (down j))
  grow-shorter cs j placed =
    ≤-trans (≡-≤ (trans (move-length cs (λ _ → []) j) (+-zero (counts j cs))))
      (counts-≤ 0 j cs placed)

  -- So the collision-chain limit survives growth.
  data Bounded (limit : ℕ) : Chains → Set where
    [] : Bounded limit []
    _∷_ : ∀ {c cs} → length c ≤ limit → Bounded limit cs → Bounded limit (c ∷ cs)

  chain-at-bounded : ∀ limit i cs n → Bounded limit cs → length (chain-at i cs n) ≤ limit
  chain-at-bounded limit i [] n [] = z≤n
  chain-at-bounded limit i (c ∷ cs) n (short ∷ rest) with n == i
  ... | true = short
  ... | false = chain-at-bounded limit (suc i) cs n rest

  grow-bounded : ∀ limit cs j → Placed 0 cs → Bounded limit cs → length (grow cs j) ≤ limit
  grow-bounded limit cs j placed bounded =
    ≤-trans (grow-shorter cs j placed) (chain-at-bounded limit 0 cs (down j) bounded)

  -- Every symbol is in the new chain its new index selects.
  data _∈_ (h : ℕ) : List ℕ → Set where
    here : ∀ {c} → h ∈ (h ∷ c)
    there : ∀ {g c} → h ∈ c → h ∈ (g ∷ c)

  push-keeps : ∀ h g t j → h ∈ t j → h ∈ push g t j
  push-keeps h g t j inside with j == new g
  ... | true = there inside
  ... | false = inside

  push-adds : ∀ h t → h ∈ push h t (new h)
  push-adds h t rewrite ==-refl′ (new h) = here

  move-chain-keeps : ∀ h c t j → h ∈ t j → h ∈ move-chain c t j
  move-chain-keeps h [] t j inside = inside
  move-chain-keeps h (g ∷ c) t j inside = move-chain-keeps h c (push g t) j (push-keeps h g t j inside)

  move-chain-adds : ∀ h c t → h ∈ c → h ∈ move-chain c t (new h)
  move-chain-adds h (h ∷ c) t here = move-chain-keeps h c (push h t) (new h) (push-adds h t)
  move-chain-adds h (g ∷ c) t (there inside) = move-chain-adds h c (push g t) inside

  move-keeps : ∀ h cs t j → h ∈ t j → h ∈ move cs t j
  move-keeps h [] t j inside = inside
  move-keeps h (c ∷ cs) t j inside = move-keeps h cs (move-chain c t) j (move-chain-keeps h c t j inside)

  data _∈∈_ (h : ℕ) : Chains → Set where
    now : ∀ {c cs} → h ∈ c → h ∈∈ (c ∷ cs)
    later : ∀ {c cs} → h ∈∈ cs → h ∈∈ (c ∷ cs)

  move-adds : ∀ h cs t → h ∈∈ cs → h ∈ move cs t (new h)
  move-adds h (c ∷ cs) t (now inside) = move-keeps h cs (move-chain c t) (new h) (move-chain-adds h c t inside)
  move-adds h (c ∷ cs) t (later inside) = move-adds h cs (move-chain c t) inside

  grow-findable : ∀ h cs → h ∈∈ cs → h ∈ grow cs (new h)
  grow-findable h cs inside = move-adds h cs (λ _ → []) inside

------------------------------------------------------------------------
-- The doubled mask keeps the old bucket

-- `Growth` above takes `old h ≡ down (new h)` as a parameter. With bucket
-- arrays of 2^k and 2^(k+1) entries, `old h = h land (2^k - 1)`,
-- `new h = h land (2^(k+1) - 1)`, and `down = old`. The model below
-- represents an n-bit machine word by its bits, least significant first,
-- so a negative `int` is the word of its unsigned value, with `land`
-- bitwise and the mask `2^k - 1` as k low ones. It proves the identity
-- `(h land (2s - 1)) land (s - 1) = h land (s - 1)` on words, proves that
-- reading a word's value back as bits returns the word, and so
-- instantiates `Growth` with no assumption left. It does not show that
-- OCaml's `land` is this bitwise operation; the conformance test checks the
-- identity on edge words at every width.

data Word : ℕ → Set where
  [] : Word zero
  _∷_ : ∀ {n} → Bool → Word n → Word (suc n)

land : ∀ {n} → Word n → Word n → Word n
land [] [] = []
land (a ∷ as) (b ∷ bs) = (a ∧ b) ∷ land as bs

-- k low ones in an n-bit word: the mask `2^k - 1`.
ones : (k n : ℕ) → Word n
ones k zero = []
ones zero (suc n) = false ∷ ones zero n
ones (suc k) (suc n) = true ∷ ones k n

bit : Bool → ℕ
bit true = 1
bit false = 0

value : ∀ {n} → Word n → ℕ
value [] = 0
value (b ∷ w) = bit b + (value w + value w)

-- The n low bits of a natural number, least significant first.
odd : ℕ → Bool
odd zero = false
odd (suc zero) = true
odd (suc (suc m)) = odd m

half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc m)) = suc (half m)

bits : (n : ℕ) → ℕ → Word n
bits zero m = []
bits (suc n) m = odd m ∷ bits n (half m)

private
  cong′ : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
  cong′ f refl = refl

  trans′ : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans′ refl q = q

  sym′ : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym′ refl = refl

  +-suc′ : ∀ m n → m + suc n ≡ suc (m + n)
  +-suc′ zero n = refl
  +-suc′ (suc m) n = cong′ suc (+-suc′ m n)

land-assoc : ∀ {n} (a b c : Word n) → land (land a b) c ≡ land a (land b c)
land-assoc [] [] [] = refl
land-assoc (true ∷ a) (b ∷ bs) (c ∷ cs) = cong′ ((b ∧ c) ∷_) (land-assoc a bs cs)
land-assoc (false ∷ a) (b ∷ bs) (c ∷ cs) = cong′ (false ∷_) (land-assoc a bs cs)

blank-blank : ∀ n → land (ones zero n) (ones zero n) ≡ ones zero n
blank-blank zero = refl
blank-blank (suc n) = cong′ (false ∷_) (blank-blank n)

-- The wider mask keeps the bits of the narrower one.
narrow : ∀ k n → land (ones (suc k) n) (ones k n) ≡ ones k n
narrow k zero = refl
narrow zero (suc n) = cong′ (false ∷_) (blank-blank n)
narrow (suc k) (suc n) = cong′ (true ∷_) (narrow k n)

-- `(h land (2s - 1)) land (s - 1) = h land (s - 1)` with s = 2^k.
mask-mask : ∀ k {n} (w : Word n) → land (land w (ones (suc k) n)) (ones k n) ≡ land w (ones k n)
mask-mask k {n} w = trans′ (land-assoc w (ones (suc k) n) (ones k n)) (cong′ (land w) (narrow k n))

odd-even : ∀ v → odd (v + v) ≡ false
odd-even zero = refl
odd-even (suc v) rewrite +-suc′ v v = odd-even v

odd-odd : ∀ v → odd (suc (v + v)) ≡ true
odd-odd zero = refl
odd-odd (suc v) rewrite +-suc′ v v = odd-odd v

half-even : ∀ v → half (v + v) ≡ v
half-even zero = refl
half-even (suc v) rewrite +-suc′ v v = cong′ suc (half-even v)

half-odd : ∀ v → half (suc (v + v)) ≡ v
half-odd zero = refl
half-odd (suc v) rewrite +-suc′ v v = cong′ suc (half-odd v)

-- Reading a word's value back as bits returns the word.
bits-value : ∀ {n} (w : Word n) → bits n (value w) ≡ w
bits-value [] = refl
bits-value (false ∷ w) rewrite odd-even (value w) | half-even (value w) =
  cong′ (false ∷_) (bits-value w)
bits-value (true ∷ w) rewrite odd-odd (value w) | half-odd (value w) =
  cong′ (true ∷_) (bits-value w)

-- The bucket of hash h in an array of 2^k entries, on n-bit words.
bucket : (n k : ℕ) → ℕ → ℕ
bucket n k h = value (land (bits n h) (ones k n))

doubled-split : ∀ n k h → bucket n k h ≡ bucket n k (bucket n (suc k) h)
doubled-split n k h =
  sym′ (cong′ value
    (trans′ (cong′ (λ w → land w (ones k n)) (bits-value (land (bits n h) (ones (suc k) n))))
      (mask-mask k (bits n h))))

-- So `Growth` holds for doubling masked arrays without its parameter
-- assumed.
module Doubling (n k : ℕ) = Growth (bucket n k) (bucket n (suc k)) (bucket n k) (doubled-split n k)

doubling-bounded : ∀ n k limit cs j →
  Doubling.Placed n k 0 cs → Doubling.Bounded n k limit cs →
  Doubling.length n k (Doubling.grow n k cs j) ≤ limit
doubling-bounded n k = Doubling.grow-bounded n k

doubling-findable : ∀ n k h cs →
  Doubling._∈∈_ n k h cs → Doubling._∈_ n k h (Doubling.grow n k cs (bucket n (suc k) h))
doubling-findable n k = Doubling.grow-findable n k
