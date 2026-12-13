{-# OPTIONS --safe --without-K #-}

module build where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A buffer owns `capacity` bytes of storage, uses a prefix of them, and never
-- holds more than `limit` bytes. The model keeps the used prefix as a list of
-- bytes and the storage as its size only.

data ⊥ : Set where

infix 3 ¬_

¬_ : Set → Set
¬ A = A → ⊥

data Dec (A : Set) : Set where
  yes : A → Dec A
  no : ¬ A → Dec A

infixr 2 _×_
infixr 4 _,_

data _×_ (A B : Set) : Set where
  _,_ : A → B → A × B

------------------------------------------------------------------------
-- Contents: appending is concatenation

infixr 5 _++_

_++_ : List ℕ → List ℕ → List ℕ
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

length : List ℕ → ℕ
length [] = zero
length (_ ∷ xs) = suc (length xs)

concat : List (List ℕ) → List ℕ
concat [] = []
concat (xs ∷ xss) = xs ++ concat xss

-- The used length after an append is the old length plus the slice length.
length-++ : ∀ xs ys → length (xs ++ ys) ≡ length xs + length ys
length-++ [] ys = refl
length-++ (x ∷ xs) ys rewrite length-++ xs ys = refl

++-identityʳ : ∀ xs → xs ++ [] ≡ xs
++-identityʳ [] = refl
++-identityʳ (x ∷ xs) rewrite ++-identityʳ xs = refl

++-assoc : ∀ xs ys zs → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc [] ys zs = refl
++-assoc (x ∷ xs) ys zs rewrite ++-assoc xs ys zs = refl

-- Appending parts one after another publishes their concatenation, however
-- the output was cut into parts.
appendAll : List ℕ → List (List ℕ) → List ℕ
appendAll bs [] = bs
appendAll bs (part ∷ parts) = appendAll (bs ++ part) parts

appendAll-concat : ∀ bs parts → appendAll bs parts ≡ bs ++ concat parts
appendAll-concat bs [] rewrite ++-identityʳ bs = refl
appendAll-concat bs (part ∷ parts)
  rewrite appendAll-concat (bs ++ part) parts | ++-assoc bs part (concat parts) = refl

------------------------------------------------------------------------
-- Order on sizes

infix 4 _≤_ _≤?_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero} = z≤n
≤-refl {suc n} = s≤s ≤-refl

_≤?_ : ∀ m n → Dec (m ≤ n)
zero ≤? n = yes z≤n
suc m ≤? zero = no (λ ())
suc m ≤? suc n with m ≤? n
... | yes p = yes (s≤s p)
... | no ¬p = no (λ { (s≤s p) → ¬p p })

infixl 6 _⊔_
infixl 7 _⊓_

_⊔_ : ℕ → ℕ → ℕ
zero ⊔ n = n
suc m ⊔ zero = suc m
suc m ⊔ suc n = suc (m ⊔ n)

_⊓_ : ℕ → ℕ → ℕ
zero ⊓ n = zero
suc m ⊓ zero = zero
suc m ⊓ suc n = suc (m ⊓ n)

m≤m⊔n : ∀ m n → m ≤ m ⊔ n
m≤m⊔n zero n = z≤n
m≤m⊔n (suc m) zero = ≤-refl
m≤m⊔n (suc m) (suc n) = s≤s (m≤m⊔n m n)

⊔-lub : ∀ {m n k} → m ≤ k → n ≤ k → m ⊔ n ≤ k
⊔-lub z≤n q = q
⊔-lub (s≤s p) z≤n = s≤s p
⊔-lub (s≤s p) (s≤s q) = s≤s (⊔-lub p q)

m⊓n≤n : ∀ m n → m ⊓ n ≤ n
m⊓n≤n zero n = z≤n
m⊓n≤n (suc m) zero = z≤n
m⊓n≤n (suc m) (suc n) = s≤s (m⊓n≤n m n)

------------------------------------------------------------------------
-- Growth: keep storage that suffices, otherwise double within the limit

reserve : (limit c required : ℕ) → ℕ
reserve limit c required with required ≤? c
... | yes _ = c
... | no _ = required ⊔ (c + c) ⊓ limit

-- The copy that follows a reservation stays inside the storage.
reserve-fits : ∀ limit c required → required ≤ reserve limit c required
reserve-fits limit c required with required ≤? c
... | yes p = p
... | no _ = m≤m⊔n required ((c + c) ⊓ limit)

-- Storage never passes the limit, so retained memory is bounded.
reserve-bounded : ∀ limit c required →
  c ≤ limit → required ≤ limit → reserve limit c required ≤ limit
reserve-bounded limit c required c≤l r≤l with required ≤? c
... | yes _ = c≤l
... | no _ = ⊔-lub r≤l (m⊓n≤n (c + c) limit)

------------------------------------------------------------------------
-- The bounded buffer

record Buffer : Set where
  constructor buffer
  field
    bytes : List ℕ
    capacity : ℕ

open Buffer using (bytes; capacity)

-- The representation invariant: used ≤ capacity ≤ limit.
Valid : ℕ → Buffer → Set
Valid limit (buffer bs c) = (length bs ≤ c) × (c ≤ limit)

-- Appending a validated slice: refuse before writing, else reserve and copy.
-- The implementation tests added ≤ limit ∸ used, the same test without a sum.
append : ℕ → Buffer → List ℕ → Maybe Buffer
append limit (buffer bs c) xs with (length bs + length xs) ≤? limit
... | yes _ = just (buffer (bs ++ xs) (reserve limit c (length bs + length xs)))
... | no _ = nothing

clear : Buffer → Buffer
clear (buffer bs c) = buffer [] c

-- A new buffer satisfies the invariant when its capacity is within the limit.
create-valid : ∀ limit c → c ≤ limit → Valid limit (buffer [] c)
create-valid limit c c≤l = z≤n , c≤l

-- An accepted append adds exactly the given bytes after the existing ones.
append-bytes : ∀ limit b xs b′ →
  append limit b xs ≡ just b′ → bytes b′ ≡ bytes b ++ xs
append-bytes limit (buffer bs c) xs b′ eq with (length bs + length xs) ≤? limit
append-bytes limit (buffer bs c) xs .(buffer _ _) refl | yes _ = refl
append-bytes limit (buffer bs c) xs b′ () | no _

-- An accepted append keeps the invariant: the new bytes fit the storage and
-- the storage fits the limit.
append-valid : ∀ limit b xs b′ →
  Valid limit b → append limit b xs ≡ just b′ → Valid limit b′
append-valid limit (buffer bs c) xs b′ (_ , c≤l) eq
  with (length bs + length xs) ≤? limit
append-valid limit (buffer bs c) xs .(buffer _ _) (_ , c≤l) refl | yes r≤l
  rewrite length-++ bs xs =
    reserve-fits limit c (length bs + length xs) ,
    reserve-bounded limit c (length bs + length xs) c≤l r≤l
append-valid limit (buffer bs c) xs b′ (_ , c≤l) () | no _

-- An append is refused only when the result would exceed the limit.
append-refused : ∀ limit b xs →
  append limit b xs ≡ nothing → ¬ (length (bytes b) + length xs ≤ limit)
append-refused limit (buffer bs c) xs eq with (length bs + length xs) ≤? limit
append-refused limit (buffer bs c) xs () | yes _
append-refused limit (buffer bs c) xs eq | no ¬p = ¬p

-- Clearing empties the buffer, keeps its storage, and keeps the invariant.
clear-valid : ∀ limit b → Valid limit b → Valid limit (clear b)
clear-valid limit (buffer bs c) (_ , c≤l) = z≤n , c≤l

clear-capacity : ∀ b → capacity (clear b) ≡ capacity b
clear-capacity (buffer bs c) = refl

-- This is a sequence model. It does not prove that the OxCaml buffer refines
-- it: in-place mutation, `Bytes.blit` ranges, machine integers, exceptions
-- leaving the buffer intact, UTF-8 encoding in `append_scalar`, and published
-- strings not aliasing later writes are covered by the executable tests.
