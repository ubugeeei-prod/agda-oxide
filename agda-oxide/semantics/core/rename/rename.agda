{-# OPTIONS --safe --without-K #-}

module rename where

open import Agda.Builtin.Nat using (zero; suc; _==_; _+_; _*_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A metavariable applied to distinct variables, ?m x₀ … xₙ = t, is solved by
-- renaming t: each variable of the spine becomes the parameter at its
-- position. The spine is a list of variables; inverting it finds positions.

infix 5 _⟨_⟩

_⟨_⟩ : List ℕ → ℕ → Maybe ℕ
[] ⟨ i ⟩ = nothing
(x ∷ xs) ⟨ zero ⟩ = just x
(x ∷ xs) ⟨ suc i ⟩ = xs ⟨ i ⟩

map : (ℕ → ℕ) → Maybe ℕ → Maybe ℕ
map f nothing = nothing
map f (just x) = just (f x)

-- The position of a variable in the spine.
invert : List ℕ → ℕ → Maybe ℕ
invert [] x = nothing
invert (y ∷ ys) x with x == y
... | true = just 0
... | false = map suc (invert ys x)

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero zero p = refl
==-sound (suc m) (suc n) p rewrite ==-sound m n p = refl

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

-- The renaming is sound: the spine holds the variable at the position found,
-- so instantiating the solution's parameters with the spine restores t.
invert-sound : ∀ σ x i → invert σ x ≡ just i → σ ⟨ i ⟩ ≡ just x
invert-sound (y ∷ ys) x i p with x == y in eq
invert-sound (y ∷ ys) x .0 refl | true rewrite ==-sound x y eq = refl
invert-sound (y ∷ ys) x i p | false with invert ys x in found
invert-sound (y ∷ ys) x .(suc j) refl | false | just j = invert-sound ys x j found

-- A variable that is not in the spine has no position: the equation mentions
-- a variable outside the metavariable's scope and is not solved this way.
escapes : ∀ x → invert [] x ≡ nothing
escapes x = refl

-- The first variable of a spine is at position 0.
invert-head : ∀ x σ → invert (x ∷ σ) x ≡ just 0
invert-head x σ rewrite ==-refl x = refl

-- A variable further down the spine is one position further.
invert-tail : ∀ x y σ → (x == y) ≡ false → invert (y ∷ σ) x ≡ map suc (invert σ x)
invert-tail x y σ p rewrite p = refl

-- Distinctness of the spine and the occurs check are covered by the
-- executable cases; this proves only that a found position is right.

-- A full context is newest first. Recognizing this spine permits constant
-- time variable lookup while retaining the ordinary scope and occurs checks.
descending : ℕ → List ℕ
descending zero = []
descending (suc size) = size ∷ descending size

and : Bool → Bool → Bool
and true right = right
and false right = false

full : ℕ → List ℕ → Bool
full zero [] = true
full (suc size) (x ∷ rest) = and (x == size) (full size rest)
full _ _ = false

and-left : ∀ left right → and left right ≡ true → left ≡ true
and-left true right p = refl

and-right : ∀ left right → and left right ≡ true → right ≡ true
and-right true right p = p

full-exact : ∀ size variables → full size variables ≡ true → variables ≡ descending size
full-exact zero [] p = refl
full-exact (suc size) (x ∷ rest) p with x == size in eq
... | true rewrite ==-sound x size eq | full-exact size rest p = refl

full-complete : ∀ size → full size (descending size) ≡ true
full-complete zero = refl
full-complete (suc size) rewrite ==-refl size | full-complete size = refl

-- Reclosing a handler in a full context. If a captured level x has gap
-- newer variables above it, its original context has size gap + suc x.
-- Reopening below depth binders uses index depth + gap in the new context.
module Handler where
  captured : ∀ depth gap x →
    descending (depth + (gap + suc x)) ⟨ depth + gap ⟩ ≡ just x
  captured zero zero x = refl
  captured zero (suc gap) x = captured zero gap x
  captured (suc depth) gap x = captured depth gap x

  -- The binding at the old environment slot and its new reference agree.
  reopen : ∀ env slot depth gap x → env ⟨ slot ⟩ ≡ just x →
    env ⟨ slot ⟩ ≡ descending (depth + (gap + suc x)) ⟨ depth + gap ⟩
  reopen env slot depth gap x found rewrite captured depth gap x = found

-- A projection of a variable is an argument too, kept under a key of its
-- own: a code below a base plus the base times the variable's number. In the
-- implementation a field below 4096 has its own number as its code, and a
-- field of such a field has 4096 + inner * 4096 + outer. The base is
-- 4096 * 4097, so both kinds of code are below it and distinct; that coding
-- is not modeled. A field beyond 4096 is not taken for an argument.
-- For codes below the base, different projections have different keys.
-- The implementation negates the key, which keeps it apart from the keys of
-- variables; that is not modeled.

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

infix 4 _<_

data _<_ : ℕ → ℕ → Set where
  z<s : ∀ {n} → zero < suc n
  s<s : ∀ {m n} → m < n → suc m < suc n

key : ℕ → ℕ → ℕ → ℕ
key b v f = f + v * b

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

+-zero : ∀ n → n + zero ≡ n
+-zero zero = refl
+-zero (suc n) = cong suc (+-zero n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero n = sym (+-zero n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

-- a + (b + c) is b + (a + c): the base can be brought to the front.
+-swap : ∀ a b c → a + (b + c) ≡ b + (a + c)
+-swap zero b c = refl
+-swap (suc a) b c = trans (cong suc (+-swap a b c)) (sym (+-suc b (a + c)))

suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
suc-injective refl = refl

+-cancelˡ : ∀ b x y → b + x ≡ b + y → x ≡ y
+-cancelˡ zero x y p = p
+-cancelˡ (suc b) x y p = +-cancelˡ b x y (suc-injective p)

+-cancelʳ : ∀ b x y → x + b ≡ y + b → x ≡ y
+-cancelʳ b x y p =
  +-cancelˡ b x y (trans (+-comm b x) (trans p (+-comm y b)))

-- A number below the base is not the base plus something.
below : ∀ {f b} k → f < b → f ≡ b + k → ⊥
below k (s<s p) q = below k p (suc-injective q)

-- Projections of different variables have different keys,
key-variable : ∀ b v v′ f f′ → f < b → f′ < b →
  key b v f ≡ key b v′ f′ → v ≡ v′
key-variable b zero zero f f′ p p′ q = refl
key-variable b zero (suc v′) f f′ p p′ q =
  ⊥-elim (below (f′ + v′ * b) p
    (trans (sym (+-zero f)) (trans q (+-swap f′ b (v′ * b)))))
key-variable b (suc v) zero f f′ p p′ q =
  ⊥-elim (below (f + v * b) p′
    (trans (sym (+-zero f′)) (trans (sym q) (+-swap f b (v * b)))))
key-variable b (suc v) (suc v′) f f′ p p′ q =
  cong suc (key-variable b v v′ f f′ p p′
    (+-cancelˡ b (f + v * b) (f′ + v′ * b)
      (trans (sym (+-swap f b (v * b))) (trans q (+-swap f′ b (v′ * b))))))

-- and so have different projections of one variable.
key-field : ∀ b v f f′ → key b v f ≡ key b v f′ → f ≡ f′
key-field b v f f′ q = +-cancelʳ (v * b) f f′ q

------------------------------------------------------------------------
-- The native association table uses signed keys and first-match lookup.
-- Positive keys name variables; negative keys include projections and frozen
-- metavariables. Slots are signed too, since -1 marks a repeated argument.
-- No arithmetic is performed on keys by lookup, so this model covers every
-- representable machine key without assuming that the key is nonnegative.

data Signed : Set where
  positive negative : ℕ → Signed

same-key : Signed → Signed → Bool
same-key (positive x) (positive y) = x == y
same-key (negative x) (negative y) = x == y
same-key _ _ = false

same-key-refl : ∀ key → same-key key key ≡ true
same-key-refl (positive x) = ==-refl x
same-key-refl (negative x) = ==-refl x

same-key-sound : ∀ x y → same-key x y ≡ true → x ≡ y
same-key-sound (positive x) (positive y) p = cong positive (==-sound x y p)
same-key-sound (negative x) (negative y) p = cong negative (==-sound x y p)

record Entry : Set where
  constructor entry
  field
    name slot : Signed

data Nullable : Set where
  null : Nullable
  this : Signed → Nullable

boxed : Nullable → Maybe Signed
boxed null = nothing
boxed (this slot) = just slot

position-boxed : Signed → List Entry → Maybe Signed
position-boxed key [] = nothing
position-boxed key (entry name slot ∷ rest) with same-key key name
... | true = just slot
... | false = position-boxed key rest

position-nullable : Signed → List Entry → Nullable
position-nullable key [] = null
position-nullable key (entry name slot ∷ rest) with same-key key name
... | true = this slot
... | false = position-nullable key rest

-- Replacing Some/None by This/Null preserves every successful lookup,
-- repeated marker, and miss, for all tables including duplicate signed keys.
position-erasure : ∀ key entries →
  boxed (position-nullable key entries) ≡ position-boxed key entries
position-erasure key [] = refl
position-erasure key (entry name slot ∷ rest) with same-key key name
... | true = refl
... | false = position-erasure key rest

position-first : ∀ key slot rest →
  position-nullable key (entry key slot ∷ rest) ≡ this slot
position-first key slot rest rewrite same-key-refl key = refl

data Contains (key slot : Signed) : List Entry → Set where
  here : ∀ {rest} → Contains key slot (entry key slot ∷ rest)
  there : ∀ {name value rest} → Contains key slot rest →
    Contains key slot (entry name value ∷ rest)

-- A reported slot comes from an actual matching entry, never from the null
-- representation or an unrelated key.
position-member : ∀ key entries slot → position-nullable key entries ≡ this slot →
  Contains key slot entries
position-member key (entry name value ∷ rest) slot p with same-key key name in eq
position-member key (entry name value ∷ rest) .value refl | true
  rewrite same-key-sound key name eq = here
position-member key (entry name value ∷ rest) slot p | false =
  there (position-member key rest slot p)

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

entries-length : List Entry → ℕ
entries-length [] = zero
entries-length (_ ∷ rest) = suc (entries-length rest)

position-visits : Signed → List Entry → ℕ
position-visits key [] = zero
position-visits key (entry name slot ∷ rest) with same-key key name
... | true = 1
... | false = suc (position-visits key rest)

position-bounded : ∀ key entries → position-visits key entries ≤ entries-length entries
position-bounded key [] = z≤n
position-bounded key (entry name slot ∷ rest) with same-key key name
... | true = s≤s z≤n
... | false = s≤s (position-bounded key rest)

-- The correspondence above covers lookup semantics. Local scratch lifetime
-- and nullable layout are checked by OxCaml modes and zero_alloc contracts;
-- these theorems do not certify the compiler, runtime, closure evaluator,
-- occurs check, or the complete native solver.

------------------------------------------------------------------------
-- Dense inverse for raw variables

data Cell : Set where
  absent repeated : Cell
  single : ℕ → Cell

insert : ℕ → Cell → Cell
insert slot absent = single slot
insert slot (single _) = repeated
insert slot repeated = repeated

insert-commutes : ∀ left right cell →
  insert left (insert right cell) ≡ insert right (insert left cell)
insert-commutes left right absent = refl
insert-commutes left right (single _) = refl
insert-commutes left right repeated = refl

record Argument : Set where
  constructor argument
  field
    level position : ℕ

visit : ℕ → Argument → Cell → Cell
visit key (argument level slot) cell with key == level
... | true = insert slot cell
... | false = cell

visit-commutes : ∀ key first second cell →
  visit key first (visit key second cell) ≡ visit key second (visit key first cell)
visit-commutes key (argument x i) (argument y j) cell with key == x | key == y
... | true | true = insert-commutes i j cell
... | true | false = refl
... | false | true = refl
... | false | false = refl

-- The sparse inverse walks the tail first. Each argument carries the
-- position of its occurrence, even when the variable appears again.
sparse-cell : ℕ → List Argument → Cell
sparse-cell key [] = absent
sparse-cell key (first ∷ rest) = visit key first (sparse-cell key rest)

-- One traversal fixes the initial inverse, the target meta and the store.
-- Its only new entries pair the next fresh variable with the next slot.
-- Thus two paths to the same source level give the same inverse and
-- target width, even if they pass through different binders.
module SparseRead (source width : ℕ) (initial : List Argument) where
  under : ℕ → List Argument
  under zero = initial
  under (suc n) = argument (source + n) (width + n) ∷ under n

  reuse : ∀ {Value Body : Set}
          (read : List Argument → ℕ → Value → Maybe Body)
          (m n : ℕ) (v : Value) (body : Body) →
          source + m ≡ source + n →
          read (under m) (width + m) v ≡ just body →
          read (under n) (width + n) v ≡ just body
  reuse read m n v body same done with +-cancelˡ source m n same
  ... | refl = done

  -- One binder and one application body fix the opening operation.
  -- Compare rebuilt bare variables only up to the shared tail. Physical
  -- identity of that tail supplies the equality in the first case.
  module Reopening (Value : Set) (bare : ℕ → Value) where
    data Captures : ℕ → List Value → List Value → Set where
      shared : ∀ {k xs} → Captures k xs xs
      rebuilt : ∀ {k xs ys} (i j : ℕ) → (i == j) ≡ true →
                Captures k xs ys →
                Captures (suc k) (bare i ∷ xs) (bare j ∷ ys)

    same-env : ∀ {k xs ys} → Captures k xs ys → xs ≡ ys
    same-env shared = refl
    same-env (rebuilt i j eq rest) rewrite ==-sound i j eq | same-env rest = refl

    -- The argument is the same fresh level for both reads. A hit
    -- requires a completed result at that level in the same inverse.
    reopen : ∀ {Body : Set} {xs ys : List Value}
             (instantiate : List Value → Value → Value)
             (read : List Argument → ℕ → Value → Maybe Body)
             (m n : ℕ) (body : Body) →
             Captures 8 xs ys → source + m ≡ source + n →
             read (under m) (width + m) (instantiate xs (bare (source + m))) ≡ just body →
             read (under n) (width + n) (instantiate ys (bare (source + n))) ≡ just body
    reopen instantiate read m n body matching level done
      with +-cancelˡ source m n level | same-env matching
    ... | refl | refl = done

-- A functional view of the array after each write. For any in-bounds key,
-- the write changes precisely the addressed cell.
Table : Set
Table = ℕ → Cell

write : Table → Argument → Table
write before arg key = visit key arg (before key)

fill : List Argument → Table → Table
fill [] table = table
fill (arg ∷ rest) table = fill rest (write table arg)

fill-after-write : ∀ args table arg key →
  fill args (write table arg) key ≡ visit key arg (fill args table key)
fill-after-write [] table arg key = refl
fill-after-write (first ∷ rest) table arg key =
  trans (fill-after-write rest (write table arg) first key)
    (trans
      (cong (visit key first) (fill-after-write rest table arg key))
      (trans
        (visit-commutes key first arg (fill rest table key))
        (cong (visit key arg)
          (sym (fill-after-write rest table first key)))))

-- Filling newest first gives the same missing, distinct, and repeated
-- positions as the tail-first reference, for every sequence of bindings.
dense-agrees : ∀ args key →
  fill args (λ _ → absent) key ≡ sparse-cell key args
dense-agrees [] key = refl
dense-agrees (arg ∷ rest) key =
  trans (fill-after-write rest (λ _ → absent) arg key)
    (cong (visit key arg) (dense-agrees rest key))

-- A well-scoped argument has its own in-bounds cell. Every write in a
-- well-scoped spine touches only such a cell.
data Fits (size : ℕ) : List Argument → Set where
  empty : Fits size []
  extend : ∀ {level slot rest} → level < size → Fits size rest →
    Fits size (argument level slot ∷ rest)

data Occurs (arg : Argument) : List Argument → Set where
  first : ∀ {rest} → Occurs arg (arg ∷ rest)
  later : ∀ {head rest} → Occurs arg rest → Occurs arg (head ∷ rest)

address-in-bounds : ∀ {size level slot args} →
  Fits size args → Occurs (argument level slot) args → level < size
address-in-bounds (extend bound _) first = bound
address-in-bounds (extend _ fits) (later occurs) = address-in-bounds fits occurs

-- This models array contents and bounds, not OxCaml's machine layout.

-- Open transport levels are a pair of external variables. Reindex both
-- through the solution spine or retain no evidence. A surviving pair must
-- recover the original variables in the original order.
module TransportLevels where
  data Pair : Set where
    levels : ℕ → ℕ → Pair

  pair : Maybe ℕ → Maybe ℕ → Maybe Pair
  pair (just d) (just c) = just (levels d c)
  pair (just _) nothing = nothing
  pair nothing _ = nothing

  move : List ℕ → Pair → Maybe Pair
  move σ (levels d c) = pair (invert σ d) (invert σ c)

  restore : List ℕ → Pair → Maybe Pair
  restore σ (levels i j) = pair (σ ⟨ i ⟩) (σ ⟨ j ⟩)

  recover : ∀ σ p q → move σ p ≡ just q → restore σ q ≡ just p
  recover σ (levels d c) q eq with invert σ d in left | invert σ c in right
  recover σ (levels d c) .(levels i j) refl | just i | just j
    rewrite invert-sound σ d i left | invert-sound σ c j right = refl

-- A fieldless record contributes no coordinates to an inverse
-- substitution. The remaining projection still refers to its original
-- field. Pointwise agreement on the reduced arguments suffices.
module EmptyField (A B : Set) where
  open import Agda.Builtin.Unit using (⊤; tt)

  record Payload : Set where
    constructor pack
    field
      tag : ⊤
      contents : A
  open Payload using (contents)

  restore : (p : Payload) → pack tt (contents p) ≡ p
  restore p = refl

  agree : (f g : Payload → B)
        → ((x : A) → f (pack tt x) ≡ g (pack tt x))
        → (p : Payload) → f p ≡ g p
  agree f g same p = same (contents p)

  module Inverse (read : Payload → A)
                 (on-pack : (x : A) → read (pack tt x) ≡ x) where
    result = read
  open Inverse _ (λ x → refl) using (result)

  computes : (p : Payload) → result p ≡ contents p
  computes p = refl

-- The inverse of an argument with a pair in each field reads two
-- projections. Check all four choices on arbitrary packed inputs.
module NestedPair where
  open import Agda.Builtin.Sigma using (Σ; _,_)

  Pair : Set
  Pair = Σ ℕ (λ _ → ℕ)

  Box : Set
  Box = Σ Pair (λ _ → Pair)

  module Read (read : Box → ℕ)
              (select : ℕ → ℕ → ℕ → ℕ → ℕ)
              (compute : ∀ a b c d → read ((a , b) , (c , d)) ≡ select a b c d) where
    result = read

  open Read _ (λ a b c d → a) (λ a b c d → refl) using () renaming (result to aa)
  open Read _ (λ a b c d → b) (λ a b c d → refl) using () renaming (result to ab)
  open Read _ (λ a b c d → c) (λ a b c d → refl) using () renaming (result to ba)
  open Read _ (λ a b c d → d) (λ a b c d → refl) using () renaming (result to bb)

  restore : (p : Box) → ((aa p , ab p) , (ba p , bb p)) ≡ p
  restore p = refl

-- An inferred level can depend on explicit level parameters outside
-- two nested input patterns.
module NestedLevels where
  open import Agda.Primitive using (Level; lsuc)
  open import Agda.Builtin.Sigma using (Σ; _,_; fst)

  private variable a b : Level

  Box : (a : Level) → Set (lsuc a)
  Box a = Σ (Set a) (λ A → Σ A (λ _ → A))

  Carrier : (X : Box a) (Y : Box b) → (fst X → fst Y) → Set _
  Carrier (A , (x , y)) (B , (u , v)) f = A → B

  computes : (X : Box a) (Y : Box b) (f : fst X → fst Y)
           → Carrier X Y f ≡ (fst X → fst Y)
  computes X Y f = refl

-- The witness supplies the family for the pair of projected functions.
-- A family fixed to the right-hand projections would reject the left
-- pair before it could check the witness.
module RedundantProjections (X Y Z : Set) (f : X → Z) (g : Y → Z) where
  open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

  Cone : Set → Set
  Cone A = Σ (Σ (A → X) (λ _ → A → Y))
             (λ p → (x : A) → f (fst p x) ≡ g (snd p x))

  Unique : Set → Set
  Unique A = Σ A (λ x → (y : A) → x ≡ y)

  module _ (P A : Set) (c@((p , q) , s) : Cone P) (d@((h , k) , t) : Cone A) where
    left : (A → P) → Cone A
    left u = ((λ x → p (u x)) , (λ x → q (u x))) , (λ x → s (u x))

    transfer : Unique (Σ (A → P) (λ u → left u ≡ d))
             → Unique (Σ (A → P)
                 (λ u → (((λ x → p (u x)) , (λ x → q (u x))) , (λ x → s (u x)))
                        ≡ ((h , k) , t)))
    transfer w = w
