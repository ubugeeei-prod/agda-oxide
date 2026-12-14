module Example where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

_∨_ _∧_ : Bool → Bool → Bool
true  ∨ b = true
false ∨ b = b
true  ∧ b = b
false ∧ b = false

-- A three-letter alphabet with decidable equality.
data Letter : Set where
  a b c : Letter

_==_ : Letter → Letter → Bool
a == a = true
b == b = true
c == c = true
_ == _ = false

==-sound : ∀ x y → (x == y) ≡ true → x ≡ y
==-sound a a _ = refl
==-sound b b _ = refl
==-sound c c _ = refl
==-sound a b ()
==-sound a c ()
==-sound b a ()
==-sound b c ()
==-sound c a ()
==-sound c b ()

data RE : Set where
  ∅ ε : RE
  lit : Letter → RE
  _+_ _·_ : RE → RE → RE
  _⋆  : RE → RE

infixl 6 _+_
infixl 7 _·_
infix  8 _⋆

-- The language of a regular expression, as an inductive relation.
infix 4 _∈_
data _∈_ : List Letter → RE → Set where
  ε     : [] ∈ ε
  lit   : ∀ {x} → (x ∷ []) ∈ lit x
  left  : ∀ {w r s} → w ∈ r → w ∈ r + s
  right : ∀ {w r s} → w ∈ s → w ∈ r + s
  seq   : ∀ {u v r s} → u ∈ r → v ∈ s → u ++ v ∈ r · s
  nil   : ∀ {r} → [] ∈ r ⋆
  cons  : ∀ {u v r} → u ∈ r → v ∈ r ⋆ → u ++ v ∈ r ⋆

-- Does the language contain the empty word?
nullable : RE → Bool
nullable ∅       = false
nullable ε       = true
nullable (lit _) = false
nullable (r + s) = nullable r ∨ nullable s
nullable (r · s) = nullable r ∧ nullable s
nullable (r ⋆)   = true

when : Bool → RE → RE
when true  r = r
when false r = ∅

-- The Brzozowski derivative: the words w such that x ∷ w is in r.
deriv : Letter → RE → RE
deriv x ∅       = ∅
deriv x ε       = ∅
deriv x (lit y) = when (x == y) ε
deriv x (r + s) = deriv x r + deriv x s
deriv x (r · s) = deriv x r · s + when (nullable r) (deriv x s)
deriv x (r ⋆)   = deriv x r · r ⋆

-- Matching takes one derivative per letter.
matches : RE → List Letter → Bool
matches r []      = nullable r
matches r (x ∷ w) = matches (deriv x r) w

nullable-sound : ∀ r → nullable r ≡ true → [] ∈ r
nullable-sound ∅       ()
nullable-sound ε       p = ε
nullable-sound (lit _) ()
nullable-sound (r + s) p with nullable r | nullable-sound r
... | true  | n = left (n refl)
... | false | n = right (nullable-sound s p)
nullable-sound (r · s) p with nullable r | nullable-sound r
... | true  | n = seq (n refl) (nullable-sound s p)
nullable-sound (r · s) () | false | n
nullable-sound (r ⋆)   p = nil

deriv-sound : ∀ x r {w} → w ∈ deriv x r → x ∷ w ∈ r
deriv-sound x ∅       ()
deriv-sound x ε       ()
deriv-sound x (lit y) p with x == y | ==-sound x y
deriv-sound x (lit y) ε | true | e with e refl
... | refl = lit
deriv-sound x (lit y) () | false | e
deriv-sound x (r + s) (left p)  = left (deriv-sound x r p)
deriv-sound x (r + s) (right p) = right (deriv-sound x s p)
deriv-sound x (r · s) (left (seq p q)) = seq (deriv-sound x r p) q
deriv-sound x (r · s) (right p) with nullable r | nullable-sound r
deriv-sound x (r · s) (right p) | true  | n = seq (n refl) (deriv-sound x s p)
deriv-sound x (r · s) (right ()) | false | n
deriv-sound x (r ⋆)   (seq p q) = cons (deriv-sound x r p) q

-- Soundness: every word the matcher accepts is in the language.
sound : ∀ r w → matches r w ≡ true → w ∈ r
sound r []      p = nullable-sound r p
sound r (x ∷ w) p = deriv-sound x r (sound (deriv x r) w p)

-- Completeness of `nullable`: the empty word is accepted when present.
∨-inl : ∀ {x} y → x ≡ true → x ∨ y ≡ true
∨-inl y refl = refl
∨-inr : ∀ x {y} → y ≡ true → x ∨ y ≡ true
∨-inr true  p = refl
∨-inr false p = p
∧-intro : ∀ {x y} → x ≡ true → y ≡ true → x ∧ y ≡ true
∧-intro refl refl = refl

empty : ∀ {r w} → w ∈ r → w ≡ [] → nullable r ≡ true
empty ε                     e  = refl
empty lit                   ()
empty (left {s = s} p)      e  = ∨-inl (nullable s) (empty p e)
empty (right {r = r} p)     e  = ∨-inr (nullable r) (empty p e)
empty (seq {u = []} p q)    e  = ∧-intro (empty p refl) (empty q e)
empty (seq {u = _ ∷ _} p q) ()
empty nil                   e  = refl
empty (cons p q)            e  = refl
nullable-complete : ∀ r → [] ∈ r → nullable r ≡ true
nullable-complete r p = empty p refl

-- (ab)* accepts abab and rejects aba; acceptance yields a derivation.
ab⋆ : RE
ab⋆ = (lit a · lit b) ⋆

accepts : matches ab⋆ (a ∷ b ∷ a ∷ b ∷ []) ≡ true
accepts = refl

rejects : matches ab⋆ (a ∷ b ∷ a ∷ []) ≡ false
rejects = refl

abab : a ∷ b ∷ a ∷ b ∷ [] ∈ ab⋆
abab = sound ab⋆ _ refl
