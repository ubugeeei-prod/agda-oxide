module regular_expressions where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; suc) renaming (_+_ to _+ᴺ_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Regular expressions matched by Brzozowski derivatives. The derivative
-- of r by a letter x denotes the words w with x ∷ w in r, so a word is
-- matched by taking one derivative per letter and asking whether the
-- result accepts the empty word. Below, the matcher is proved sound and
-- complete for the inductive language of an expression, so membership is
-- decidable. A second derivative simplifies as it goes; it is proved to
-- denote the same languages, and the same theorems then hold for it.

------------------------------------------------------------------------
-- Preliminaries

data ⊥ : Set where

infixr 5 _++_
_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

_∨_ _∧_ : Bool → Bool → Bool
true  ∨ b = true
false ∨ b = b
true  ∧ b = b
false ∧ b = false

-- Logical equivalence, and decisions that carry evidence either way.
infix 2 _⇔_
record _⇔_ (A B : Set) : Set where
  constructor _,_
  field
    to   : A → B
    from : B → A
open _⇔_ using (to; from)

⇔-trans : ∀ {A B C : Set} → A ⇔ B → B ⇔ C → A ⇔ C
⇔-trans p q = (λ m → to q (to p m)) , (λ m → from p (from q m))

data Dec (A : Set) : Set where
  yes : A → Dec A
  no  : (A → ⊥) → Dec A

------------------------------------------------------------------------
-- The alphabet

data Letter : Set where
  a b c : Letter

_==_ : Letter → Letter → Bool
a == a = true
b == b = true
c == c = true
_ == _ = false

==-refl : ∀ x → (x == x) ≡ true
==-refl a = refl
==-refl b = refl
==-refl c = refl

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

------------------------------------------------------------------------
-- Syntax and language

data RE : Set where
  ∅ ε : RE
  lit : Letter → RE
  _+_ _·_ : RE → RE → RE
  _⋆  : RE → RE

infixl 6 _+_ _⊕_
infixl 7 _·_ _⊙_
infix  8 _⋆

-- The language of an expression, as an inductive relation.
infix 4 _∈_
data _∈_ : List Letter → RE → Set where
  ε     : [] ∈ ε
  lit   : ∀ {x} → (x ∷ []) ∈ lit x
  left  : ∀ {w r s} → w ∈ r → w ∈ r + s
  right : ∀ {w r s} → w ∈ s → w ∈ r + s
  seq   : ∀ {u v r s} → u ∈ r → v ∈ s → u ++ v ∈ r · s
  nil   : ∀ {r} → [] ∈ r ⋆
  cons  : ∀ {u v r} → u ∈ r → v ∈ r ⋆ → u ++ v ∈ r ⋆

-- Two expressions are equivalent when they denote the same language.
infix 4 _≈_
_≈_ : RE → RE → Set
r ≈ s = ∀ {w} → (w ∈ r) ⇔ (w ∈ s)

≈-refl : ∀ {r} → r ≈ r
≈-refl = (λ p → p) , (λ p → p)

≈-trans : ∀ {r s t} → r ≈ s → s ≈ t → r ≈ t
≈-trans p q = ⇔-trans p q

------------------------------------------------------------------------
-- Nullability: does the language contain the empty word?

nullable : RE → Bool
nullable ∅       = false
nullable ε       = true
nullable (lit _) = false
nullable (r + s) = nullable r ∨ nullable s
nullable (r · s) = nullable r ∧ nullable s
nullable (r ⋆)   = true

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

∨-inl : ∀ {x} y → x ≡ true → x ∨ y ≡ true
∨-inl y refl = refl

∨-inr : ∀ x {y} → y ≡ true → x ∨ y ≡ true
∨-inr true  p = refl
∨-inr false p = p

∧-intro : ∀ {x y} → x ≡ true → y ≡ true → x ∧ y ≡ true
∧-intro refl refl = refl

-- The index is generalised to any word equal to [], so that the
-- concatenations in `seq` and `cons` can be taken apart.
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

------------------------------------------------------------------------
-- Brzozowski derivatives

when : Bool → RE → RE
when true  r = r
when false r = ∅

when-true : ∀ {b w} r → b ≡ true → w ∈ r → w ∈ when b r
when-true r refl p = p

deriv : Letter → RE → RE
deriv x ∅       = ∅
deriv x ε       = ∅
deriv x (lit y) = when (x == y) ε
deriv x (r + s) = deriv x r + deriv x s
deriv x (r · s) = deriv x r · s + when (nullable r) (deriv x s)
deriv x (r ⋆)   = deriv x r · r ⋆

-- Every word of the derivative extends to a word of the expression.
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

-- Every word of the expression that starts with x continues in the
-- derivative. A concatenation either spends x in its first part, or its
-- first part is empty and x starts the second.
deriv-complete′ : ∀ x r {v w} → v ∈ r → v ≡ x ∷ w → w ∈ deriv x r
deriv-complete′ x ε       ε   ()
deriv-complete′ x (lit y) lit refl = when-true ε (==-refl x) ε
deriv-complete′ x (r + s) (left p)  e = left (deriv-complete′ x r p e)
deriv-complete′ x (r + s) (right p) e = right (deriv-complete′ x s p e)
deriv-complete′ x (r · s) (seq {u = []} p q) e =
  right (when-true (deriv x s) (nullable-complete r p) (deriv-complete′ x s q e))
deriv-complete′ x (r · s) (seq {u = y ∷ u} p q) refl =
  left (seq (deriv-complete′ x r p refl) q)
deriv-complete′ x (r ⋆)   nil ()
deriv-complete′ x (r ⋆)   (cons {u = []} p q) e = deriv-complete′ x (r ⋆) q e
deriv-complete′ x (r ⋆)   (cons {u = y ∷ u} p q) refl =
  seq (deriv-complete′ x r p refl) q

deriv-spec : ∀ x r {w} → (w ∈ deriv x r) ⇔ (x ∷ w ∈ r)
deriv-spec x r = deriv-sound x r , λ p → deriv-complete′ x r p refl

------------------------------------------------------------------------
-- Matching with any correct derivative

-- The matcher and its correctness depend only on this specification of
-- the derivative, so they are stated once for every derivative.
module Matcher (d : Letter → RE → RE)
               (spec : ∀ x r {w} → (w ∈ d x r) ⇔ (x ∷ w ∈ r)) where

  match : RE → List Letter → Bool
  match r []      = nullable r
  match r (x ∷ w) = match (d x r) w

  sound : ∀ r w → match r w ≡ true → w ∈ r
  sound r []      p = nullable-sound r p
  sound r (x ∷ w) p = to (spec x r) (sound (d x r) w p)

  complete : ∀ r w → w ∈ r → match r w ≡ true
  complete r []      p = nullable-complete r p
  complete r (x ∷ w) p = complete (d x r) w (from (spec x r) p)

  correct : ∀ r w → (match r w ≡ true) ⇔ (w ∈ r)
  correct r w = sound r w , complete r w

  false≢true : false ≡ true → ⊥
  false≢true ()

  -- Membership in a regular language is decidable.
  decide : ∀ r w → Dec (w ∈ r)
  decide r w with match r w | sound r w | complete r w
  ... | true  | yes′ | no′ = yes (yes′ refl)
  ... | false | yes′ | no′ = no (λ p → false≢true (no′ p))

module Plain = Matcher deriv deriv-spec

------------------------------------------------------------------------
-- Smart constructors and simplifying derivatives

-- Iterated derivatives of the plain kind keep growing: every step adds
-- unions and concatenations, often with ∅ or ε in them. The smart
-- constructors remove those units and zeros as they build.
-- ∅ is a unit of union on either side.
plus : RE → RE → RE
plus r ∅ = r
plus r s = r + s

_⊕_ : RE → RE → RE
∅ ⊕ s = s
r ⊕ s = plus r s

_⊙_ : RE → RE → RE
∅ ⊙ s = ∅
ε ⊙ s = s
r ⊙ s = r · s

plus-correct : ∀ r s → plus r s ≈ r + s
plus-correct r ∅ = left , λ { (left p) → p ; (right ()) }
plus-correct r ε       = ≈-refl
plus-correct r (lit x) = ≈-refl
plus-correct r (s + t) = ≈-refl
plus-correct r (s · t) = ≈-refl
plus-correct r (s ⋆)   = ≈-refl

⊕-correct : ∀ r s → r ⊕ s ≈ r + s
⊕-correct ∅ s = right , λ { (left ()) ; (right p) → p }
⊕-correct ε       s = plus-correct ε s
⊕-correct (lit x) s = plus-correct (lit x) s
⊕-correct (r + t) s = plus-correct (r + t) s
⊕-correct (r · t) s = plus-correct (r · t) s
⊕-correct (r ⋆)   s = plus-correct (r ⋆) s

⊙-correct : ∀ r s → r ⊙ s ≈ r · s
⊙-correct ∅ s = (λ ()) , λ { (seq () q) }
⊙-correct ε s = (λ p → seq ε p) , λ { (seq ε q) → q }
⊙-correct (lit x) s = ≈-refl
⊙-correct (r + t) s = ≈-refl
⊙-correct (r · t) s = ≈-refl
⊙-correct (r ⋆)   s = ≈-refl

-- Equivalence is a congruence for the constructors that derivatives use.
+-cong : ∀ {r r′ s s′} → r ≈ r′ → s ≈ s′ → r + s ≈ r′ + s′
+-cong p q =
  (λ { (left m) → left (to p m) ; (right m) → right (to q m) }) ,
  (λ { (left m) → left (from p m) ; (right m) → right (from q m) })

·-cong : ∀ {r r′ s} → r ≈ r′ → r · s ≈ r′ · s
·-cong p = (λ { (seq m n) → seq (to p m) n }) , (λ { (seq m n) → seq (from p m) n })

when-cong : ∀ b {r r′} → r ≈ r′ → when b r ≈ when b r′
when-cong true  p = p
when-cong false p = ≈-refl

δ : Letter → RE → RE
δ x ∅       = ∅
δ x ε       = ∅
δ x (lit y) = when (x == y) ε
δ x (r + s) = δ x r ⊕ δ x s
δ x (r · s) = δ x r ⊙ s ⊕ when (nullable r) (δ x s)
δ x (r ⋆)   = δ x r ⊙ r ⋆

-- The simplifying derivative denotes the same language as the plain one.
δ≈deriv : ∀ x r → δ x r ≈ deriv x r
δ≈deriv x ∅       = ≈-refl
δ≈deriv x ε       = ≈-refl
δ≈deriv x (lit y) = ≈-refl
δ≈deriv x (r + s) = ≈-trans (⊕-correct (δ x r) (δ x s)) (+-cong (δ≈deriv x r) (δ≈deriv x s))
δ≈deriv x (r · s) =
  ≈-trans (⊕-correct (δ x r ⊙ s) (when (nullable r) (δ x s)))
    (+-cong (≈-trans (⊙-correct (δ x r) s) (·-cong (δ≈deriv x r)))
            (when-cong (nullable r) (δ≈deriv x s)))
δ≈deriv x (r ⋆) = ≈-trans (⊙-correct (δ x r) (r ⋆)) (·-cong (δ≈deriv x r))

δ-spec : ∀ x r {w} → (w ∈ δ x r) ⇔ (x ∷ w ∈ r)
δ-spec x r = ⇔-trans (δ≈deriv x r) (deriv-spec x r)

module Simplifying = Matcher δ δ-spec

------------------------------------------------------------------------
-- Examples

ab⋆ : RE
ab⋆ = (lit a · lit b) ⋆

-- Both matchers accept abab and reject aba.
accepts : Plain.match ab⋆ (a ∷ b ∷ a ∷ b ∷ []) ≡ true
accepts = refl

rejects : Simplifying.match ab⋆ (a ∷ b ∷ a ∷ []) ≡ false
rejects = refl

-- Acceptance yields a derivation in the language.
abab : a ∷ b ∷ a ∷ b ∷ [] ∈ ab⋆
abab = Simplifying.sound ab⋆ _ refl

-- A derivation yields acceptance, here for (a + b)⋆ · c.
any-then-c : RE
any-then-c = (lit a + lit b) ⋆ · lit c

bac : b ∷ a ∷ c ∷ [] ∈ any-then-c
bac = seq (cons (right lit) (cons (left lit) nil)) lit

bac-accepted : Plain.match any-then-c (b ∷ a ∷ c ∷ []) ≡ true
bac-accepted = Plain.complete any-then-c _ bac

-- The simplifying derivative stays small. After the four letters of
-- abab, the plain derivative of (ab)⋆ has grown to 35 constructors; the
-- simplifying one is (ab)⋆ again.
size : RE → Nat
size ∅       = 1
size ε       = 1
size (lit _) = 1
size (r + s) = suc (size r +ᴺ size s)
size (r · s) = suc (size r +ᴺ size s)
size (r ⋆)   = suc (size r)

derivs : (Letter → RE → RE) → RE → List Letter → RE
derivs d r []      = r
derivs d r (x ∷ w) = derivs d (d x r) w

plain-size : size (derivs deriv ab⋆ (a ∷ b ∷ a ∷ b ∷ [])) ≡ 35
plain-size = refl

simplified : derivs δ ab⋆ (a ∷ b ∷ a ∷ b ∷ []) ≡ ab⋆
simplified = refl
