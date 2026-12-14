module Example where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

subst : ∀ {A : Set} (P : A → Set) {x y} → x ≡ y → P x → P y
subst P refl p = p

infixr 5 _++_
_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

++-assoc : ∀ {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

-- Two kinds of brackets: ( ) and [ ].
data Kind : Set where
  round square : Kind

data Bracket : Set where
  opn cls : Kind → Bracket

same : Kind → Kind → Bool
same round  round  = true
same square square = true
same _      _      = false

same-refl : ∀ k → same k k ≡ true
same-refl round  = refl
same-refl square = refl

same-sound : ∀ k j → same k j ≡ true → k ≡ j
same-sound round  round  _ = refl
same-sound square square _ = refl
same-sound round  square ()
same-sound square round  ()

_∧_ : Bool → Bool → Bool
true  ∧ b = b
false ∧ b = false

∧-left : ∀ a {b} → a ∧ b ≡ true → a ≡ true
∧-left true  p = refl
∧-left false ()

∧-right : ∀ a {b} → a ∧ b ≡ true → b ≡ true
∧-right true  p = p
∧-right false ()

-- The pushdown automaton. Its stack holds the kinds of the unclosed
-- brackets; it accepts when the input ends with an empty stack.
empty? : List Kind → Bool
empty? []      = true
empty? (_ ∷ _) = false

run : List Kind → List Bracket → Bool
run stack   []          = empty? stack
run stack   (opn k ∷ w) = run (k ∷ stack) w
run []      (cls k ∷ w) = false
run (j ∷ s) (cls k ∷ w) = same k j ∧ run s w

-- Dyck words: start empty and insert a matched pair anywhere.
data Dyck : List Bracket → Set where
  empty  : Dyck []
  insert : ∀ u w k → Dyck (u ++ w) → Dyck (u ++ opn k ∷ cls k ∷ w)

-- The open brackets that a stack stands for, outermost first.
plug : List Kind → List Bracket
plug []      = []
plug (k ∷ s) = plug s ++ opn k ∷ []

-- Soundness: whatever the automaton accepts from a stack, prefixed by
-- the brackets on that stack, is a Dyck word.
sound : ∀ stack w → run stack w ≡ true → Dyck (plug stack ++ w)
sound []      []          p = empty
sound (_ ∷ _) []          ()
sound stack   (opn k ∷ w) p =
  subst Dyck (++-assoc (plug stack) (opn k ∷ []) w) (sound (k ∷ stack) w p)
sound []      (cls k ∷ w) ()
sound (j ∷ s) (cls k ∷ w) p with same-sound k j (∧-left (same k j) p)
... | refl = subst Dyck (sym (++-assoc (plug s) (opn k ∷ []) (cls k ∷ w)))
  (insert (plug s) w k (sound s w (∧-right (same k j) p)))

accepted-dyck : ∀ w → run [] w ≡ true → Dyck w
accepted-dyck = sound []

-- Inserting a matched pair never changes the automaton's answer.
pair : ∀ u stack w k → run stack (u ++ opn k ∷ cls k ∷ w) ≡ run stack (u ++ w)
pair []          stack   w k = cong (_∧ run stack w) (same-refl k)
pair (opn j ∷ u) stack   w k = pair u (j ∷ stack) w k
pair (cls j ∷ u) []      w k = refl
pair (cls j ∷ u) (i ∷ s) w k = cong (same j i ∧_) (pair u s w k)

dyck-accepted : ∀ {w} → Dyck w → run [] w ≡ true
dyck-accepted empty            = refl
dyck-accepted (insert u w k d) = trans (pair u [] w k) (dyck-accepted d)

-- The context-free grammar S → ε | ( S ) | [ S ] | S S.
data S : List Bracket → Set where
  ε    : S []
  wrap : ∀ k {s} → S s → S (opn k ∷ s ++ cls k ∷ [])
  _·_  : ∀ {s t} → S s → S t → S (s ++ t)

-- A word of the grammar leaves the stack as it found it.
balanced : ∀ {s} → S s → ∀ stack w → run stack (s ++ w) ≡ run stack w
balanced ε         stack w = refl
balanced (wrap k {s} d) stack w =
  trans (cong (run (k ∷ stack)) (++-assoc s (cls k ∷ []) w))
    (trans (balanced d (k ∷ stack) (cls k ∷ w)) (cong (_∧ run stack w) (same-refl k)))
balanced (_·_ {s} {t} d e) stack w =
  trans (cong (run stack) (++-assoc s t w)) (trans (balanced d stack (t ++ w)) (balanced e stack w))

++-[] : ∀ {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-[] []       = refl
++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

complete : ∀ {s} → S s → run [] s ≡ true
complete {s} d = subst (λ v → run [] v ≡ true) (++-[] s) (balanced d [] [])

-- Every word of the grammar is therefore a Dyck word.
grammar-dyck : ∀ {s} → S s → Dyck s
grammar-dyck {s} d = accepted-dyck s (complete d)

-- Concrete runs: "([])[]" is accepted and "([)]" is rejected.
accepts : run [] (opn round ∷ opn square ∷ cls square ∷ cls round ∷ opn square ∷ cls square ∷ [])
        ≡ true
accepts = refl

rejects : run [] (opn round ∷ opn square ∷ cls round ∷ cls square ∷ []) ≡ false
rejects = refl
