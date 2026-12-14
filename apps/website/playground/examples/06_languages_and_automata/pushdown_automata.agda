module pushdown_automata where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Pushdown automata and the languages they accept.
--
-- 1. A hand-written automaton for balanced brackets of two kinds, proved
--    sound and complete for Dyck words and for their grammar.
-- 2. Deterministic finite automata, closed under complement, union and
--    intersection.
-- 3. Deterministic pushdown automata as data: a transition function on
--    the state, the input letter and the top of the stack. The bracket
--    automaton is an instance, and its generic run agrees with (1).
-- 4. Pushdown languages are closed under intersection with regular
--    languages: the product of a pushdown and a finite automaton accepts
--    exactly the words both accept.

------------------------------------------------------------------------
-- Preliminaries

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

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

------------------------------------------------------------------------
-- 1. Balanced brackets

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

_∧_ _∨_ : Bool → Bool → Bool
true  ∧ b = b
false ∧ b = false
true  ∨ b = true
false ∨ b = b

not : Bool → Bool
not true  = false
not false = true

∧-left : ∀ a {b} → a ∧ b ≡ true → a ≡ true
∧-left true  p = refl
∧-left false ()

∧-right : ∀ a {b} → a ∧ b ≡ true → b ≡ true
∧-right true  p = p
∧-right false ()

-- The pushdown automaton. Its stack holds the kinds of the unclosed
-- brackets; it accepts when the input ends with an empty stack.
empty? : ∀ {A : Set} → List A → Bool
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

------------------------------------------------------------------------
-- 2. Deterministic finite automata

record DFA (A : Set) : Set₁ where
  field
    State : Set
    start : State
    next  : State → A → State
    final : State → Bool

runD : ∀ {A} (D : DFA A) → DFA.State D → List A → Bool
runD D q []      = DFA.final D q
runD D q (x ∷ w) = runD D (DFA.next D q x) w

acceptsD : ∀ {A} → DFA A → List A → Bool
acceptsD D = runD D (DFA.start D)

-- Swapping final and other states accepts the complement.
complement : ∀ {A} → DFA A → DFA A
complement D = record
  { State = DFA.State D
  ; start = DFA.start D
  ; next  = DFA.next D
  ; final = λ q → not (DFA.final D q)
  }

complement-correct : ∀ {A} (D : DFA A) q w →
  runD (complement D) q w ≡ not (runD D q w)
complement-correct D q []      = refl
complement-correct D q (x ∷ w) = complement-correct D (DFA.next D q x) w

-- Running two automata in lockstep, a word is accepted when the final
-- flags of both runs combine to true: ∧ gives intersection, ∨ union.
lockstep : ∀ {A} → (Bool → Bool → Bool) → DFA A → DFA A → DFA A
lockstep f D E = record
  { State = DFA.State D × DFA.State E
  ; start = DFA.start D , DFA.start E
  ; next  = λ q x → DFA.next D (fst q) x , DFA.next E (snd q) x
  ; final = λ q → f (DFA.final D (fst q)) (DFA.final E (snd q))
  }

lockstep-correct : ∀ {A} f (D E : DFA A) p q w →
  runD (lockstep f D E) (p , q) w ≡ f (runD D p w) (runD E q w)
lockstep-correct f D E p q []      = refl
lockstep-correct f D E p q (x ∷ w) =
  lockstep-correct f D E (DFA.next D p x) (DFA.next E q x) w

intersection : ∀ {A} (D E : DFA A) w →
  acceptsD (lockstep _∧_ D E) w ≡ (acceptsD D w ∧ acceptsD E w)
intersection D E = lockstep-correct _∧_ D E (DFA.start D) (DFA.start E)

union : ∀ {A} (D E : DFA A) w →
  acceptsD (lockstep _∨_ D E) w ≡ (acceptsD D w ∨ acceptsD E w)
union D E = lockstep-correct _∨_ D E (DFA.start D) (DFA.start E)

------------------------------------------------------------------------
-- 3. Deterministic pushdown automata

-- A transition reads the state, the input letter and the top of the
-- stack (nothing when the stack is empty). It either rejects, or moves
-- to a state and replaces the top by a word of stack symbols, leftmost
-- on top. Acceptance looks at the last state and whether the stack is
-- empty.
record DPDA (A : Set) : Set₁ where
  field
    State Symbol : Set
    start  : State
    step   : State → A → Maybe Symbol → Maybe (State × List Symbol)
    accept : State → Bool → Bool

-- Replace the top of the stack by the pushed word.
below : ∀ {Q G : Set} → List G → Maybe (Q × List G) → Maybe (Q × List G)
below rest nothing         = nothing
below rest (just (q , w))  = just (q , w ++ rest)

move : ∀ {A} (P : DPDA A) → DPDA.State P → A → List (DPDA.Symbol P) →
       Maybe (DPDA.State P × List (DPDA.Symbol P))
move P q x []      = DPDA.step P q x nothing
move P q x (g ∷ s) = below s (DPDA.step P q x (just g))

runP : ∀ {A} (P : DPDA A) → DPDA.State P → List (DPDA.Symbol P) → List A → Bool
resume : ∀ {A} (P : DPDA A) → Maybe (DPDA.State P × List (DPDA.Symbol P)) →
         List A → Bool

runP P q s []      = DPDA.accept P q (empty? s)
runP P q s (x ∷ w) = resume P (move P q x s) w

resume P nothing        w = false
resume P (just (q , s)) w = runP P q s w

acceptsP : ∀ {A} → DPDA A → List A → Bool
acceptsP P = runP P (DPDA.start P) []

-- The bracket automaton has a single state and pushes the kind of each
-- open bracket. A close bracket pops a matching kind, or rejects.
guard : ∀ {X : Set} → Bool → X → Maybe X
guard true  x = just x
guard false x = nothing

bracket-step : ⊤ → Bracket → Maybe Kind → Maybe (⊤ × List Kind)
bracket-step _ (opn k) nothing  = just (tt , k ∷ [])
bracket-step _ (opn k) (just j) = just (tt , k ∷ j ∷ [])
bracket-step _ (cls k) nothing  = nothing
bracket-step _ (cls k) (just j) = guard (same k j) (tt , [])

brackets : DPDA Bracket
brackets = record
  { State  = ⊤
  ; Symbol = Kind
  ; start  = tt
  ; step   = bracket-step
  ; accept = λ _ e → e
  }

-- The generic run of `brackets` is the hand-written `run`.
generic : ∀ s w → runP brackets tt s w ≡ run s w
generic s       []          = refl
generic []      (opn k ∷ w) = generic (k ∷ []) w
generic (j ∷ s) (opn k ∷ w) = generic (k ∷ j ∷ s) w
generic []      (cls k ∷ w) = refl
generic (j ∷ s) (cls k ∷ w) = popped (same k j)
  where
    popped : ∀ b → resume brackets (below s (guard b (tt , []))) w ≡ (b ∧ run s w)
    popped true  = generic s w
    popped false = refl

-- So the data-described automaton accepts exactly the Dyck words.
brackets-sound : ∀ w → acceptsP brackets w ≡ true → Dyck w
brackets-sound w p = accepted-dyck w (trans (sym (generic [] w)) p)

brackets-complete : ∀ {w} → Dyck w → acceptsP brackets w ≡ true
brackets-complete {w} d = trans (generic [] w) (dyck-accepted d)

------------------------------------------------------------------------
-- 4. Intersection with a regular language

-- The product runs the finite automaton alongside the pushdown one. The
-- stack is the pushdown automaton's; the finite state rides along.
tag : ∀ {Q S G : Set} → S → Maybe (Q × List G) → Maybe ((Q × S) × List G)
tag d nothing        = nothing
tag d (just (q , w)) = just ((q , d) , w)

_⊗_ : ∀ {A} → DPDA A → DFA A → DPDA A
P ⊗ D = record
  { State  = DPDA.State P × DFA.State D
  ; Symbol = DPDA.Symbol P
  ; start  = DPDA.start P , DFA.start D
  ; step   = λ q x top → tag (DFA.next D (snd q) x) (DPDA.step P (fst q) x top)
  ; accept = λ q e → DPDA.accept P (fst q) e ∧ DFA.final D (snd q)
  }

below-tag : ∀ {Q S G : Set} (s : List G) (d : S) (m : Maybe (Q × List G)) →
  below s (tag d m) ≡ tag d (below s m)
below-tag s d nothing        = refl
below-tag s d (just (q , w)) = refl

move-⊗ : ∀ {A} (P : DPDA A) (D : DFA A) q d x s →
  move (P ⊗ D) (q , d) x s ≡ tag (DFA.next D d x) (move P q x s)
move-⊗ P D q d x []      = refl
move-⊗ P D q d x (g ∷ s) = below-tag s (DFA.next D d x) (DPDA.step P q x (just g))

product : ∀ {A} (P : DPDA A) (D : DFA A) q d s w →
  runP (P ⊗ D) (q , d) s w ≡ (runP P q s w ∧ runD D d w)
product P D q d s []      = refl
product P D q d s (x ∷ w) =
  trans (cong (λ m → resume (P ⊗ D) m w) (move-⊗ P D q d x s))
        (resumed (move P q x s))
  where
    resumed : ∀ m → resume (P ⊗ D) (tag (DFA.next D d x) m) w
                  ≡ (resume P m w ∧ runD D (DFA.next D d x) w)
    resumed nothing          = refl
    resumed (just (q′ , s′)) = product P D q′ (DFA.next D d x) s′ w

intersect : ∀ {A} (P : DPDA A) (D : DFA A) w →
  acceptsP (P ⊗ D) w ≡ (acceptsP P w ∧ acceptsD D w)
intersect P D = product P D (DPDA.start P) (DFA.start D) []

-- Example: the words that use round brackets only form a regular
-- language. Intersected with the Dyck words, it gives balanced round
-- brackets, still recognised by a deterministic pushdown automaton.
round-step : Bool → Bracket → Bool
round-step q (opn round)  = q
round-step q (cls round)  = q
round-step q (opn square) = false
round-step q (cls square) = false

round-only : DFA Bracket
round-only = record { State = Bool ; start = true ; next = round-step ; final = λ q → q }

round-dyck : DPDA Bracket
round-dyck = brackets ⊗ round-only

round-dyck-sound : ∀ w → acceptsP round-dyck w ≡ true → Dyck w
round-dyck-sound w p =
  brackets-sound w (∧-left (acceptsP brackets w) (trans (sym (intersect brackets round-only w)) p))

nested : acceptsP round-dyck (opn round ∷ opn round ∷ cls round ∷ cls round ∷ []) ≡ true
nested = refl

mixed : acceptsP round-dyck (opn round ∷ opn square ∷ cls square ∷ cls round ∷ []) ≡ false
mixed = refl
