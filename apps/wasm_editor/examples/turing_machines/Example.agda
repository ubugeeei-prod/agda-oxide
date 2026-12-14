module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

infixr 5 _++_
_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- Tape symbols: blank, zero, and one.
data Sym : Set where
  ␣ O I : Sym

data Dir : Set where
  L R : Dir

-- A tape is a zipper: the cells to the left (nearest first), the cell
-- under the head, and the cells to the right. Both ends are blank forever.
record Tape : Set where
  constructor tape
  field
    left  : List Sym
    here  : Sym
    right : List Sym

-- Put the head on the first cell of `r`, or on a fresh blank.
focus : List Sym → List Sym → Tape
focus l []      = tape l ␣ []
focus l (x ∷ r) = tape l x r

move : Dir → Tape → Tape
move R (tape l h r)       = focus (h ∷ l) r
move L (tape [] h r)      = tape [] ␣ (h ∷ r)
move L (tape (x ∷ l) h r) = tape l x (h ∷ r)

-- What a transition does: the next state, the symbol written, the move.
record Action (Q : Set) : Set where
  constructor act
  field
    next  : Q
    write : Sym
    dir   : Dir

record Config (Q : Set) : Set where
  constructor ⟨_,_⟩
  field
    state : Q
    cells : Tape

-- A machine is a partial transition function; a missing transition halts.
-- `run n` performs at most n steps.
run : ∀ {Q} → Nat → (Q → Sym → Maybe (Action Q)) → Config Q → Config Q
run zero    δ c = c
run (suc n) δ ⟨ q , tape l h r ⟩ with δ q h
... | nothing          = ⟨ q , tape l h r ⟩
... | just (act q′ w d) = run n δ ⟨ q′ , move d (tape l w r) ⟩

-- The unary incrementer walks right over the ones and turns the first
-- blank into a one.
data Unary : Set where
  scan done : Unary

inc : Unary → Sym → Maybe (Action Unary)
inc scan I = just (act scan I R)
inc scan ␣ = just (act done I R)
inc scan O = nothing
inc done _ = nothing

ones : Nat → List Sym
ones zero    = []
ones (suc n) = I ∷ ones n

ones-shift : ∀ n l → ones n ++ I ∷ l ≡ I ∷ (ones n ++ l)
ones-shift zero    l = refl
ones-shift (suc n) l = cong (I ∷_) (ones-shift n l)

-- After n + 1 steps over n ones, the machine has halted with n + 1 ones
-- to its left, whatever was already written there.
scans : ∀ n l → run (suc n) inc ⟨ scan , focus l (ones n) ⟩
              ≡ ⟨ done , focus (ones (suc n) ++ l) [] ⟩
scans zero    l = refl
scans (suc n) l =
  trans (scans n (I ∷ l)) (cong (λ v → ⟨ done , focus (I ∷ v) [] ⟩) (ones-shift n l))

++-[] : ∀ {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-[] []       = refl
++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

increments : ∀ n → run (suc n) inc ⟨ scan , focus [] (ones n) ⟩
                 ≡ ⟨ done , focus (ones (suc n)) [] ⟩
increments n = trans (scans n []) (cong (λ v → ⟨ done , focus v [] ⟩) (++-[] (ones (suc n))))

-- A halted machine stays put, so extra fuel changes nothing.
halted : ∀ k t → run k inc ⟨ done , t ⟩ ≡ ⟨ done , t ⟩
halted zero    t = refl
halted (suc k) t = refl

-- Binary increment, most significant bit first: walk to the right end,
-- then carry leftwards.
data Binary : Set where
  seek carry stop : Binary

succ : Binary → Sym → Maybe (Action Binary)
succ seek  ␣ = just (act carry ␣ L)
succ seek  b = just (act seek b R)
succ carry I = just (act carry O L)
succ carry _ = just (act stop I R)
succ stop  _ = nothing

-- The non-blank contents of a tape, read left to right.
contents : Tape → List Sym
contents (tape l h r) = drop (reverse l (h ∷ r))
  where
    reverse : List Sym → List Sym → List Sym
    reverse []      acc = acc
    reverse (x ∷ l) acc = reverse l (x ∷ acc)
    drop : List Sym → List Sym
    drop []       = []
    drop (␣ ∷ xs) = drop xs
    drop (x ∷ xs) = x ∷ drop xs

binary : List Sym → List Sym
binary w = contents (Config.cells (run 20 succ ⟨ seek , focus [] w ⟩))

eleven : binary (I ∷ O ∷ I ∷ I ∷ []) ≡ I ∷ I ∷ O ∷ O ∷ []
eleven = refl

seven : binary (I ∷ I ∷ I ∷ []) ≡ I ∷ O ∷ O ∷ O ∷ []
seven = refl
