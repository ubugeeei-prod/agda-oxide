module turing_machines where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Turing machines over a three-symbol tape, run with a step budget.
--
-- 1. Tapes as zippers, machines as partial transition functions, and a
--    run that performs at most n steps.
-- 2. A unary incrementer, proved correct for every input.
-- 3. A binary incrementer, proved correct for every input: it halts
--    after a number of steps linear in the input, and the tape then holds
--    the numeral of the input's value plus one.

------------------------------------------------------------------------
-- Preliminaries

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

infixr 5 _++_
_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

------------------------------------------------------------------------
-- 1. Tapes and machines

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

------------------------------------------------------------------------
-- 2. A unary incrementer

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

------------------------------------------------------------------------
-- 3. A binary incrementer

-- Binary numerals as bit lists. Written on the tape, the most
-- significant bit comes first; for arithmetic the least significant bit
-- comes first, as in `value`.
data Bit : Set where
  o i : Bit

sym : Bit → Sym
sym o = O
sym i = I

map : ∀ {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

-- Reversal onto an accumulator: `onto l acc` puts l, reversed, before acc.
onto : ∀ {A : Set} → List A → List A → List A
onto []      acc = acc
onto (x ∷ l) acc = onto l (x ∷ acc)

reverse : ∀ {A : Set} → List A → List A
reverse l = onto l []

map-onto : ∀ {A B : Set} (f : A → B) l acc → onto (map f l) (map f acc) ≡ map f (onto l acc)
map-onto f []      acc = refl
map-onto f (x ∷ l) acc = map-onto f l (x ∷ acc)

length : ∀ {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

-- The value of a least-significant-first numeral, and its successor.
value : List Bit → Nat
value []       = 0
value (o ∷ bs) = value bs + value bs
value (i ∷ bs) = suc (value bs + value bs)

increment : List Bit → List Bit
increment []       = i ∷ []
increment (o ∷ bs) = i ∷ bs
increment (i ∷ bs) = o ∷ increment bs

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

increment-value : ∀ bs → value (increment bs) ≡ suc (value bs)
increment-value []       = refl
increment-value (o ∷ bs) = refl
increment-value (i ∷ bs) rewrite increment-value bs = cong suc (+-suc (value bs) (value bs))

-- The machine: walk right to the blank after the numeral, step back,
-- turn trailing ones into zeros and the first zero (or the blank before
-- the numeral) into a one.
data Binary : Set where
  seek carry stop : Binary

succ : Binary → Sym → Maybe (Action Binary)
succ seek  ␣ = just (act carry ␣ L)
succ seek  b = just (act seek b R)
succ carry I = just (act carry O L)
succ carry _ = just (act stop I R)
succ stop  _ = nothing

-- Every cell from the left end to the right end, left to right.
cells : Tape → List Sym
cells (tape l h r) = onto l (h ∷ r)

-- Phase 1. Seeking crosses the numeral one step per bit. The budget is
-- split as the steps this phase takes plus whatever remains.
seeking : ∀ w l k → run (length w + k) succ ⟨ seek , focus l (map sym w) ⟩
                  ≡ run k succ ⟨ seek , tape (onto (map sym w) l) ␣ [] ⟩
seeking []      l k = refl
seeking (o ∷ w) l k = seeking w (O ∷ l) k
seeking (i ∷ w) l k = seeking w (I ∷ l) k

-- Phase 2. The head is on bit b of a least-significant-first numeral
-- b ∷ bs, with bs to its left (nearest first) and `right` already done.
-- Past the most significant bit it reads a blank.
carrying : List Bit → List Sym → Tape
carrying []       right = tape [] ␣ right
carrying (b ∷ bs) right = tape (map sym bs) (sym b) right

-- Stepping back from the blank after the numeral starts the carry.
turn : ∀ bs → move L (tape (map sym bs) ␣ []) ≡ carrying bs (␣ ∷ [])
turn []       = refl
turn (b ∷ bs) = refl

-- Where the carry stops, and how many steps it takes.
result : List Bit → List Sym → Tape
result []       right = focus (I ∷ []) right
result (o ∷ bs) right = focus (I ∷ map sym bs) right
result (i ∷ bs) right = result bs (O ∷ right)

carries : List Bit → Nat
carries (i ∷ bs) = suc (carries bs)
carries _        = 1

step-left : ∀ bs right → move L (tape (map sym bs) O right) ≡ carrying bs (O ∷ right)
step-left []       right = refl
step-left (b ∷ bs) right = refl

carry-phase : ∀ bs right k → run (carries bs + k) succ ⟨ carry , carrying bs right ⟩
                           ≡ run k succ ⟨ stop , result bs right ⟩
carry-phase []       right k = refl
carry-phase (o ∷ bs) right k = refl
carry-phase (i ∷ bs) right k =
  trans (cong (λ t → run (carries bs + k) succ ⟨ carry , t ⟩) (step-left bs right))
        (carry-phase bs (O ∷ right) k)

-- Phase 3. Nothing leaves the stop state.
stays : ∀ k t → run k succ ⟨ stop , t ⟩ ≡ ⟨ stop , t ⟩
stays zero    t = refl
stays (suc k) t = refl

-- The tape after the carry holds the incremented numeral, most
-- significant bit first, followed by the cells already passed.
result-cells : ∀ bs y ys → cells (result bs (y ∷ ys)) ≡ onto (map sym (increment bs)) (y ∷ ys)
result-cells []       y ys = refl
result-cells (o ∷ bs) y ys = refl
result-cells (i ∷ bs) y ys = result-cells bs O (y ∷ ys)

-- The budget the machine needs: seek, turn, carry.
budget : List Bit → Nat
budget w = length w + suc (carries (reverse w))

-- Correctness for every numeral w, written most significant bit first,
-- and for every budget of at least `budget w` steps: the machine halts,
-- and its tape reads the reversal of `increment (reverse w)`, the
-- numeral of value + 1, followed by one blank.
binary-correct : ∀ w k →
  run (budget w + k) succ ⟨ seek , focus [] (map sym w) ⟩
    ≡ ⟨ stop , result (reverse w) (␣ ∷ []) ⟩
binary-correct w k =
  trans (cong (λ n → run n succ ⟨ seek , focus [] (map sym w) ⟩)
              (+-assoc (length w) (suc (carries (reverse w))) k))
  (trans (seeking w [] (suc (carries (reverse w) + k)))
  (trans (cong (λ l → run (suc (carries (reverse w) + k)) succ ⟨ seek , tape l ␣ [] ⟩)
               (map-onto sym w []))
  (trans (cong (λ t → run (carries (reverse w) + k) succ ⟨ carry , t ⟩) (turn (reverse w)))
  (trans (carry-phase (reverse w) (␣ ∷ []) k)
         (stays k (result (reverse w) (␣ ∷ [])))))))
  where
    +-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
    +-assoc zero    b c = refl
    +-assoc (suc a) b c = cong suc (+-assoc a b c)

output : ∀ w → cells (result (reverse w) (␣ ∷ []))
             ≡ onto (map sym (increment (reverse w))) (␣ ∷ [])
output w = result-cells (reverse w) ␣ []

-- The output numeral has the next value.
next-value : ∀ w → value (increment (reverse w)) ≡ suc (value (reverse w))
next-value w = increment-value (reverse w)

-- The budget is linear: at most twice the length plus two.
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

carries-bound : ∀ bs → carries bs ≤ suc (length bs)
carries-bound []       = s≤s z≤n
carries-bound (o ∷ bs) = s≤s z≤n
carries-bound (i ∷ bs) = s≤s (carries-bound bs)

-- Concrete runs: 1011 becomes 1100, and 111 becomes 1000.
contents : List Sym → List Sym
contents []       = []
contents (␣ ∷ xs) = contents xs
contents (x ∷ xs) = x ∷ contents xs

binary : List Bit → List Sym
binary w = contents (cells (Config.cells (run (budget w) succ ⟨ seek , focus [] (map sym w) ⟩)))

eleven : binary (i ∷ o ∷ i ∷ i ∷ []) ≡ I ∷ I ∷ O ∷ O ∷ []
eleven = refl

seven : binary (i ∷ i ∷ i ∷ []) ≡ I ∷ O ∷ O ∷ O ∷ []
seven = refl
