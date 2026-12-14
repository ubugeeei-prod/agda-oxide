module virtual_machine where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _-_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A register machine: its instruction set, a step function, the same
-- semantics as an inductive relation, and a program verified for all
-- inputs.
--
-- Proved: the step function and the step relation agree in both
-- directions; hence the relation is deterministic, and a run that halts
-- has exactly one final state. The multiplication program halts on every
-- input `a`, `b` with `a * b` in its result register, by a loop invariant
-- proved by induction on the counter. A fuel-bounded interpreter is proved
-- sound against the relation. Computed only: concrete runs.

data ⊥ : Set where

-- Four registers and the machine's instructions. Jump targets are absolute
-- addresses into the program.
data Reg : Set where
  r0 r1 r2 r3 : Reg

data Instr : Set where
  const : Reg → Nat → Instr          -- d := n
  add   : Reg → Reg → Reg → Instr    -- d := a + b
  sub   : Reg → Reg → Reg → Instr    -- d := a ∸ b, truncated at zero
  dec   : Reg → Instr                -- d := d ∸ 1
  jmp   : Nat → Instr                -- pc := k
  jz    : Reg → Nat → Instr          -- if r = 0 then pc := k
  halt  : Instr

Program : Set
Program = List Instr

record Regs : Set where
  constructor regs
  field
    v0 v1 v2 v3 : Nat

get : Reg → Regs → Nat
get r0 (regs a b c d) = a
get r1 (regs a b c d) = b
get r2 (regs a b c d) = c
get r3 (regs a b c d) = d

set : Reg → Nat → Regs → Regs
set r0 n (regs a b c d) = regs n b c d
set r1 n (regs a b c d) = regs a n c d
set r2 n (regs a b c d) = regs a b n d
set r3 n (regs a b c d) = regs a b c n

record State : Set where
  constructor state
  field
    pc  : Nat
    reg : Regs

fetch : Program → Nat → Maybe Instr
fetch []       _       = nothing
fetch (i ∷ is) zero    = just i
fetch (i ∷ is) (suc k) = fetch is k

------------------------------------------------------------------------
-- The step function. The machine stops at `halt` and when the program
-- counter leaves the program.

data Step : Set where
  next : State → Step
  stop : Step

exec : Instr → Nat → Regs → Step
exec (const d n) pc rs = next (state (suc pc) (set d n rs))
exec (add d a b) pc rs = next (state (suc pc) (set d (get a rs + get b rs) rs))
exec (sub d a b) pc rs = next (state (suc pc) (set d (get a rs - get b rs) rs))
exec (dec d)     pc rs = next (state (suc pc) (set d (get d rs - 1) rs))
exec (jmp k)     pc rs = next (state k rs)
exec (jz r k)    pc rs with get r rs
... | zero  = next (state k rs)
... | suc _ = next (state (suc pc) rs)
exec halt        pc rs = stop

step : Program → State → Step
step p (state pc rs) with fetch p pc
... | nothing = stop
... | just i  = exec i pc rs

------------------------------------------------------------------------
-- The same semantics as a relation, one rule per instruction.

data _⊢_⟶_ (p : Program) : State → State → Set where
  const : ∀ {pc rs d n} → fetch p pc ≡ just (const d n) →
          p ⊢ state pc rs ⟶ state (suc pc) (set d n rs)
  add   : ∀ {pc rs d a b} → fetch p pc ≡ just (add d a b) →
          p ⊢ state pc rs ⟶ state (suc pc) (set d (get a rs + get b rs) rs)
  sub   : ∀ {pc rs d a b} → fetch p pc ≡ just (sub d a b) →
          p ⊢ state pc rs ⟶ state (suc pc) (set d (get a rs - get b rs) rs)
  dec   : ∀ {pc rs d} → fetch p pc ≡ just (dec d) →
          p ⊢ state pc rs ⟶ state (suc pc) (set d (get d rs - 1) rs)
  jmp   : ∀ {pc rs k} → fetch p pc ≡ just (jmp k) →
          p ⊢ state pc rs ⟶ state k rs
  jz-zero : ∀ {pc rs r k} → fetch p pc ≡ just (jz r k) → get r rs ≡ zero →
          p ⊢ state pc rs ⟶ state k rs
  jz-suc  : ∀ {pc rs r k m} → fetch p pc ≡ just (jz r k) → get r rs ≡ suc m →
          p ⊢ state pc rs ⟶ state (suc pc) rs

infix 3 _⊢_⟶_ _⊢_⟶*_

-- Every rule is a step of the function …
sound : ∀ {p s s′} → p ⊢ s ⟶ s′ → step p s ≡ next s′
sound (const e)     rewrite e = refl
sound (add e)       rewrite e = refl
sound (sub e)       rewrite e = refl
sound (dec e)       rewrite e = refl
sound (jmp e)       rewrite e = refl
sound (jz-zero e g) rewrite e | g = refl
sound (jz-suc e g)  rewrite e | g = refl

-- … and every step of the function is a rule.
complete : ∀ p s {s′} → step p s ≡ next s′ → p ⊢ s ⟶ s′
complete p (state pc rs) eq with fetch p pc in e
complete p (state pc rs) ()   | nothing
complete p (state pc rs) refl | just (const d n) = const e
complete p (state pc rs) refl | just (add d a b) = add e
complete p (state pc rs) refl | just (sub d a b) = sub e
complete p (state pc rs) refl | just (dec d)     = dec e
complete p (state pc rs) refl | just (jmp k)     = jmp e
complete p (state pc rs) eq   | just (jz r k) with get r rs in g
complete p (state pc rs) refl | just (jz r k) | zero  = jz-zero e g
complete p (state pc rs) refl | just (jz r k) | suc m = jz-suc e g
complete p (state pc rs) ()   | just halt

next-injective : ∀ {s t} → next s ≡ next t → s ≡ t
next-injective refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

-- The relation is deterministic, because the function is.
deterministic : ∀ {p s s₁ s₂} → p ⊢ s ⟶ s₁ → p ⊢ s ⟶ s₂ → s₁ ≡ s₂
deterministic r₁ r₂ = next-injective (trans (sym (sound r₁)) (sound r₂))

-- A state is final when the function stops; no rule applies to it.
Final : Program → State → Set
Final p s = step p s ≡ stop

final-stuck : ∀ {p s s′} → Final p s → p ⊢ s ⟶ s′ → ⊥
final-stuck f r with trans (sym f) (sound r)
... | ()

-- Runs: the reflexive–transitive closure of the relation.
data _⊢_⟶*_ (p : Program) : State → State → Set where
  ε   : ∀ {s} → p ⊢ s ⟶* s
  _◅_ : ∀ {s t u} → p ⊢ s ⟶ t → p ⊢ t ⟶* u → p ⊢ s ⟶* u

infixr 5 _◅_

_◅◅_ : ∀ {p s t u} → p ⊢ s ⟶* t → p ⊢ t ⟶* u → p ⊢ s ⟶* u
ε        ◅◅ q = q
(r ◅ rs) ◅◅ q = r ◅ (rs ◅◅ q)

infixr 5 _◅◅_

-- A run that halts has exactly one final state.
unique-final : ∀ {p s h₁ h₂} → p ⊢ s ⟶* h₁ → Final p h₁ → p ⊢ s ⟶* h₂ → Final p h₂ → h₁ ≡ h₂
unique-final ε        f₁ ε        f₂ = refl
unique-final ε        f₁ (r ◅ q)  f₂ with final-stuck f₁ r
... | ()
unique-final (r ◅ q)  f₁ ε        f₂ with final-stuck f₂ r
... | ()
unique-final (r₁ ◅ q₁) f₁ (r₂ ◅ q₂) f₂ with deterministic r₁ r₂
... | refl = unique-final q₁ f₁ q₂ f₂

-- A fuel-bounded interpreter, sound against the relation.
run      : Nat → Program → State → Maybe State
continue : Nat → Program → State → Step → Maybe State

run zero    p s = nothing
run (suc n) p s = continue n p s (step p s)

continue n p s stop      = just s
continue n p s (next s′) = run n p s′

record Halts (p : Program) (s h : State) : Set where
  constructor halts
  field
    steps : p ⊢ s ⟶* h
    final : Final p h

run-sound : ∀ n p s {h} → run n p s ≡ just h → Halts p s h
run-sound zero    p s ()
run-sound (suc n) p s eq with step p s in e
run-sound (suc n) p s refl | stop    = halts ε e
run-sound (suc n) p s eq   | next s′ with run-sound n p s′ eq
... | halts q f = halts (complete p s e ◅ q) f

------------------------------------------------------------------------
-- Multiplication by repeated addition, verified for all inputs.
--
--   0: r2 := 0
--   1: if r0 = 0 goto 5
--   2: r2 := r2 + r1
--   3: r0 := r0 - 1
--   4: goto 1
--   5: halt

mul : Program
mul = const r2 0 ∷ jz r0 5 ∷ add r2 r2 r1 ∷ dec r0 ∷ jmp 1 ∷ halt ∷ []

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-zero : ∀ n → n + 0 ≡ n
+-zero zero    = refl
+-zero (suc n) = cong suc (+-zero n)

-- The loop invariant: entering the loop with counter `k` and accumulator
-- `acc` leaves the loop with `acc + k * b`.
loop : ∀ k b acc x →
  mul ⊢ state 1 (regs k b acc x) ⟶* state 5 (regs 0 b (acc + k * b) x)
loop zero    b acc x rewrite +-zero acc = jz-zero refl refl ◅ ε
loop (suc k) b acc x rewrite sym (+-assoc acc b (k * b)) =
  jz-suc refl refl ◅ add refl ◅ dec refl ◅ jmp refl ◅ loop k b (acc + b) x

-- From the start, every input halts with the product in r2.
multiply : ∀ a b y x → Halts mul (state 0 (regs a b y x)) (state 5 (regs 0 b (a * b) x))
multiply a b y x = halts (const refl ◅ loop a b 0 x) refl

-- The product is the only possible result of the run.
only-product : ∀ a b y x {h} → mul ⊢ state 0 (regs a b y x) ⟶* h → Final mul h →
  h ≡ state 5 (regs 0 b (a * b) x)
only-product a b y x q f with multiply a b y x
... | halts q′ f′ = unique-final q f q′ f′

------------------------------------------------------------------------
-- Computed runs

six-times-seven : run 100 mul (state 0 (regs 6 7 0 0)) ≡ just (state 5 (regs 0 7 42 0))
six-times-seven = refl

-- Too little fuel gives no answer rather than a wrong one.
out-of-fuel : run 5 mul (state 0 (regs 6 7 0 0)) ≡ nothing
out-of-fuel = refl

-- A jump out of the program stops the machine.
wild-jump : run 10 (jmp 7 ∷ []) (state 0 (regs 0 0 0 0)) ≡ just (state 7 (regs 0 0 0 0))
wild-jump = refl

-- Subtraction counts down: r2 := 10 - 3 - 3 - 3 with a loop on r0.
countdown : Program
countdown = const r2 10 ∷ const r1 3 ∷ jz r0 6 ∷ sub r2 r2 r1 ∷ dec r0 ∷ jmp 2 ∷ halt ∷ []

three-times : run 50 countdown (state 0 (regs 3 0 0 0)) ≡ just (state 6 (regs 0 3 1 0))
three-times = refl
