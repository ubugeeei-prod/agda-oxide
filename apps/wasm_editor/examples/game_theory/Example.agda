module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

-- Part 1. A subtraction game: players alternately take one, two, or three
-- stones from a pile, and the player who cannot move loses.
data Move : Nat → Nat → Set where
  take1 : ∀ {n} → Move (suc n) n
  take2 : ∀ {n} → Move (suc (suc n)) n
  take3 : ∀ {n} → Move (suc (suc (suc n))) n

-- A position is won when some move leads to a lost position, and lost when
-- every move leads to a won position. A proof of Win n is a strategy: it
-- names a move, and for every reply of the opponent, a winning answer.
data Win  : Nat → Set
data Lose : Nat → Set

data Win where
  win : ∀ {n m} → Move n m → Lose m → Win n

data Lose where
  lose : ∀ {n} → (∀ {m} → Move n m → Win m) → Lose n

-- Multiples of four.
4× : Nat → Nat
4× zero    = zero
4× (suc k) = suc (suc (suc (suc (4× k))))

-- Every multiple of four is lost for the player to move: whatever they
-- take, the opponent takes the rest of four.
lost : ∀ k → Lose (4× k)
lost zero    = lose λ ()
lost (suc k) = lose λ { take1 → win take3 (lost k)
                      ; take2 → win take2 (lost k)
                      ; take3 → win take1 (lost k) }

-- Every other position is won: take the remainder modulo four.
won₁ : ∀ k → Win (suc (4× k))
won₁ k = win take1 (lost k)

won₂ : ∀ k → Win (suc (suc (4× k)))
won₂ k = win take2 (lost k)

won₃ : ∀ k → Win (suc (suc (suc (4× k))))
won₃ k = win take3 (lost k)

-- No position is both won and lost, so the classification is exact.
exclusive : ∀ n → Win n → Lose n → ⊥
exclusive (suc n)             (win take1 l) (lose replies) = exclusive n (replies take1) l
exclusive (suc (suc n))       (win take2 l) (lose replies) = exclusive n (replies take2) l
exclusive (suc (suc (suc n))) (win take3 l) (lose replies) = exclusive n (replies take3) l

-- The opening player loses a pile of twelve but wins a pile of fourteen.
twelve : Lose 12
twelve = lost 3

fourteen : Win 14
fourteen = won₂ 3

-- Part 2. The prisoner's dilemma as a normal-form game. Payoffs are
-- utilities: higher is better.
data Action : Set where
  cooperate defect : Action

payoff : Action → Action → Nat
payoff cooperate cooperate = 3
payoff cooperate defect    = 0
payoff defect    cooperate = 5
payoff defect    defect    = 1

-- The game is symmetric: the second player's payoff swaps the roles.
payoff₁ payoff₂ : Action → Action → Nat
payoff₁ a b = payoff a b
payoff₂ a b = payoff b a

T : Bool → Set
T true  = ⊤
T false = ⊥

_≤ᵇ_ : Nat → Nat → Bool
m ≤ᵇ n = m < suc n

-- A profile is a Nash equilibrium when neither player gains by deviating
-- alone.
record Nash (a b : Action) : Set where
  field
    first  : ∀ a′ → T (payoff₁ a′ b ≤ᵇ payoff₁ a b)
    second : ∀ b′ → T (payoff₂ a b′ ≤ᵇ payoff₂ a b)

-- Mutual defection is an equilibrium.
defect-defect : Nash defect defect
defect-defect = record
  { first  = λ { cooperate → tt ; defect → tt }
  ; second = λ { cooperate → tt ; defect → tt } }

-- Defecting is better against every action of the other player.
dominant : ∀ b → T (payoff cooperate b < payoff defect b)
dominant cooperate = tt
dominant defect    = tt

-- Cooperating never survives a deviation to defecting.
gains : ∀ b → T (payoff defect b ≤ᵇ payoff cooperate b) → ⊥
gains cooperate ()
gains defect    ()

-- It is the only equilibrium: in every equilibrium both players defect,
-- although both would prefer mutual cooperation.
only-first : ∀ {a b} → Nash a b → a ≡ defect
only-first {cooperate} {b} eq = absurd (gains b (Nash.first eq defect))
  where
  absurd : ⊥ → cooperate ≡ defect
  absurd ()
only-first {defect} eq = refl

only-second : ∀ {a b} → Nash a b → b ≡ defect
only-second {a} {cooperate} eq = absurd (gains a (Nash.second eq defect))
  where
  absurd : ⊥ → cooperate ≡ defect
  absurd ()
only-second {a} {defect} eq = refl

better-together : T (payoff defect defect < payoff cooperate cooperate)
better-together = tt
