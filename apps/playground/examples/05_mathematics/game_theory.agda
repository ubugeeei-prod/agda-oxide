module game_theory where

open import Agda.Builtin.Nat using (Nat; zero; suc; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Three parts: a combinatorial game solved for every position, a
-- normal-form game with its unique Nash equilibrium, and the minimax
-- theorem for finite games of perfect information.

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

-- Part 3. Minimax on finite game trees. Two players alternate: Max wants
-- a high payoff, Min a low one. A leaf is a payoff; an inner node lists
-- the positions reachable in one move (at least one).
data Tree   : Set
data Forest : Set

data Tree where
  leaf : Nat → Tree
  node : Tree → Forest → Tree

data Forest where
  []  : Forest
  _∷_ : Tree → Forest → Forest

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

data Turn : Set where
  max min : Turn

other : Turn → Turn
other max = min
other min = max

infix 4 _≤_

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

_⊔_ _⊓_ : Nat → Nat → Nat
zero  ⊔ n     = n
suc m ⊔ zero  = suc m
suc m ⊔ suc n = suc (m ⊔ n)
zero  ⊓ n     = zero
suc m ⊓ zero  = zero
suc m ⊓ suc n = suc (m ⊓ n)

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

-- The larger and the smaller of two numbers is one of them, and bounds both.
⊔-sel : ∀ m n → (m ⊔ n ≡ m) ⊎ (m ⊔ n ≡ n)
⊔-sel zero    n       = inr refl
⊔-sel (suc m) zero    = inl refl
⊔-sel (suc m) (suc n) with ⊔-sel m n
... | inl p = inl (cong suc p)
... | inr p = inr (cong suc p)

⊓-sel : ∀ m n → (m ⊓ n ≡ m) ⊎ (m ⊓ n ≡ n)
⊓-sel zero    n       = inl refl
⊓-sel (suc m) zero    = inr refl
⊓-sel (suc m) (suc n) with ⊓-sel m n
... | inl p = inl (cong suc p)
... | inr p = inr (cong suc p)

⊔-ubˡ : ∀ m n → m ≤ m ⊔ n
⊔-ubˡ zero    n       = z≤n
⊔-ubˡ (suc m) zero    = ≤-refl
⊔-ubˡ (suc m) (suc n) = s≤s (⊔-ubˡ m n)

⊔-ubʳ : ∀ m n → n ≤ m ⊔ n
⊔-ubʳ zero    n       = ≤-refl
⊔-ubʳ (suc m) zero    = z≤n
⊔-ubʳ (suc m) (suc n) = s≤s (⊔-ubʳ m n)

⊓-lbˡ : ∀ m n → m ⊓ n ≤ m
⊓-lbˡ zero    n       = z≤n
⊓-lbˡ (suc m) zero    = z≤n
⊓-lbˡ (suc m) (suc n) = s≤s (⊓-lbˡ m n)

⊓-lbʳ : ∀ m n → m ⊓ n ≤ n
⊓-lbʳ zero    n       = z≤n
⊓-lbʳ (suc m) zero    = z≤n
⊓-lbʳ (suc m) (suc n) = s≤s (⊓-lbʳ m n)

-- The minimax value of a position for the player to move.
value : Turn → Tree → Nat
best  : Turn → Nat → Forest → Nat

value p (leaf w)    = w
value p (node t ts) = best p (value (other p) t) ts

best p   acc []       = acc
best max acc (u ∷ us) = best max (acc ⊔ value min u) us
best min acc (u ∷ us) = best min (acc ⊓ value max u) us

-- Some child, and every child, of a node.
data Any (P : Tree → Set) : Forest → Set where
  here  : ∀ {t ts} → P t → Any P (t ∷ ts)
  there : ∀ {t ts} → Any P ts → Any P (t ∷ ts)

data All (P : Tree → Set) : Forest → Set where
  []  : All P []
  _∷_ : ∀ {t ts} → P t → All P ts → All P (t ∷ ts)

-- What each player can force. Lower p t v: from t with p to move, Max
-- has a strategy that ends with a payoff of at least v whatever Min does.
-- Upper p t v: Min can hold the payoff to at most v.
data Lower : Turn → Tree → Nat → Set where
  leaf : ∀ {p v w} → v ≤ w → Lower p (leaf w) v
  pick : ∀ {v t ts} → Any (λ c → Lower min c v) (t ∷ ts) → Lower max (node t ts) v
  any  : ∀ {v t ts} → All (λ c → Lower max c v) (t ∷ ts) → Lower min (node t ts) v

data Upper : Turn → Tree → Nat → Set where
  leaf : ∀ {p v w} → w ≤ v → Upper p (leaf w) v
  any  : ∀ {v t ts} → All (λ c → Upper min c v) (t ∷ ts) → Upper max (node t ts) v
  pick : ∀ {v t ts} → Any (λ c → Upper max c v) (t ∷ ts) → Upper min (node t ts) v

-- A smaller lower bound and a larger upper bound are also guaranteed.
lower-mono : ∀ {p t v v′} → v′ ≤ v → Lower p t v → Lower p t v′
lower-any  : ∀ {ts v v′} → v′ ≤ v → Any (λ c → Lower min c v) ts → Any (λ c → Lower min c v′) ts
lower-all  : ∀ {ts v v′} → v′ ≤ v → All (λ c → Lower max c v) ts → All (λ c → Lower max c v′) ts

lower-mono le (leaf p)  = leaf (≤-trans le p)
lower-mono le (pick cs) = pick (lower-any le cs)
lower-mono le (any cs)  = any (lower-all le cs)
lower-any le (here c)   = here (lower-mono le c)
lower-any le (there cs) = there (lower-any le cs)
lower-all le []         = []
lower-all le (c ∷ cs)   = lower-mono le c ∷ lower-all le cs

upper-mono : ∀ {p t v v′} → v ≤ v′ → Upper p t v → Upper p t v′
upper-any  : ∀ {ts v v′} → v ≤ v′ → Any (λ c → Upper max c v) ts → Any (λ c → Upper max c v′) ts
upper-all  : ∀ {ts v v′} → v ≤ v′ → All (λ c → Upper min c v) ts → All (λ c → Upper min c v′) ts

upper-mono le (leaf p)  = leaf (≤-trans p le)
upper-mono le (any cs)  = any (upper-all le cs)
upper-mono le (pick cs) = pick (upper-any le cs)
upper-any le (here c)   = here (upper-mono le c)
upper-any le (there cs) = there (upper-any le cs)
upper-all le []         = []
upper-all le (c ∷ cs)   = upper-mono le c ∷ upper-all le cs

-- The value at a Max node is attained by some child and bounds every
-- child from above; at a Min node, dually.
data Attained (p : Turn) (v : Nat) : Nat → Forest → Set where
  start : ∀ {acc ts} → v ≡ acc → Attained p v acc ts
  child : ∀ {acc ts} → Any (λ c → v ≡ value (other p) c) ts → Attained p v acc ts

attained : ∀ p acc ts → Attained p (best p acc ts) acc ts
attained p   acc []       = start refl
attained max acc (u ∷ us) with attained max (acc ⊔ value min u) us
... | child c = child (there c)
... | start e with ⊔-sel acc (value min u)
...   | inl p = start (trans e p)
...   | inr p = child (here (trans e p))
attained min acc (u ∷ us) with attained min (acc ⊓ value max u) us
... | child c = child (there c)
... | start e with ⊓-sel acc (value max u)
...   | inl p = start (trans e p)
...   | inr p = child (here (trans e p))

best-max-≥acc : ∀ acc ts → acc ≤ best max acc ts
best-max-≥acc acc []       = ≤-refl
best-max-≥acc acc (u ∷ us) = ≤-trans (⊔-ubˡ acc (value min u)) (best-max-≥acc _ us)

best-max-≥ : ∀ acc ts → All (λ c → value min c ≤ best max acc ts) ts
best-max-≥ acc []       = []
best-max-≥ acc (u ∷ us) =
  ≤-trans (⊔-ubʳ acc (value min u)) (best-max-≥acc _ us) ∷ best-max-≥ _ us

best-min-≤acc : ∀ acc ts → best min acc ts ≤ acc
best-min-≤acc acc []       = ≤-refl
best-min-≤acc acc (u ∷ us) = ≤-trans (best-min-≤acc _ us) (⊓-lbˡ acc (value max u))

best-min-≤ : ∀ acc ts → All (λ c → best min acc ts ≤ value max c) ts
best-min-≤ acc []       = []
best-min-≤ acc (u ∷ us) =
  ≤-trans (best-min-≤acc _ us) (⊓-lbʳ acc (value max u)) ∷ best-min-≤ _ us

subst-lower : ∀ {p t v v′} → v ≡ v′ → Lower p t v′ → Lower p t v
subst-lower refl l = l

subst-upper : ∀ {p t v v′} → v ≡ v′ → Upper p t v′ → Upper p t v
subst-upper refl u = u

-- The minimax theorem: Max can secure the value, and Min can hold the
-- payoff to it. So the value is the outcome of optimal play.
secure : ∀ p t → Lower p t (value p t)
hold   : ∀ p t → Upper p t (value p t)

secure-any : ∀ {v} p ts → Any (λ c → v ≡ value (other p) c) ts →
             Any (λ c → Lower (other p) c v) ts
secure-all : ∀ {v} ts → All (λ c → v ≤ value max c) ts → All (λ c → Lower max c v) ts
hold-any   : ∀ {v} p ts → Any (λ c → v ≡ value (other p) c) ts →
             Any (λ c → Upper (other p) c v) ts
hold-all   : ∀ {v} ts → All (λ c → value min c ≤ v) ts → All (λ c → Upper min c v) ts

secure p (leaf w) = leaf ≤-refl
secure max (node t ts) with attained max (value min t) ts
... | start e = pick (here (subst-lower e (secure min t)))
... | child c = pick (there (secure-any max ts c))
secure min (node t ts) =
  any (lower-mono (best-min-≤acc (value max t) ts) (secure max t) ∷
       secure-all ts (best-min-≤ (value max t) ts))

hold p (leaf w) = leaf ≤-refl
hold max (node t ts) =
  any (upper-mono (best-max-≥acc (value min t) ts) (hold min t) ∷
       hold-all ts (best-max-≥ (value min t) ts))
hold min (node t ts) with attained min (value max t) ts
... | start e = pick (here (subst-upper e (hold max t)))
... | child c = pick (there (hold-any min ts c))

secure-any max (u ∷ us) (here e)  = here (subst-lower e (secure min u))
secure-any max (u ∷ us) (there c) = there (secure-any max us c)
secure-any min (u ∷ us) (here e)  = here (subst-lower e (secure max u))
secure-any min (u ∷ us) (there c) = there (secure-any min us c)
secure-all []       []       = []
secure-all (u ∷ us) (le ∷ ls) = lower-mono le (secure max u) ∷ secure-all us ls
hold-any max (u ∷ us) (here e)  = here (subst-upper e (hold min u))
hold-any max (u ∷ us) (there c) = there (hold-any max us c)
hold-any min (u ∷ us) (here e)  = here (subst-upper e (hold max u))
hold-any min (u ∷ us) (there c) = there (hold-any min us c)
hold-all []       []       = []
hold-all (u ∷ us) (le ∷ ls) = upper-mono le (hold min u) ∷ hold-all us ls

-- A small game: Max moves first, then Min. The left branch is worth 3
-- (Min takes the smaller of 3 and 8), the right branch 2, so the value is 3.
example : Tree
example = node (node (leaf 3) (leaf 8 ∷ [])) (node (leaf 2) (leaf 9 ∷ []) ∷ [])

example-value : value max example ≡ 3
example-value = refl

-- Max's strategy: go left; whatever Min answers, the payoff is at least 3.
example-secured : Lower max example 3
example-secured = secure max example
