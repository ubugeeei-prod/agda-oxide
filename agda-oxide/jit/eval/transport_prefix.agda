{-# OPTIONS --safe --without-K #-}

module transport_prefix where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import glue using (Outcome; spend)

-- Each name denotes one guarded operand in a fixed solution state.
-- Neither the face nor the base is part of the observed prefix.
data Key : Set where
  prefix : Nat → Nat → Nat → Nat → Nat → Key

data Replay : Set where
  clean requested : Replay

merge : Replay → Replay → Replay
merge clean r = r
merge requested _ = requested

-- The surrounding inspection retains the request of every completed
-- child, even when it later takes a different branch.
data Retained : Replay → Replay → Set where
  quiet : ∀ {r} → Retained clean r
  sticky : Retained requested requested

stable : ∀ {request current} → Retained request current →
  merge request current ≡ current
stable quiet = refl
stable sticky = refl

-- A completed read supplies its cost and possible replay request.
-- The guard also assumes adequate depth and no other required effects.
-- The live continuation compares the two faces, then the two bases.
record Read : Set where
  constructor read
  field
    ticks : Nat
    request : Replay

Continue : Set
Continue = Replay → Nat → Outcome

resume : Read → Replay → Nat → Continue → Outcome
resume (read work r) current fuel k =
  spend work fuel (k (merge r current))

preserves-prefix :
  ∀ (inspect : Key → Read) (old current : Key) →
  old ≡ current →
  ∀ (work : Nat) (r seen : Replay) →
  inspect old ≡ read work r → Retained r seen →
  ∀ (remaining : Nat) (k : Continue) →
  resume (inspect current) seen (work + remaining) k ≡ k seen remaining
preserves-prefix inspect old .old refl work r seen eq keep remaining k
  rewrite eq | stable keep = charged work remaining (k seen)
  where
  charged : ∀ (w n : Nat) (f : Nat → Outcome) → spend w (w + n) f ≡ f n
  charged zero n f = refl
  charged (suc w) n f = charged w n f

-- A ring exposes its populated entries newest first. A successful
-- guard supplies the same evidence as a single completed read. We can
-- stop at any point, including the first empty slot or a shorter limit.
data Search (inspect : Key → Read) (target : Key) (seen : Replay) (fuel : Nat) : Set where
  miss : Search inspect target seen fuel
  skip : Search inspect target seen fuel → Search inspect target seen fuel
  hit : (old : Key) (w : Nat) (r : Replay) (rest : Nat) →
    old ≡ target → inspect old ≡ read w r →
    Retained r seen → fuel ≡ w + rest →
    Search inspect target seen fuel

lookup : ∀ {inspect target seen fuel} → Nat →
  Search inspect target seen fuel → Continue → Outcome
lookup {inspect} {target} {seen} {fuel} zero _ k =
  resume (inspect target) seen fuel k
lookup {inspect} {target} {seen} {fuel} (suc n) miss k =
  resume (inspect target) seen fuel k
lookup (suc n) (skip more) k = lookup n more k
lookup {seen = seen} (suc n) (hit _ _ _ rest _ _ _ _) k = k seen rest

preserves-limit : ∀ {inspect target seen fuel} (limit : Nat)
  (entries : Search inspect target seen fuel) (k : Continue) →
  resume (inspect target) seen fuel k ≡ lookup limit entries k
preserves-limit zero entries k = refl
preserves-limit (suc n) miss k = refl
preserves-limit (suc n) (skip more) k = preserves-limit n more k
preserves-limit {inspect} {target} {seen} (suc n)
  (hit old w r rest eq done keep enough) k rewrite enough =
  preserves-prefix inspect old target eq w r seen done keep rest k

-- Count the short ordinary comparisons still needed before the next
-- candidate may start observation. No operand or read is saved here.
data Sample : Set where
  short outside : Sample

advance : Sample → Nat → Nat
advance _ zero = zero
advance short (suc n) = n
advance outside (suc n) = 32

short-run : Nat → Nat → Nat
short-run zero remaining = remaining
short-run (suc n) remaining = short-run n (advance short remaining)

-- An uninterrupted run consumes exactly its own length. A nonzero
-- remainder still requires ordinary evaluation, even on the last sample.
countdown : ∀ (n rest : Nat) → short-run n (n + rest) ≡ rest
countdown zero rest = refl
countdown (suc n) rest = countdown n rest

restart : ∀ (n : Nat) → short-run 32 (advance outside (suc n)) ≡ zero
restart n = countdown 32 zero

-- Observation can still select the ordinary continuation on any miss.
dispatch : Nat → Outcome → Outcome → Outcome
dispatch zero ordinary observe = observe
dispatch (suc _) ordinary observe = ordinary

still-cold : ∀ (n rest : Nat) (ordinary observe : Outcome) →
  dispatch (short-run n (n + suc rest)) ordinary observe ≡ ordinary
still-cold n rest ordinary observe rewrite countdown n (suc rest) = refl
