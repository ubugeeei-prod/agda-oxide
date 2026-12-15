{-# OPTIONS --safe #-}
module visitor_counts where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)

-- Two gates count arrivals at a museum. Each gate increments only its
-- own counter. Both keep the last count they heard from the other gate.
-- Counters start at zero and never reset during the day.
data Snapshot : Set where
  counts : Nat → Nat → Snapshot

total : Snapshot → Nat
total (counts north south) = north + south

-- Adding two totals would count their shared history twice. Keep the
-- higher reading for each gate, even if the readings arrive out of order.
higher : Nat → Nat → Nat
higher zero y = y
higher (suc x) zero = suc x
higher (suc x) (suc y) = suc (higher x y)

merge : Snapshot → Snapshot → Snapshot
merge (counts n s) (counts m t) = counts (higher n m) (higher s t)

-- Neither gate needs to know which snapshot arrived first.
swap : (x y : Nat) → higher x y ≡ higher y x
swap zero zero = refl
swap zero (suc y) = refl
swap (suc x) zero = refl
swap (suc x) (suc y) rewrite swap x y = refl

agree : (a b : Snapshot) → merge a b ≡ merge b a
agree (counts n s) (counts m t) rewrite swap n m | swap s t = refl

-- A later reading includes all earlier arrivals at the same gate.
newer : (x extra : Nat) → higher x (x + extra) ≡ x + extra
newer zero extra = refl
newer (suc x) extra rewrite newer x extra = refl

-- The gates disconnect when both know counts n s. While offline, the
-- north gate admits x people and the south gate admits y. Both gains
-- survive the merge, including when one gate had no arrivals.
reconnect : (n s x y : Nat) →
  merge (counts (n + x) s) (counts n (s + y)) ≡ counts (n + x) (s + y)
reconnect n s x y rewrite swap (n + x) n | newer n x | newer s y = refl

-- Receiving the same reading twice has the same effect as receiving it once.
repeat-reading : (x y : Nat) → higher (higher x y) y ≡ higher x y
repeat-reading zero zero = refl
repeat-reading zero (suc y) rewrite repeat-reading zero y = refl
repeat-reading (suc x) zero = refl
repeat-reading (suc x) (suc y) rewrite repeat-reading x y = refl

retry : (a b : Snapshot) → merge (merge a b) b ≡ merge a b
retry (counts n s) (counts m t)
  rewrite repeat-reading n m | repeat-reading s t = refl

-- Start from 5 north and 4 south. Try counting both reports in full,
-- or taking the larger total. Which arrivals would each method count?
north-report south-report : Snapshot
north-report = counts 8 4
south-report = counts 5 6

combined : Snapshot
combined = merge north-report south-report

visitors : Nat
visitors = total combined

after-retry : Nat
after-retry = total (merge combined south-report)

after-delay : Nat
after-delay = total (merge combined (counts 5 4))

both-gates : combined ≡ counts 8 6
both-gates = refl

no-double-count : after-retry ≡ 14
no-double-count = refl

no-rollback : after-delay ≡ visitors
no-rollback = refl
