{-# OPTIONS --safe --without-K #-}

module metas_erasure where

open import Agda.Builtin.Equality using (_≡_; refl)

-- Model the accumulated status of completed visits. A hard rejection
-- aborts the traversal before it can publish a result.
data Status : Set where
  usable waiting constraint : Status

join : Status → Status → Status
join usable s = s
join waiting usable = waiting
join waiting waiting = waiting
join waiting constraint = constraint
join constraint _ = constraint

-- Revisiting the same obligation after further checks has no effect.
revisit : (first next : Status) → join (join first next) first ≡ join first next
revisit usable usable = refl
revisit usable waiting = refl
revisit usable constraint = refl
revisit waiting usable = refl
revisit waiting waiting = refl
revisit waiting constraint = refl
revisit constraint next = refl

later-constraint : (s : Status) → join s constraint ≡ constraint
later-constraint usable = refl
later-constraint waiting = refl
later-constraint constraint = refl
