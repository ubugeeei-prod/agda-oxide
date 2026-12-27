{-# OPTIONS --safe --without-K #-}

module term_occurrences where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)

-- A rigid occurrence dominates every visit under a metavariable.
data Occurrence : Set where
  absent under-meta rigid : Occurrence

record-use : Bool → Occurrence → Occurrence
record-use true _ = rigid
record-use false absent = under-meta
record-use false prior = prior

scan : List Bool → Occurrence → Occurrence
scan [] prior = prior
scan (x ∷ xs) prior = scan xs (record-use x prior)

rigid-persists : ∀ xs → scan xs rigid ≡ rigid
rigid-persists [] = refl
rigid-persists (true ∷ xs) = rigid-persists xs
rigid-persists (false ∷ xs) = rigid-persists xs

order-independent : ∀ x y prior →
  record-use x (record-use y prior) ≡ record-use y (record-use x prior)
order-independent true true prior = refl
order-independent true false prior = refl
order-independent false true prior = refl
order-independent false false prior = refl

-- A term, with a shared part written at every place where it occurs.
data Tree : Set where
  leaf : Tree
  node : Tree → Tree
  pair : Tree → Tree → Tree

size : Tree → Nat
size leaf = 1
size (node t) = suc (size t)
size (pair s t) = suc (size s + size t)

-- What a walk leaves of its limit.
data Rest : Set where
  stopped : Rest
  remaining : Nat → Rest

visit : Tree → Rest → Rest
visit _ stopped = stopped
visit _ (remaining zero) = stopped
visit leaf (remaining (suc n)) = remaining n
visit (node t) (remaining (suc n)) = visit t (remaining n)
visit (pair s t) (remaining (suc n)) = visit t (visit s (remaining n))

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong _ refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl p = p

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero _ _ = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

-- A limit that covers the term is enough.
complete : ∀ t n → visit t (remaining (size t + n)) ≡ remaining n
complete leaf _ = refl
complete (node t) n = complete t n
complete (pair s t) n =
  trans
    (cong (λ k → visit t (visit s (remaining k)))
      (+-assoc (size s) (size t) n))
    (trans (cong (visit t) (complete s (size t + n))) (complete t n))

-- A walk that finishes has counted every node.
exact : ∀ t limit n → visit t (remaining limit) ≡ remaining n →
  limit ≡ size t + n
exact-rest : ∀ s t limit n → visit t (visit s (remaining limit)) ≡ remaining n →
  limit ≡ (size s + size t) + n

exact leaf (suc _) _ refl = refl
exact (node t) (suc limit) n p = cong suc (exact t limit n p)
exact (pair s t) (suc limit) n p = cong suc (exact-rest s t limit n p)

exact-rest s t limit n p with visit s (remaining limit) | exact s limit
exact-rest s leaf limit n () | stopped | _
exact-rest s (node _) limit n () | stopped | _
exact-rest s (pair _ _) limit n () | stopped | _
... | remaining k | counted =
  trans (counted k refl)
    (trans (cong (size s +_) (exact t k n p))
      (sym (+-assoc (size s) (size t) n)))
