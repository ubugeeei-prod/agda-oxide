{-# OPTIONS --safe --without-K #-}

-- UTF-16 code units: the unit in which the editor counts offsets, as the
-- DOM, the EditContext API and the language server's `utf-16` position
-- encoding do. A host string `s` is modelled by `units s`, and JavaScript's
-- `s.slice(i, j)` is `take (j ∸ i) (drop i (units s))`.
--
-- The model functions (`units`, `count`, `positions`, `break-end`) are
-- structural and only the proofs use them. Compiled code measures a string
-- once with `measure` and afterwards searches the offsets of its breaks
-- with `count-range` and `nth-end`; the lemmas below say that these agree
-- with the model.
module editor.units where

open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (div-helper; mod-helper)
open import Agda.Builtin.String using (String; primStringToList)
open import prelude.bool using (Bool; true; false)
open import prelude.equality using (sym; trans; cong; cong₂)
open import prelude.list using (List; []; _∷_; _++_; take; drop; length)
open import prelude.logic using (_×_; _,_)
open import prelude.nat using (ℕ; zero; suc; _+_; _∸_; _<ᵇ_; _==ℕ_; +-identityʳ; +-assoc; +-comm)
open import prelude.nat using (_≤_; z≤n; s≤s; ≤-refl; +-suc)
open import editor.list_facts using (==-true; <ᵇ-true; <ᵇ-false; ≤-antisym; ∸-suc; ∸-suc′; n∸n; subst-≤; fits; _∙_)

----------------------------------------------------------------------
-- Code units of a string

-- The code units of one code point. The surrogates add the literal on the
-- right, where `_+_` does not unfold it.
high : ℕ → ℕ
high n = div-helper 0 1023 (n ∸ 65536) 1023 + 55296

low : ℕ → ℕ
low n = mod-helper 0 1023 (n ∸ 65536) 1023 + 56320

encode : ℕ → List ℕ
encode n with n <ᵇ 65536
... | true = n ∷ []
... | false = high n ∷ low n ∷ []

units-of : List Char → List ℕ
units-of [] = []
units-of (c ∷ cs) = encode (primCharToNat c) ++ units-of cs

-- The UTF-16 code units of a string, as JavaScript stores it.
units : String → List ℕ
units s = units-of (primStringToList s)

----------------------------------------------------------------------
-- Comparisons in constant time

-- The prelude's `max` and `min` recurse on unary numbers, which compiled
-- code represents as big integers; these compare once.
larger : ℕ → ℕ → ℕ
larger m n with m <ᵇ n
... | true = n
... | false = m

smaller : ℕ → ℕ → ℕ
smaller m n with m <ᵇ n
... | true = m
... | false = n

----------------------------------------------------------------------
-- Line breaks

-- A line feed ends a line. The host normalizes "\r\n" and "\r" when it
-- reads a file and restores the file's convention when it writes one.
is-break : ℕ → Bool
is-break n = n ==ℕ 10

bit : Bool → ℕ
bit true = 1
bit false = 0

weight : ℕ → ℕ
weight n = bit (is-break n)

-- The number of line breaks.
count : List ℕ → ℕ
count [] = 0
count (x ∷ xs) = weight x + count xs

-- The offset just after the j-th line break (counting from one), which is
-- where line j starts when lines are counted from zero. Past the last break
-- it is the length of the text.
break-end : ℕ → List ℕ → ℕ
break-end zero xs = 0
break-end (suc j) [] = 0
break-end (suc j) (x ∷ xs) with is-break x
... | true = suc (break-end j xs)
... | false = suc (break-end (suc j) xs)

-- The offsets of the line breaks, from offset i, in ascending order.
positions-from : ℕ → List ℕ → List ℕ
positions-from i [] = []
positions-from i (x ∷ xs) with is-break x
... | true = i ∷ positions-from (suc i) xs
... | false = positions-from (suc i) xs

positions : List ℕ → List ℕ
positions = positions-from 0

----------------------------------------------------------------------
-- Measuring a string once

private
  advance : ℕ → ℕ → ℕ
  advance n i with n <ᵇ 65536
  ... | true = suc i
  ... | false = suc (suc i)

  size-of : List Char → ℕ → ℕ
  size-of [] i = i
  size-of (c ∷ cs) i = size-of cs (advance (primCharToNat c) i)

  -- The break offsets, newest first: a left fold over the characters that
  -- calls only itself, so the backend compiles it to a loop over the
  -- string without building a list of characters. The decision is made by
  -- `push`, not by a `with`, which would compile to a separate function.
  push : Bool → ℕ → List ℕ → List ℕ
  push true i acc = i ∷ acc
  push false i acc = acc

  feeds-onto : List Char → ℕ → List ℕ → List ℕ
  feeds-onto [] i acc = acc
  feeds-onto (c ∷ cs) i acc =
    feeds-onto cs (advance (primCharToNat c) i) (push (primCharToNat c ==ℕ 10) i acc)

  -- `xs` reversed onto `acc`, in a loop.
  reverse-onto : List ℕ → List ℕ → List ℕ
  reverse-onto [] acc = acc
  reverse-onto (x ∷ xs) acc = reverse-onto xs (x ∷ acc)

-- The length in code units and the offsets of the line breaks. Both scans
-- are loops over the string.
measure : String → ℕ × List ℕ
measure s = size-of (primStringToList s) 0 , reverse-onto (feeds-onto (primStringToList s) 0 []) []

----------------------------------------------------------------------
-- Searching the offsets of the breaks

-- Skip the offsets below o.
from-offset : ℕ → List ℕ → List ℕ
from-offset o [] = []
from-offset o (p ∷ ps) with p <ᵇ o
... | true = from-offset o ps
... | false = p ∷ ps

-- Count the offsets below e, of an ascending list.
count-below : ℕ → List ℕ → ℕ → ℕ
count-below e [] acc = acc
count-below e (p ∷ ps) acc with p <ᵇ e
... | true = count-below e ps (suc acc)
... | false = acc

-- The number of breaks at offsets o ≤ p < e.
count-range : ℕ → ℕ → List ℕ → ℕ
count-range o e ps = count-below e (from-offset o ps) 0

nth-below : ℕ → ℕ → ℕ → List ℕ → ℕ
found : ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ

-- Among the offsets below e, the one just after the j-th, counted from o.
nth-below zero o e ps = 0
nth-below (suc j) o e [] = e ∸ o
nth-below (suc j) o e (p ∷ ps) with p <ᵇ e
... | true = found j p o e ps
... | false = e ∸ o

found zero p o e ps = suc p ∸ o
found (suc j) p o e ps = nth-below (suc j) o e ps

-- Within the units o ≤ p < e, the offset from o just after the j-th
-- break, or e ∸ o when there are fewer: `break-end j` of that slice.
nth-end : ℕ → ℕ → ℕ → List ℕ → ℕ
nth-end j o e ps = nth-below j o e (from-offset o ps)

----------------------------------------------------------------------
-- Measuring agrees with the model

private
  advance-encode : ∀ n i → advance n i ≡ length (encode n) + i
  advance-encode n i with n <ᵇ 65536
  ... | true = refl
  ... | false = refl

  length-++ : ∀ (xs ys : List ℕ) → length (xs ++ ys) ≡ length xs + length ys
  length-++ [] ys = refl
  length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

  size-of-units : ∀ cs i → size-of cs i ≡ i + length (units-of cs)
  size-of-units [] i = sym (+-identityʳ i)
  size-of-units (c ∷ cs) i =
    trans (size-of-units cs (advance n i))
      (trans (cong (_+ length (units-of cs)) (advance-encode n i))
        (trans (cong (_+ length (units-of cs)) (+-comm (length (encode n)) i))
          (trans (+-assoc i (length (encode n)) (length (units-of cs)))
            (cong (i +_) (sym (length-++ (encode n) (units-of cs)))))))
    where
    n = primCharToNat c

  -- A number at least k is not m < k. Induction keeps the checkers from
  -- unfolding the literals of the surrogate ranges.
  <ᵇ-pred : ∀ m k → (suc m <ᵇ k) ≡ true → (m <ᵇ k) ≡ true
  <ᵇ-pred m zero ()
  <ᵇ-pred zero (suc k) p = refl
  <ᵇ-pred (suc m) (suc k) p = <ᵇ-pred m k p

  apart : ∀ k m → (m <ᵇ k) ≡ true → (k ==ℕ m) ≡ false
  apart zero m ()
  apart (suc k) zero p = refl
  apart (suc k) (suc m) p = apart k m p

  far : ∀ d k m → (m <ᵇ k) ≡ true → ((d + k) ==ℕ m) ≡ false
  far zero k m p = apart k m p
  far (suc d) k zero p = refl
  far (suc d) k (suc m) p = far d k m (<ᵇ-pred m k p)

  -- Surrogates are far from a line feed.
  shift : ∀ n i cs → (n ==ℕ 10) ≡ false →
    positions-from (advance n i) (units-of cs) ≡ positions-from i (encode n ++ units-of cs)
  shift n i cs p with n <ᵇ 65536
  ... | true rewrite p = refl
  ... | false
    rewrite far (div-helper 0 1023 (n ∸ 65536) 1023) 55296 10 refl
          | far (mod-helper 0 1023 (n ∸ 65536) 1023) 56320 10 refl = refl

  step : ∀ n i cs acc → (∀ j acc → feeds-onto cs j acc ≡ reverse-onto (positions-from j (units-of cs)) acc) →
    feeds-onto cs (advance n i) (push (n ==ℕ 10) i acc) ≡
    reverse-onto (positions-from i (encode n ++ units-of cs)) acc
  step n i cs acc ih with n ==ℕ 10 in eq
  ... | true rewrite ==-true n 10 eq = ih (suc i) (i ∷ acc)
  ... | false = ih (advance n i) acc ∙ cong (λ ps → reverse-onto ps acc) (shift n i cs eq)

  feeds-units : ∀ cs i acc → feeds-onto cs i acc ≡ reverse-onto (positions-from i (units-of cs)) acc
  feeds-units [] i acc = refl
  feeds-units (c ∷ cs) i acc = step (primCharToNat c) i cs acc (feeds-units cs)

  ++-[]′ : ∀ (xs : List ℕ) → xs ++ [] ≡ xs
  ++-[]′ [] = refl
  ++-[]′ (x ∷ xs) = cong (x ∷_) (++-[]′ xs)

  reverse-twice : ∀ xs acc zs → reverse-onto (reverse-onto xs acc) zs ≡ reverse-onto acc (xs ++ zs)
  reverse-twice [] acc zs = refl
  reverse-twice (x ∷ xs) acc zs = reverse-twice xs (x ∷ acc) zs

  feeds-positions : ∀ cs → reverse-onto (feeds-onto cs 0 []) [] ≡ positions-from 0 (units-of cs)
  feeds-positions cs =
    cong (λ r → reverse-onto r []) (feeds-units cs 0 [])
    ∙ reverse-twice (positions-from 0 (units-of cs)) [] []
    ∙ ++-[]′ (positions-from 0 (units-of cs))

-- `measure` computes the length and the break offsets of `units s`.
measure-correct : ∀ s → measure s ≡ (length (units s) , positions (units s))
measure-correct s =
  cong₂ _,_ (size-of-units (primStringToList s) 0) (feeds-positions (primStringToList s))

----------------------------------------------------------------------
-- Searching agrees with the model

private
  drop-[] : ∀ n → drop {A = ℕ} n [] ≡ []
  drop-[] zero = refl
  drop-[] (suc n) = refl

  take-[] : ∀ n → take {A = ℕ} n [] ≡ []
  take-[] zero = refl
  take-[] (suc n) = refl

  ≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
  ≤-step z≤n = z≤n
  ≤-step (s≤s p) = s≤s (≤-step p)

  not-below : ∀ {o j} → o ≤ j → (j <ᵇ o) ≡ false
  not-below {j = j} z≤n = lt-zero j
    where
    lt-zero : ∀ j → (j <ᵇ 0) ≡ false
    lt-zero zero = refl
    lt-zero (suc j) = refl
  not-below (s≤s p) = not-below p

  from-above : ∀ o j us → o ≤ j → from-offset o (positions-from j us) ≡ positions-from j us
  from-above o j [] p = refl
  from-above o j (x ∷ us) p with is-break x
  ... | true rewrite not-below p = refl
  ... | false = from-above o (suc j) us (≤-step p)

  from-equal : ∀ o us → from-offset o (positions-from o us) ≡ positions-from o (drop (o ∸ o) us)
  from-equal o us rewrite n∸n o = from-above o o us ≤-refl

  from-below : ∀ o k us → k ≤ o →
    from-offset o (positions-from k us) ≡ positions-from o (drop (o ∸ k) us)
  from-below o k [] p rewrite drop-[] (o ∸ k) = refl
  from-below o k (x ∷ us) p with k <ᵇ o in lt
  ... | false rewrite ≤-antisym p (<ᵇ-false k o lt) = from-equal o (x ∷ us)
  ... | true rewrite ∸-suc (<ᵇ-true k o lt) = skip (is-break x) refl
    where
    skip : ∀ b → is-break x ≡ b →
      from-offset o (positions-from k (x ∷ us)) ≡ positions-from o (drop (o ∸ suc k) us)
    skip true q rewrite q | lt = from-below o (suc k) us (<ᵇ-true k o lt)
    skip false q rewrite q = from-below o (suc k) us (<ᵇ-true k o lt)

  below-none : ∀ e j us acc → e ≤ j → count-below e (positions-from j us) acc ≡ acc
  below-none e j [] acc p = refl
  below-none e j (x ∷ us) acc p with is-break x
  ... | true rewrite not-below p = refl
  ... | false = below-none e (suc j) us acc (≤-step p)

  below-equal : ∀ e us acc → count-below e (positions-from e us) acc ≡ acc + count (take (e ∸ e) us)
  below-equal e us acc rewrite n∸n e | +-identityʳ acc = below-none e e us acc ≤-refl

  below-count : ∀ e k us acc → k ≤ e →
    count-below e (positions-from k us) acc ≡ acc + count (take (e ∸ k) us)
  below-count e k [] acc p rewrite take-[] (e ∸ k) | +-identityʳ acc = refl
  below-count e k (x ∷ us) acc p with k <ᵇ e in lt
  ... | false rewrite ≤-antisym p (<ᵇ-false k e lt) = below-equal e (x ∷ us) acc
  ... | true rewrite ∸-suc (<ᵇ-true k e lt) = step′ (is-break x) refl
    where
    step′ : ∀ b → is-break x ≡ b →
      count-below e (positions-from k (x ∷ us)) acc ≡ acc + (bit (is-break x) + count (take (e ∸ suc k) us))
    step′ true q rewrite q | lt =
      trans (below-count e (suc k) us (suc acc) (<ᵇ-true k e lt)) (sym (+-suc acc _))
    step′ false q rewrite q = below-count e (suc k) us acc (<ᵇ-true k e lt)

-- The breaks of a slice, from the offsets of the breaks of the whole.
count-range-correct : ∀ o e us → o ≤ e → count-range o e (positions us) ≡ count (take (e ∸ o) (drop o us))
count-range-correct o e us p
  rewrite from-below o 0 us z≤n = below-count e o (drop o us) 0 p

private
  nth-none : ∀ m o e j us → e ≤ j → nth-below (suc m) o e (positions-from j us) ≡ e ∸ o
  nth-none m o e j [] p = refl
  nth-none m o e j (x ∷ us) p with is-break x
  ... | true rewrite not-below p = refl
  ... | false = nth-none m o e (suc j) us (≤-step p)

  nth-equal : ∀ m o e us → o ≤ e →
    nth-below (suc m) o e (positions-from e us) ≡ (e ∸ o) + break-end (suc m) (take (e ∸ e) us)
  nth-equal m o e us p rewrite n∸n e | +-identityʳ (e ∸ o) = nth-none m o e e us ≤-refl

  nth-count : ∀ m o e k us → o ≤ k → k ≤ e → e ≤ k + length us →
    nth-below (suc m) o e (positions-from k us) ≡ (k ∸ o) + break-end (suc m) (take (e ∸ k) us)
  nth-count m o e k [] q p r
    rewrite ≤-antisym p (subst-≤ (+-identityʳ k) r) = nth-equal m o e [] q
  nth-count m o e k (x ∷ us) q p r with k <ᵇ e in lt
  ... | false rewrite ≤-antisym p (<ᵇ-false k e lt) = nth-equal m o e (x ∷ us) q
  ... | true rewrite ∸-suc (<ᵇ-true k e lt) = step′ m (is-break x) refl
    where
    r′ : e ≤ suc k + length us
    r′ = subst-≤ (+-suc k (length us)) r
    step′ : ∀ m b → is-break x ≡ b →
      nth-below (suc m) o e (positions-from k (x ∷ us)) ≡
      (k ∸ o) + break-end (suc m) (x ∷ take (e ∸ suc k) us)
    step′ zero true eq rewrite eq | lt = trans (∸-suc′ q) (sym (+-suc (k ∸ o) 0 ∙ cong suc (+-identityʳ (k ∸ o))))
    step′ (suc m) true eq rewrite eq | lt =
      trans (nth-count m o e (suc k) us (≤-step q) (<ᵇ-true k e lt) r′)
        (trans (cong (_+ break-end (suc m) (take (e ∸ suc k) us)) (∸-suc′ q)) (sym (+-suc (k ∸ o) _)))
    step′ m false eq rewrite eq =
      trans (nth-count m o e (suc k) us (≤-step q) (<ᵇ-true k e lt) r′)
        (trans (cong (_+ break-end (suc m) (take (e ∸ suc k) us)) (∸-suc′ q)) (sym (+-suc (k ∸ o) _)))

-- Line j of a slice, from the offsets of the breaks of the whole.
nth-end-correct : ∀ j o e us → o ≤ e → e ≤ length us →
  nth-end j o e (positions us) ≡ break-end j (take (e ∸ o) (drop o us))
nth-end-correct zero o e us p r = refl
nth-end-correct (suc j) o e us p r
  rewrite from-below o 0 us z≤n =
  trans (nth-count j o e o (drop o us) ≤-refl p (fits o e us r))
        (cong (_+ break-end (suc j) (take (e ∸ o) (drop o us))) (n∸n o))
