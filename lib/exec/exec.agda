{-# OPTIONS --safe --without-K #-}

module exec where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A child is polled until it ends or a deadline passes; then both captured
-- streams are read, but only if neither exceeds the output limit.
-- Native output callbacks observe growing captures without changing the
-- collected status or bytes. Their delivery timing is covered by a process
-- handshake test, not by this polling model.

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

infix 3 ¬_

¬_ : Set → Set
¬ A = A → ⊥

infix 4 _≢_ _≤_ _<_

_≢_ : ∀ {A : Set} → A → A → Set
x ≢ y = ¬ (x ≡ y)

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

<-irrefl : ∀ {n} → ¬ (n < n)
<-irrefl (s≤s p) = <-irrefl p

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n q = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

------------------------------------------------------------------------
-- A timeout is not an exit status

data Status : Set where
  exited signaled : ℕ → Status
  timed-out : Status

exited≢timed-out : ∀ {code} → exited code ≢ timed-out
exited≢timed-out ()

signaled≢timed-out : ∀ {signal} → signaled signal ≢ timed-out
signaled≢timed-out ()

-- Poll a child that needs `t` more polls to end with status `s`, when the
-- deadline is `d` polls away. Each poll looks for the child's end first.
wait : (d t : ℕ) → Status → Status
wait d zero s = s
wait zero (suc t) s = timed-out
wait (suc d) (suc t) s = wait d t s

-- A child that ends by the deadline keeps its own status: an exit code, zero
-- or not, is never lost or replaced.
wait-ended : ∀ {d t} s → t ≤ d → wait d t s ≡ s
wait-ended s z≤n = refl
wait-ended s (s≤s p) = wait-ended s p

-- A child that outlives the deadline is reported as timed out, whatever
-- status it would have had.
wait-expired : ∀ {d t} s → d < t → wait d t s ≡ timed-out
wait-expired {zero} s (s≤s p) = refl
wait-expired {suc d} s (s≤s p) = wait-expired s p

-- A reported timeout is genuine: the deadline really passed first.
timed-out⇒expired : ∀ d t s → s ≢ timed-out → wait d t s ≡ timed-out → d < t
timed-out⇒expired d zero s s≢ p = ⊥-elim (s≢ p)
timed-out⇒expired zero (suc t) s s≢ p = s≤s z≤n
timed-out⇒expired (suc d) (suc t) s s≢ p = s≤s (timed-out⇒expired d t s s≢ p)

-- A reported exit code is the child's own: waiting never invents one.
wait-exited : ∀ d t s code → wait d t s ≡ exited code → s ≡ exited code
wait-exited d zero s code p = p
wait-exited zero (suc t) s code ()
wait-exited (suc d) (suc t) s code p = wait-exited d t s code p

-- So a failing exit in time is never mistaken for a timeout.
failure≢timeout : ∀ {d t} code → t ≤ d → wait d t (exited code) ≢ timed-out
failure≢timeout {d} {t} code t≤d p =
  <-irrefl (≤-trans (timed-out⇒expired d t (exited code) exited≢timed-out p) t≤d)

------------------------------------------------------------------------
-- Captured output is bounded and never truncated

length : List ℕ → ℕ
length [] = zero
length (b ∷ bs) = suc (length bs)

-- The size test made before a capture file is read.
fits : ℕ → List ℕ → Bool
fits n [] = true
fits zero (b ∷ bs) = false
fits (suc n) (b ∷ bs) = fits n bs

fits⇒≤ : ∀ n bs → fits n bs ≡ true → length bs ≤ n
fits⇒≤ n [] p = z≤n
fits⇒≤ zero (b ∷ bs) ()
fits⇒≤ (suc n) (b ∷ bs) p = s≤s (fits⇒≤ n bs p)

≤⇒fits : ∀ {n} bs → length bs ≤ n → fits n bs ≡ true
≤⇒fits [] p = refl
≤⇒fits (b ∷ bs) (s≤s p) = ≤⇒fits bs p

record Result : Set where
  constructor result
  field
    status : Status
    stdout stderr : List ℕ

open Result using (stdout; stderr)

-- Either both streams fit and are returned whole, or there is no result.
collect : (limit : ℕ) → Status → (out err : List ℕ) → Maybe Result
collect limit s out err with fits limit out | fits limit err
... | true | true = just (result s out err)
... | true | false = nothing
... | false | _ = nothing

-- A result carries the observed status and both streams unchanged: output is
-- never silently cut to the limit.
collect-faithful : ∀ limit s out err r →
  collect limit s out err ≡ just r → r ≡ result s out err
collect-faithful limit s out err r p with fits limit out | fits limit err
collect-faithful limit s out err .(result s out err) refl | true | true = refl
collect-faithful limit s out err r () | true | false
collect-faithful limit s out err r () | false | _

-- A result never holds more than the limit on either stream.
collect-stdout : ∀ limit s out err r →
  collect limit s out err ≡ just r → length (stdout r) ≤ limit
collect-stdout limit s out err r p with fits limit out in fit | fits limit err
collect-stdout limit s out err .(result s out err) refl | true | true =
  fits⇒≤ limit out fit
collect-stdout limit s out err r () | true | false
collect-stdout limit s out err r () | false | _

collect-stderr : ∀ limit s out err r →
  collect limit s out err ≡ just r → length (stderr r) ≤ limit
collect-stderr limit s out err r p with fits limit out | fits limit err in fit
collect-stderr limit s out err .(result s out err) refl | true | true =
  fits⇒≤ limit err fit
collect-stderr limit s out err r () | true | false
collect-stderr limit s out err r () | false | _

-- Output within the limit is always captured, exactly at the limit included.
collect-within : ∀ limit s out err → length out ≤ limit → length err ≤ limit →
  collect limit s out err ≡ just (result s out err)
collect-within limit s out err p q rewrite ≤⇒fits out p | ≤⇒fits err q = refl

------------------------------------------------------------------------
-- A path within a directory

infixr 5 _++_

_++_ : List ℕ → List ℕ → List ℕ
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- The directory itself, or its text followed by a separator and the rest.
data Within (slash : ℕ) (directory : List ℕ) : List ℕ → Set where
  itself : Within slash directory directory
  below : ∀ rest → Within slash directory (directory ++ slash ∷ rest)

-- A sibling whose name only extends the directory's name is not within it.
sibling : ∀ slash c directory rest → c ≢ slash →
  ¬ Within slash directory (directory ++ c ∷ rest)
sibling slash c directory rest c≢ w = go directory w refl
  where
  head-equal : ∀ {x y : ℕ} {xs ys} → x ∷ xs ≡ y ∷ ys → x ≡ y
  head-equal refl = refl

  tail-equal : ∀ {x y : ℕ} {xs ys} → x ∷ xs ≡ y ∷ ys → xs ≡ ys
  tail-equal refl = refl

  longer : ∀ xs {ys} → xs ≡ xs ++ c ∷ ys → ⊥
  longer [] ()
  longer (x ∷ xs) p = longer xs (tail-equal p)

  separated : ∀ xs {ys zs} → xs ++ slash ∷ ys ≡ xs ++ c ∷ zs → ⊥
  separated [] p = c≢ (sym (head-equal p))
    where
    sym : ∀ {x y : ℕ} → x ≡ y → y ≡ x
    sym refl = refl
  separated (x ∷ xs) p = separated xs (tail-equal p)

  go : ∀ d {path} → Within slash d path → path ≡ d ++ c ∷ rest → ⊥
  go d itself p = longer d p
  go d (below _) p = separated d p

------------------------------------------------------------------------

-- Time is modelled as a count of polls and a child as the status it ends
-- with. This does not prove that the operating system reports that status,
-- that the clock is monotone, that a timed-out child is killed and reaped, or
-- that private files are removed. It is not a refinement proof of the OxCaml
-- code; the executable cases cover real processes.
