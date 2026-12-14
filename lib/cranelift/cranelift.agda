{-# OPTIONS --safe --without-K #-}

module cranelift where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Int using (Int; pos; negsuc)

-- The command buffer reserves space before publishing an instruction. The
-- model records remaining capacity rather than assuming allocation succeeds.
reserve : Nat → Nat → Maybe Nat
reserve remaining zero = just remaining
reserve zero (suc requested) = nothing
reserve (suc remaining) (suc requested) = reserve remaining requested

exact-capacity : ∀ n → reserve n n ≡ just zero
exact-capacity zero = refl
exact-capacity (suc n) = exact-capacity n

over-capacity : ∀ n → reserve n (suc n) ≡ nothing
over-capacity zero = refl
over-capacity (suc n) = over-capacity n

choose : ∀ {A : Set} → Bool → A → A → A
choose true yes no = yes
choose false yes no = no

branch-true : ∀ {A : Set} (yes no : A) → choose true yes no ≡ yes
branch-true yes no = refl

branch-false : ∀ {A : Set} (yes no : A) → choose false yes no ≡ no
branch-false yes no = refl

-- A verified function can contribute a fragment while the byte budget lasts.
-- Successful publication requires a completed write.
snapshot : Bool → Nat → Nat → Maybe Nat
snapshot false remaining requested = nothing
snapshot true remaining requested = reserve remaining requested

snapshot-verified : ∀ verified remaining requested rest →
  snapshot verified remaining requested ≡ just rest → verified ≡ true
snapshot-verified false remaining requested rest ()
snapshot-verified true remaining requested rest accepted = refl

snapshot-exact-limit : ∀ size → snapshot true size size ≡ just zero
snapshot-exact-limit size = exact-capacity size

snapshot-over-limit : ∀ size → snapshot true size (suc size) ≡ nothing
snapshot-over-limit size = over-capacity size

continue : Maybe Nat → Nat → Maybe Nat
continue nothing _ = nothing
continue (just remaining) requested = reserve remaining requested

-- Batching fragments and writing them separately spend the same budget.
snapshot-fragments : ∀ remaining first second →
  snapshot true remaining (first + second) ≡
  continue (snapshot true remaining first) second
snapshot-fragments remaining zero second = refl
snapshot-fragments zero (suc first) second = refl
snapshot-fragments (suc remaining) (suc first) second =
  snapshot-fragments remaining first second

-- Forget the state carried beside the fuel. A header can always stop,
-- even on the first visit, but only a positive fuel can enter the body.
-- The indices are initial fuel, body executions and fuel at the exit.
data Loop : Nat → Nat → Nat → Set where
  stop : ∀ fuel → Loop fuel zero fuel
  backedge : ∀ fuel count left →
    Loop fuel count left → Loop (suc fuel) (suc count) left

loop-accounting : ∀ fuel count left →
  Loop fuel count left → reserve fuel count ≡ just left
loop-accounting fuel zero fuel (stop .fuel) = refl
loop-accounting (suc fuel) (suc count) left (backedge .fuel .count .left loop) =
  loop-accounting fuel count left loop

-- Estimated natural division (decision 1306). The bridge refines a
-- floating estimate q₁ of the quotient of x by d and then corrects it
-- with signed integer words: twice it adds d to a negative remainder,
-- then once it subtracts d from a remainder of at least d. Model those
-- words as unbounded integers. Below d ≤ 2⁶², every value the correction
-- forms lies in [−2d, 2d) and fits a signed word.

-- a ⊖ b is a − b.
_⊖_ : Nat → Nat → Int
a ⊖ zero = pos a
zero ⊖ suc b = negsuc b
suc a ⊖ suc b = a ⊖ b

plus : Int → Nat → Int
plus (pos a) b = pos (a + b)
plus (negsuc a) b = b ⊖ suc a

minus : Int → Nat → Int
minus (pos a) b = a ⊖ b
minus (negsuc a) b = negsuc (a + b)

negative : Int → Bool
negative (pos _) = false
negative (negsuc _) = true

at-least : Nat → Nat → Bool
at-least _ zero = true
at-least zero (suc _) = false
at-least (suc a) (suc b) = at-least a b

reaches : Int → Nat → Bool
reaches (pos a) b = at-least a b
reaches (negsuc _) _ = false

record Words : Set where
  constructor words
  field
    quotient : Int
    remainder : Int

raise : Nat → Words → Words
raise d (words q r) = choose (negative r) (words (minus q 1) (plus r d)) (words q r)

lower : Nat → Words → Words
lower d (words q r) = choose (reaches r d) (words (plus q 1) (minus r d)) (words q r)

correct : Nat → Words → Words
correct d w = lower d (raise d (raise d w))

-- The hypothesis about the floating refinement. Write the divisor as
-- d = suc (r + k), so that the true remainder r is below it, and let q
-- be the true quotient. The estimate lies between q − 1 and q + 2. Its
-- remainder x − q₁d is then r + d, r, r − d or r − 2d.
data Near (q r k : Nat) : Words → Set where
  under : Near q r k (words (q ⊖ 1) (pos (r + suc (r + k))))
  exact : Near q r k (words (pos q) (pos r))
  over : Near q r k (words (pos (suc q)) (r ⊖ suc (r + k)))
  twice : Near q r k
    (words (pos (suc (suc q))) (r ⊖ (suc (r + k) + suc (r + k))))

zero-right : (a : Nat) → a + zero ≡ a
zero-right zero = refl
zero-right (suc a) rewrite zero-right a = refl

shift : (a b : Nat) → a + suc b ≡ suc (a + b)
shift zero b = refl
shift (suc a) b rewrite shift a b = refl

short : (r k : Nat) → at-least r (suc (r + k)) ≡ false
short zero k = refl
short (suc r) k = short r k

long : (r k : Nat) → at-least (r + k) k ≡ true
long r zero = refl
long r (suc k) rewrite shift r k = long r k

cancel : (r k : Nat) → (r + k) ⊖ k ≡ pos r
cancel r zero rewrite zero-right r = refl
cancel r (suc k) rewrite shift r k = cancel r k

gap : (r k c : Nat) → r ⊖ (suc (r + k) + c) ≡ negsuc (k + c)
gap zero k c = refl
gap (suc r) k c = gap r k c

gap-one : (r k : Nat) → r ⊖ suc (r + k) ≡ negsuc k
gap-one r k with gap r k zero
... | same rewrite zero-right (r + k) | zero-right k = same

-- Adding d to r − d, or to r − 2d, steps one divisor up.
up : (d k : Nat) → d ⊖ suc (k + d) ≡ negsuc k
up zero k rewrite zero-right k = refl
up (suc d) k rewrite shift k d = up d k

restore : (r k : Nat) → plus (negsuc k) (suc (r + k)) ≡ pos r
restore r k = cancel r k

predecessor : (q : Nat) → plus (q ⊖ 1) 1 ≡ pos q
predecessor zero = refl
predecessor (suc q) rewrite shift q zero | zero-right q = refl

-- The correction returns the true quotient and remainder from each of
-- the four estimates.
corrected : ∀ {q r k w} → Near q r k w →
  correct (suc (r + k)) w ≡ words (pos q) (pos r)
corrected {q} {r} {k} under
  rewrite long r (suc (r + k)) | cancel r (suc (r + k)) | predecessor q
  = refl
corrected {r = r} {k} exact rewrite short r k = refl
corrected {r = r} {k} over
  rewrite gap-one r k | restore r k | short r k = refl
corrected {r = r} {k} twice
  rewrite gap r k (suc (r + k)) | up (suc (r + k)) k | restore r k
        | short r k = refl

-- An arena of suc m words, a power of two, receives every load and store
-- (decision 1338). The bridge masks a byte offset with 8(suc m) − 8, which
-- for a power of two equals 8 times the word index modulo suc m. The model
-- states the word index as that remainder. That the bitwise mask computes it
-- is a fact about the hardware, not proved here.
module ArenaAccess where
  open import Agda.Builtin.Nat using (mod-helper; _==_)

  data AtMost : Nat → Nat → Set where
    none : ∀ {m} → AtMost zero m
    more : ∀ {n m} → AtMost n m → AtMost (suc n) (suc m)

  left : ∀ a b c → AtMost (a + b) c → AtMost a c
  left zero b c fits = none
  left (suc a) b (suc c) (more fits) = more (left a b c fits)

  same : ∀ m → AtMost m m
  same zero = none
  same (suc m) = more (same m)

  slide : ∀ k j m → AtMost (k + suc j) m → AtMost (suc k + j) m
  slide zero j m fits = fits
  slide (suc k) j (suc m) (more fits) = more (slide k j m fits)

  -- The remainder stays below the word count while its accumulator and
  -- countdown together stay within the divisor.
  below : ∀ k m n j → AtMost (k + j) m → AtMost (mod-helper k m n j) m
  below k m zero j fits = left k j m fits
  below k m (suc n) zero fits = below 0 m n m (same m)
  below k m (suc n) (suc j) fits = below (suc k) m n j (slide k j m fits)

  -- Every masked word index lies inside the arena.
  masked : Nat → Nat → Nat
  masked m offset = mod-helper 0 m offset m

  inside : ∀ m offset → AtMost (masked m offset) m
  inside m offset = below 0 m offset m (same m)

  -- A store under a false condition writes the scratch word 0, so every
  -- allocated word, from index 1 on, keeps its value.
  Memory : Set
  Memory = Nat → Nat

  write : Memory → Nat → Nat → Memory
  write memory index stored at = choose (at == index) stored (memory at)

  store-if : Bool → Memory → Nat → Nat → Memory
  store-if true memory index stored = write memory index stored
  store-if false memory index stored = write memory 0 stored

  unselected : ∀ memory index stored at →
    store-if false memory index stored (suc at) ≡ memory (suc at)
  unselected memory index stored at = refl

  -- The selected arm's value ignores any word the other arm loaded.
  discarded : ∀ {A : Set} (selected : A) (loaded : A) →
    choose true selected loaded ≡ selected
  discarded selected loaded = refl

-- The laws describe reservation, branching, fuel, snapshot publication and
-- the integer correction of estimated division.
-- Executable tests exercise the builder, verifier, linked object and snapshot
-- output, and domain ownership at the implementation boundary.
