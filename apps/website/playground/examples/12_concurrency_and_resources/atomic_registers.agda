module atomic_registers where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Atomic registers, compare-and-swap, and interleavings.
--
-- Threads share one register. Each thread is a small state machine whose
-- every step is one atomic action on the register: a read, a write, or a
-- compare-and-swap. A schedule is any list of thread numbers, and running
-- it performs one step of the named thread at a time, so every interleaving
-- of the threads' atomic actions is some schedule. Proved, for every number
-- of threads and every schedule:
--
-- * a counter incremented by a CAS retry loop never loses an increment: the
--   register always equals its start value plus the number of threads that
--   have finished, so when all n have finished it holds start + n;
-- * a spin lock built from CAS gives mutual exclusion: at most one thread
--   is ever in its critical section, and the lock word is 1 exactly when
--   one is.
--
-- By contrast, a counter incremented by a plain read followed by a plain
-- write loses an update under one schedule, which is computed below. These
-- are safety properties; progress (that the loops finish under a fair
-- schedule) is not proved, only computed for a round-robin schedule.

infixr 4 _×_
infixr 5 _∷ᵥ_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

------------------------------------------------------------------------
-- Arithmetic.

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

+-zero : ∀ n → n + zero ≡ n
+-zero zero    = refl
+-zero (suc n) = cong suc (+-zero n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-zero n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

+-one : ∀ n → n + 1 ≡ suc n
+-one n = trans (+-suc n 0) (cong suc (+-zero n))

+-cancelʳ : ∀ a b k → a + k ≡ b + k → a ≡ b
+-cancelʳ a b zero    p = trans (sym (+-zero a)) (trans p (+-zero b))
+-cancelʳ a b (suc k) p = +-cancelʳ a b k (suc-inj (trans (sym (+-suc a k)) (trans p (+-suc b k))))
  where
    suc-inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
    suc-inj refl = refl

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero    zero    p = refl
==-sound (suc m) (suc n) p = cong suc (==-sound m n p)
==-sound zero    (suc n) ()
==-sound (suc m) zero    ()

------------------------------------------------------------------------
-- Threads, schedules, and counting.

data Fin : Nat → Set where
  fzero : ∀ {n} → Fin (suc n)
  fsuc  : ∀ {n} → Fin n → Fin (suc n)

data Vec (A : Set) : Nat → Set where
  []   : Vec A zero
  _∷ᵥ_ : ∀ {n} → A → Vec A n → Vec A (suc n)

lookup : ∀ {A n} → Vec A n → Fin n → A
lookup (x ∷ᵥ _)  fzero    = x
lookup (_ ∷ᵥ xs) (fsuc i) = lookup xs i

update : ∀ {A n} → Vec A n → Fin n → A → Vec A n
update (x ∷ᵥ xs) fzero    y = y ∷ᵥ xs
update (x ∷ᵥ xs) (fsuc i) y = x ∷ᵥ update xs i y

replicate : ∀ {A} n → A → Vec A n
replicate zero    x = []
replicate (suc n) x = x ∷ᵥ replicate n x

-- The number of threads with some property, weighted 0 or 1 by w.
count : ∀ {S n} → (S → Nat) → Vec S n → Nat
count w []        = 0
count w (s ∷ᵥ ss) = w s + count w ss

-- Replacing one thread's state changes the count by the difference of the
-- weights of the new and old states.
count-update : ∀ {S n} (w : S → Nat) (ts : Vec S n) i s' →
  count w (update ts i s') + w (lookup ts i) ≡ count w ts + w s'
count-update w (s ∷ᵥ ts) fzero s' =
  trans (+-assoc (w s') (count w ts) (w s))
  (trans (cong (w s' +_) (+-comm (count w ts) (w s)))
  (trans (sym (+-assoc (w s') (w s) (count w ts)))
  (trans (cong (_+ count w ts) (+-comm (w s') (w s)))
  (trans (+-assoc (w s) (w s') (count w ts))
  (trans (cong (w s +_) (+-comm (w s') (count w ts)))
         (sym (+-assoc (w s) (count w ts) (w s'))))))))
count-update w (s ∷ᵥ ts) (fsuc i) s' =
  trans (+-assoc (w s) (count w (update ts i s')) (w (lookup ts i)))
  (trans (cong (w s +_) (count-update w ts i s'))
         (sym (+-assoc (w s) (count w ts) (w s'))))

-- A system of n threads with states in S over one register. A thread's step
-- reads its own state and the register and returns both, updated.
Config : Set → Nat → Set
Config S n = Vec S n × Nat

step : ∀ {S n} → (S → Nat → S × Nat) → Fin n → Config S n → Config S n
step act i (ts , r) = update ts i (fst (act (lookup ts i) r)) , snd (act (lookup ts i) r)

run : ∀ {S n} → (S → Nat → S × Nat) → List (Fin n) → Config S n → Config S n
run act []       c = c
run act (i ∷ is) c = run act is (step act i c)

-- The register operations, each one atomic.
cas : Nat → Nat → Nat → Bool × Nat     -- register, expected, new
cas r e n with r == e
... | true  = true , n
... | false = false , r

------------------------------------------------------------------------
-- A counter incremented by a CAS loop:
--
--   loop: v ← read x; if CAS(x, v, v + 1) then done else goto loop

data Inc : Set where
  start  : Inc
  loaded : Nat → Inc
  done   : Inc

finished : Inc → Nat
finished done = 1
finished _    = 0

afterCas : Bool × Nat → Inc × Nat
afterCas (true  , r) = done , r
afterCas (false , r) = start , r

increment : Inc → Nat → Inc × Nat
increment start      r = loaded r , r
increment (loaded v) r = afterCas (cas r v (suc v))
increment done       r = done , r

-- Each step balances: the register grows by one exactly when the thread
-- finishes.
increment-balance : ∀ s r →
  snd (increment s r) + finished s ≡ r + finished (fst (increment s r))
increment-balance start      r = refl
increment-balance done       r = refl
increment-balance (loaded v) r with r == v in eq
... | true  = trans (+-zero (suc v)) (trans (cong suc (sym (==-sound r v eq))) (sym (+-one r)))
... | false = refl

-- The invariant: the register is its start value plus the finished threads.
NoLostUpdate : ∀ {n} → Nat → Config Inc n → Set
NoLostUpdate x₀ (ts , r) = r ≡ x₀ + count finished ts

increment-preserves : ∀ {n} x₀ (i : Fin n) c → NoLostUpdate x₀ c → NoLostUpdate x₀ (step increment i c)
increment-preserves x₀ i (ts , r) inv =
  +-cancelʳ _ _ (finished s)
    (trans (increment-balance s r)
    (trans (cong (_+ finished s') inv)
    (trans (+-assoc x₀ (count finished ts) (finished s'))
    (trans (cong (x₀ +_) (sym (count-update finished ts i s')))
           (sym (+-assoc x₀ (count finished (update ts i s')) (finished s)))))))
  where
    s  = lookup ts i
    s' = fst (increment s r)

run-preserves : ∀ {n} x₀ (is : List (Fin n)) c → NoLostUpdate x₀ c → NoLostUpdate x₀ (run increment is c)
run-preserves x₀ []       c inv = inv
run-preserves x₀ (i ∷ is) c inv = run-preserves x₀ is (step increment i c) (increment-preserves x₀ i c inv)

count-start : ∀ n → count finished (replicate n start) ≡ 0
count-start zero    = refl
count-start (suc n) = count-start n

-- From the initial configuration, under every schedule, the register is
-- the start value plus the number of finished increments.
no-lost-update : ∀ n x₀ (is : List (Fin n)) →
  NoLostUpdate x₀ (run increment is (replicate n start , x₀))
no-lost-update n x₀ is =
  run-preserves x₀ is _ (sym (trans (cong (x₀ +_) (count-start n)) (+-zero x₀)))

-- When every thread has finished, the register holds x₀ + n.
count-done : ∀ n → count finished (replicate n done) ≡ n
count-done zero    = refl
count-done (suc n) = cong suc (count-done n)

all-increments-counted : ∀ n x₀ (is : List (Fin n)) →
  fst (run increment is (replicate n start , x₀)) ≡ replicate n done →
  snd (run increment is (replicate n start , x₀)) ≡ x₀ + n
all-increments-counted n x₀ is all-done =
  trans (no-lost-update n x₀ is)
  (trans (cong (λ ts → x₀ + count finished ts) all-done) (cong (x₀ +_) (count-done n)))

------------------------------------------------------------------------
-- A plain read followed by a plain write:  v ← read x; write x (v + 1).

data Racy : Set where
  rstart  : Racy
  rloaded : Nat → Racy
  rdone   : Racy

racy : Racy → Nat → Racy × Nat
racy rstart      r = rloaded r , r
racy (rloaded v) r = rdone , suc v
racy rdone       r = rdone , r

t₀ t₁ : Fin 2
t₀ = fzero
t₁ = fsuc fzero

-- Both threads read 0 before either writes, so one increment is lost.
lost-update : run racy (t₀ ∷ t₁ ∷ t₀ ∷ t₁ ∷ []) (replicate 2 rstart , 0)
            ≡ (rdone ∷ᵥ rdone ∷ᵥ [] , 1)
lost-update = refl

-- The same interleaving of the CAS loop: thread 1's CAS fails and it
-- retries, and both increments land.
cas-retries : run increment (t₀ ∷ t₁ ∷ t₀ ∷ t₁ ∷ t₁ ∷ t₁ ∷ []) (replicate 2 start , 0)
            ≡ (done ∷ᵥ done ∷ᵥ [] , 2)
cas-retries = refl

------------------------------------------------------------------------
-- A spin lock:  acquire: CAS(lock, 0, 1) until it succeeds;
--               critical section; release: write lock 0.

data Locker : Set where
  idle     : Locker
  critical : Locker
  left     : Locker

inside : Locker → Nat
inside critical = 1
inside _        = 0

acquired : Bool × Nat → Locker × Nat
acquired (true  , l) = critical , l
acquired (false , l) = idle , l

locker : Locker → Nat → Locker × Nat
locker idle     l = acquired (cas l 0 1)
locker critical l = left , 0
locker left     l = left , l

infix 4 _≤_

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

-- The lock word counts the threads inside, and that count is at most one.
record Exclusive {n} (c : Config Locker n) : Set where
  field
    word   : snd c ≡ count inside (fst c)
    atMost : count inside (fst c) ≤ 1

open Exclusive using (word; atMost)

data ⊥ : Set where

-- No a + 1 is at most zero.
+1≰0 : ∀ a → a + 1 ≤ 0 → ⊥
+1≰0 zero    ()
+1≰0 (suc a) ()

absurd : ∀ {A : Set} → ⊥ → A
absurd ()

-- If a + 1 is at most one, a is zero.
squeeze : ∀ a b → a + 1 ≡ b → b ≤ 1 → a ≡ 0
squeeze zero    b e q = refl
squeeze (suc a) .(suc (a + 1)) refl (s≤s q) = absurd (+1≰0 a q)

≤1-of : ∀ {k} → k ≡ 1 → k ≤ 1
≤1-of refl = s≤s z≤n

≤1-of0 : ∀ {k} → k ≡ 0 → k ≤ 1
≤1-of0 refl = z≤n

≤-subst : ∀ {a b} → a ≡ b → b ≤ 1 → a ≤ 1
≤-subst refl p = p

-- Three facts about the count of threads inside, after thread i moves.
-- Its state is unchanged, so the count is too:
lock-same : ∀ {n} (ts : Vec Locker n) i s → lookup ts i ≡ s →
            count inside (update ts i s) ≡ count inside ts
lock-same ts i s eq =
  +-cancelʳ _ _ (inside s)
    (trans (cong (λ x → count inside (update ts i s) + inside x) (sym eq))
           (count-update inside ts i s))

-- It enters when no thread is inside, so then exactly one is:
lock-enter : ∀ {n} (ts : Vec Locker n) i → lookup ts i ≡ idle → count inside ts ≡ 0 →
             count inside (update ts i critical) ≡ 1
lock-enter ts i eq none =
  +-cancelʳ _ _ 0
    (trans (cong (λ x → count inside (update ts i critical) + inside x) (sym eq))
    (trans (count-update inside ts i critical) (cong (_+ 1) none)))

-- It leaves, and at most one was inside, so then none is:
lock-leave : ∀ {n} (ts : Vec Locker n) i → lookup ts i ≡ critical → count inside ts ≤ 1 →
             count inside (update ts i left) ≡ 0
lock-leave ts i eq atMost₁ =
  squeeze _ _ (trans (cong (λ x → count inside (update ts i left) + inside x) (sym eq))
                     (trans (count-update inside ts i left) (+-zero (count inside ts))))
          atMost₁

locker-preserves : ∀ {n} (i : Fin n) c → Exclusive c → Exclusive (step locker i c)
locker-preserves i (ts , l) ex with lookup ts i in eq
... | critical = record { word = sym gone ; atMost = ≤1-of0 gone }
  where
    gone = lock-leave ts i eq (atMost ex)
... | left = record { word = trans (word ex) (sym same) ; atMost = ≤-subst same (atMost ex) }
  where
    same = lock-same ts i left eq
... | idle with l == 0 in free
...   | true = record { word = sym one ; atMost = ≤1-of one }
  where
    one = lock-enter ts i eq (trans (sym (word ex)) (==-sound l 0 free))
...   | false = record { word = trans (word ex) (sym same) ; atMost = ≤-subst same (atMost ex) }
  where
    same = lock-same ts i idle eq

count-idle : ∀ n → count inside (replicate n idle) ≡ 0
count-idle zero    = refl
count-idle (suc n) = count-idle n

lock-run : ∀ {n} (is : List (Fin n)) c → Exclusive c → Exclusive (run locker is c)
lock-run []       c ex = ex
lock-run (i ∷ is) c ex = lock-run is (step locker i c) (locker-preserves i c ex)

-- Mutual exclusion: from an open lock, under every schedule, at most one
-- thread is in its critical section.
mutual-exclusion : ∀ n (is : List (Fin n)) →
  count inside (fst (run locker is (replicate n idle , 0))) ≤ 1
mutual-exclusion n is =
  atMost (lock-run is _ (record { word = sym (count-idle n) ; atMost = at-zero (count-idle n) }))
  where
    at-zero : ∀ {k} → k ≡ 0 → k ≤ 1
    at-zero refl = z≤n

-- A computed run of three threads contending for the lock.
three : Vec Locker 3
three = fst (run locker (fzero ∷ fsuc fzero ∷ fsuc (fsuc fzero) ∷ fzero ∷ fsuc fzero ∷ []) (replicate 3 idle , 0))

contended : three ≡ left ∷ᵥ critical ∷ᵥ idle ∷ᵥ []
contended = refl
