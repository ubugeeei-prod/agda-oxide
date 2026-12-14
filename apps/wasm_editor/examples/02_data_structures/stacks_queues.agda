module stacks_queues where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Equality, arithmetic and order

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

subst : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

+-identityʳ : ∀ n → n + zero ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-assoc : ∀ m n p → (m + n) + p ≡ m + (n + p)
+-assoc zero    n p = refl
+-assoc (suc m) n p = cong suc (+-assoc m n p)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-identityʳ n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

infix 4 _≤_

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

+-monoʳ-≤ : ∀ k {m n} → m ≤ n → k + m ≤ k + n
+-monoʳ-≤ zero    p = p
+-monoʳ-≤ (suc k) p = s≤s (+-monoʳ-≤ k p)

------------------------------------------------------------------------
-- The list model

module _ {A : Set} where

  infixr 5 _++_

  _++_ : List A → List A → List A
  []       ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  reverse : List A → List A
  reverse []       = []
  reverse (x ∷ xs) = reverse xs ++ (x ∷ [])

  length : List A → Nat
  length []       = zero
  length (_ ∷ xs) = suc (length xs)

  ++-identityʳ : (xs : List A) → xs ++ [] ≡ xs
  ++-identityʳ []       = refl
  ++-identityʳ (x ∷ xs) = cong (x ∷_) (++-identityʳ xs)

  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  reverse-++ : (xs ys : List A) → reverse (xs ++ ys) ≡ reverse ys ++ reverse xs
  reverse-++ []       ys = sym (++-identityʳ (reverse ys))
  reverse-++ (x ∷ xs) ys =
    trans (cong (_++ (x ∷ [])) (reverse-++ xs ys)) (++-assoc (reverse ys) (reverse xs) (x ∷ []))

  reverse-involutive : (xs : List A) → reverse (reverse xs) ≡ xs
  reverse-involutive []       = refl
  reverse-involutive (x ∷ xs) =
    trans (reverse-++ (reverse xs) (x ∷ [])) (cong (x ∷_) (reverse-involutive xs))

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

infixr 4 _,_

------------------------------------------------------------------------
-- Stacks: last in, first out

module Stack {A : Set} where

  Stack : Set
  Stack = List A

  empty : Stack
  empty = []

  push : A → Stack → Stack
  push = _∷_

  pop : Stack → Maybe (A × Stack)
  pop []      = nothing
  pop (x ∷ s) = just (x , s)

  top : Stack → Maybe A
  top []      = nothing
  top (x ∷ _) = just x

  size : Stack → Nat
  size = length

  pop-push : ∀ x s → pop (push x s) ≡ just (x , s)
  pop-push x s = refl

  top-push : ∀ x s → top (push x s) ≡ just x
  top-push x s = refl

  size-push : ∀ x s → size (push x s) ≡ suc (size s)
  size-push x s = refl

  -- Popping fails exactly on the empty stack.
  pop-empty : ∀ s → pop s ≡ nothing → s ≡ empty
  pop-empty []      _  = refl
  pop-empty (x ∷ s) ()

  -- Popping undoes pushing.
  push-pop : ∀ s {x s′} → pop s ≡ just (x , s′) → push x s′ ≡ s
  push-pop (x ∷ s) refl = refl

------------------------------------------------------------------------
-- Queues: two lists with an amortized constant-time reversal

module Queue {A : Set} where

  -- The front holds the oldest elements in order; the back holds the
  -- newest, most recent first. The queue stands for front ++ reverse back.
  record Queue : Set where
    constructor queue
    field
      front back : List A

  open Queue using (front; back)

  toList : Queue → List A
  toList (queue f b) = f ++ reverse b

  empty : Queue
  empty = queue [] []

  enqueue : A → Queue → Queue
  enqueue x (queue f b) = queue f (x ∷ b)

  -- An empty front is refilled by reversing the back: the only costly step.
  dequeue : Queue → Maybe (A × Queue)
  dequeue (queue (x ∷ f) b) = just (x , queue f b)
  dequeue (queue [] b) with reverse b
  ... | []    = nothing
  ... | x ∷ f = just (x , queue f [])

  ----------------------------------------------------------------------
  -- Correctness against the list model

  toList-empty : toList empty ≡ []
  toList-empty = refl

  toList-enqueue : ∀ x q → toList (enqueue x q) ≡ toList q ++ (x ∷ [])
  toList-enqueue x (queue f b) = sym (++-assoc f (reverse b) (x ∷ []))

  -- A queue that yields nothing stands for the empty list...
  dequeue-nothing : ∀ q → dequeue q ≡ nothing → toList q ≡ []
  dequeue-nothing (queue (x ∷ f) b) ()
  dequeue-nothing (queue [] b) p with reverse b
  dequeue-nothing (queue [] b) p | []    = refl
  dequeue-nothing (queue [] b) () | _ ∷ _

  -- ...and a dequeued element is the head of the model.
  dequeue-just : ∀ q {x q′} → dequeue q ≡ just (x , q′) → toList q ≡ x ∷ toList q′
  dequeue-just (queue (x ∷ f) b) refl = refl
  dequeue-just (queue [] b) p with reverse b
  dequeue-just (queue [] b) () | []
  dequeue-just (queue [] b) refl | x ∷ f = cong (x ∷_) (sym (++-identityʳ f))

  ----------------------------------------------------------------------
  -- Amortized cost: every operation costs at most two, on average
  --
  -- The potential is the length of the back list. Enqueueing costs one step
  -- and raises the potential by one. Dequeueing from a non-empty front costs
  -- one step. Refilling costs one step per reversed element and spends the
  -- whole potential.

  data Op : Set where
    enq : A → Op
    deq : Op

  Φ : Queue → Nat
  Φ q = length (back q)

  cost : Op → Queue → Nat
  cost (enq x) q                 = 1
  cost deq     (queue (x ∷ f) b) = 1
  cost deq     (queue [] b)      = suc (length b)

  step : Op → Queue → Queue
  step (enq x) q = enqueue x q
  step deq     q with dequeue q
  ... | nothing      = empty
  ... | just (_ , r) = r

  amortized : ∀ o q → cost o q + Φ (step o q) ≤ 2 + Φ q
  amortized (enq x) q                 = ≤-refl
  amortized deq     (queue (x ∷ f) b) = ≤-step ≤-refl
  amortized deq     (queue [] b) with reverse b
  ... | []    = subst (_≤ 2 + length b) (sym (+-identityʳ (suc (length b)))) (≤-step ≤-refl)
  ... | _ ∷ _ = subst (_≤ 2 + length b) (sym (+-identityʳ (suc (length b)))) (≤-step ≤-refl)

  run : List Op → Queue → Queue
  run []       q = q
  run (o ∷ os) q = run os (step o q)

  totalCost : List Op → Queue → Nat
  totalCost []       q = 0
  totalCost (o ∷ os) q = cost o q + totalCost os (step o q)

  -- Two units per operation.
  budget : List Op → Nat
  budget []       = 0
  budget (_ ∷ os) = 2 + budget os

  -- Rearranging one step of the telescoping sum.
  private
    shuffle : ∀ c t φ b φ′ φ₀ → c + φ′ ≤ 2 + φ₀ → t + φ ≤ b + φ′ → (c + t) + φ ≤ (2 + b) + φ₀
    shuffle c t φ b φ′ φ₀ p q =
      subst (_≤ (2 + b) + φ₀) (sym (+-assoc c t φ))
        (≤-trans (+-monoʳ-≤ c q)
          (subst (_≤ (2 + b) + φ₀) (swap b c φ′)
            (subst (b + (c + φ′) ≤_) (swap′ b φ₀) (+-monoʳ-≤ b p))))
      where
      swap : ∀ b c φ′ → b + (c + φ′) ≡ c + (b + φ′)
      swap b c φ′ = trans (sym (+-assoc b c φ′))
                     (trans (cong (_+ φ′) (+-comm b c)) (+-assoc c b φ′))
      swap′ : ∀ b φ₀ → b + (2 + φ₀) ≡ (2 + b) + φ₀
      swap′ b φ₀ = trans (sym (+-assoc b 2 φ₀)) (cong (_+ φ₀) (+-comm b 2))

  -- Any sequence of n operations costs at most 2n plus the initial potential.
  total-amortized : ∀ os q → totalCost os q + Φ (run os q) ≤ budget os + Φ q
  total-amortized []       q = ≤-refl
  total-amortized (o ∷ os) q =
    shuffle (cost o q) (totalCost os (step o q)) (Φ (run os (step o q)))
            (budget os) (Φ (step o q)) (Φ q)
            (amortized o q) (total-amortized os (step o q))

  -- Starting from the empty queue, the cost is at most twice the length.
  from-empty : ∀ os → totalCost os empty ≤ budget os
  from-empty os =
    ≤-trans (m≤m+n (totalCost os empty) (Φ (run os empty)))
            (subst (totalCost os empty + Φ (run os empty) ≤_) (+-identityʳ (budget os)) (total-amortized os empty))
    where
    m≤m+n : ∀ m n → m ≤ m + n
    m≤m+n zero    n = z≤n
    m≤m+n (suc m) n = s≤s (m≤m+n m n)

------------------------------------------------------------------------
-- Deques: both ends, the same two-list representation

module Deque {A : Set} where

  record Deque : Set where
    constructor deque
    field
      front back : List A

  toList : Deque → List A
  toList (deque f b) = f ++ reverse b

  pushFront pushBack : A → Deque → Deque
  pushFront x (deque f b) = deque (x ∷ f) b
  pushBack  x (deque f b) = deque f (x ∷ b)

  popFront : Deque → Maybe (A × Deque)
  popFront (deque (x ∷ f) b) = just (x , deque f b)
  popFront (deque [] b) with reverse b
  ... | []    = nothing
  ... | x ∷ f = just (x , deque f [])

  -- The mirror image: refill the back from the reversed front.
  popBack : Deque → Maybe (A × Deque)
  popBack (deque f (y ∷ b)) = just (y , deque f b)
  popBack (deque f []) with reverse f
  ... | []    = nothing
  ... | y ∷ b = just (y , deque (reverse b) [])

  toList-pushFront : ∀ x d → toList (pushFront x d) ≡ x ∷ toList d
  toList-pushFront x (deque f b) = refl

  toList-pushBack : ∀ x d → toList (pushBack x d) ≡ toList d ++ (x ∷ [])
  toList-pushBack x (deque f b) = sym (++-assoc f (reverse b) (x ∷ []))

  popFront-just : ∀ d {x d′} → popFront d ≡ just (x , d′) → toList d ≡ x ∷ toList d′
  popFront-just (deque (x ∷ f) b) refl = refl
  popFront-just (deque [] b) p with reverse b
  popFront-just (deque [] b) ()   | []
  popFront-just (deque [] b) refl | x ∷ f = cong (x ∷_) (sym (++-identityʳ f))

  popBack-just : ∀ d {y d′} → popBack d ≡ just (y , d′) → toList d ≡ toList d′ ++ (y ∷ [])
  popBack-just (deque f (y ∷ b)) refl = sym (++-assoc f (reverse b) (y ∷ []))
  popBack-just (deque f []) p with reverse f in eq
  popBack-just (deque f []) ()   | []
  popBack-just (deque f []) refl | y ∷ b =
    trans (++-identityʳ f)
      (trans (sym (reverse-involutive f))
        (trans (cong reverse eq) (cong (_++ (y ∷ [])) (sym (++-identityʳ (reverse b))))))

  popBack-nothing : ∀ d → popBack d ≡ nothing → toList d ≡ []
  popBack-nothing (deque f (y ∷ b)) ()
  popBack-nothing (deque f []) p with reverse f in eq
  popBack-nothing (deque f []) p  | [] =
    trans (++-identityʳ f) (trans (sym (reverse-involutive f)) (cong reverse eq))
  popBack-nothing (deque f []) () | _ ∷ _

------------------------------------------------------------------------
-- Examples

module Q = Queue {Nat}
module D = Deque {Nat}

first-in-first-out : Q.dequeue (Q.enqueue 2 (Q.enqueue 1 Q.empty)) ≡ just (1 , Q.queue (2 ∷ []) [])
first-in-first-out = refl

-- Five enqueues and three dequeues cost eleven steps: within the budget of 16.
ops : List (Q.Op)
ops = Q.enq 1 ∷ Q.enq 2 ∷ Q.enq 3 ∷ Q.deq ∷ Q.enq 4 ∷ Q.deq ∷ Q.enq 5 ∷ Q.deq ∷ []

eleven : Q.totalCost ops Q.empty ≡ 11
eleven = refl

remaining : Q.toList (Q.run ops Q.empty) ≡ 4 ∷ 5 ∷ []
remaining = refl

both-ends : D.popBack (D.pushFront 0 (D.pushBack 9 (D.deque (1 ∷ 2 ∷ []) [])))
            ≡ just (9 , D.deque (0 ∷ 1 ∷ 2 ∷ []) [])
both-ends = refl
