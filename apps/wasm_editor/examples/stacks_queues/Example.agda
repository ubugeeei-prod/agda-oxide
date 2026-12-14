module Example where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

infixr 4 _,_

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

reverse : ∀ {A : Set} → List A → List A
reverse []       = []
reverse (x ∷ xs) = reverse xs ++ (x ∷ [])

++-identityʳ : ∀ {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-identityʳ []       = refl
++-identityʳ (x ∷ xs) = cong (x ∷_) (++-identityʳ xs)

++-assoc : ∀ {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

------------------------------------------------------------------------
-- Stacks: last in, first out. A list with its head as the top.

Stack : Set → Set
Stack A = List A

push : ∀ {A} → A → Stack A → Stack A
push = _∷_

pop : ∀ {A} → Stack A → Maybe (A × Stack A)
pop []       = nothing
pop (x ∷ xs) = just (x , xs)

-- Popping undoes pushing, and the empty stack has nothing to pop.
pop-push : ∀ {A} (x : A) (s : Stack A) → pop (push x s) ≡ just (x , s)
pop-push x s = refl

pop-empty : ∀ {A} → pop {A} [] ≡ nothing
pop-empty = refl

------------------------------------------------------------------------
-- Queues: first in, first out. The model is a list whose head leaves first.

enqueueˡ : ∀ {A} → A → List A → List A
enqueueˡ x xs = xs ++ (x ∷ [])

dequeueˡ : ∀ {A} → List A → Maybe (A × List A)
dequeueˡ = pop

-- The two-list queue keeps a front list and a reversed back list, so both
-- operations take constant amortized time.
record Queue (A : Set) : Set where
  constructor queue
  field
    front : List A
    back  : List A

empty : ∀ {A} → Queue A
empty = queue [] []

enqueue : ∀ {A} → A → Queue A → Queue A
enqueue x (queue f b) = queue f (x ∷ b)

dequeue : ∀ {A} → Queue A → Maybe (A × Queue A)
dequeue (queue (x ∷ f) b) = just (x , queue f b)
dequeue (queue []      b) with reverse b
... | []     = nothing
... | y ∷ ys = just (y , queue ys [])

-- The list a queue stands for.
toList : ∀ {A} → Queue A → List A
toList (queue f b) = f ++ reverse b

-- Each operation agrees with the list model.
toList-empty : ∀ {A} → toList (empty {A}) ≡ []
toList-empty = refl

toList-enqueue : ∀ {A} (x : A) (q : Queue A) → toList (enqueue x q) ≡ enqueueˡ x (toList q)
toList-enqueue x (queue f b) = sym (++-assoc f (reverse b) (x ∷ []))

viewˡ : ∀ {A} → Maybe (A × Queue A) → Maybe (A × List A)
viewˡ nothing        = nothing
viewˡ (just (x , q)) = just (x , toList q)

toList-dequeue : ∀ {A} (q : Queue A) → viewˡ (dequeue q) ≡ dequeueˡ (toList q)
toList-dequeue (queue (x ∷ f) b) = refl
toList-dequeue (queue []      b) with reverse b
... | []     = refl
... | y ∷ ys = cong (λ zs → just (y , zs)) (++-identityʳ ys)

-- Three values leave in the order they arrived.
q₃ : Queue Nat
q₃ = enqueue 3 (enqueue 2 (enqueue 1 empty))

first : viewˡ (dequeue q₃) ≡ just (1 , 2 ∷ 3 ∷ [])
first = refl
