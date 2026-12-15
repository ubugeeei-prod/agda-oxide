{-# OPTIONS --safe #-}
module form_validation where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc)

-- A print job needs two selections and at least one copy. Store only
-- the extra copies, so every job we can construct has a positive count.
data Paper : Set where
  a4 letter : Paper

data Ink : Set where
  mono colour : Ink

data Copies : Set where
  one-more : Nat → Copies

data Job : Set where
  print : Paper → Ink → Copies → Job

-- A rejected form always gives the user at least one problem to fix.
data Problem : Set where
  choose-paper choose-ink zero-copies : Problem

data Check (A : Set) : Set where
  ok : A → Check A
  invalid : Problem → List Problem → Check A

required : {A : Set} → Problem → Maybe A → Check A
required p nothing = invalid p []
required p (just x) = ok x

copies : Nat → Check Copies
copies zero = invalid zero-copies []
copies (suc n) = ok (one-more n)

problems : {A : Set} → Check A → List Problem
problems (ok x) = []
problems (invalid p ps) = p ∷ ps

infixr 5 _++_
infixl 4 _<*>_

_++_ : List Problem → List Problem → List Problem
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- Start with the function in ok print. Each <*> supplies one checked
-- argument. If an earlier field failed, we can still check the next
-- one independently and append its problems in field order.
_<*>_ : {A B : Set} → Check (A → B) → Check A → Check B
ok f <*> ok x = ok (f x)
ok f <*> invalid p ps = invalid p ps
invalid p ps <*> next = invalid p (ps ++ problems next)

submit : Maybe Paper → Maybe Ink → Nat → Check Job
submit p i n = ok print <*> required choose-paper p
                        <*> required choose-ink i
                        <*> copies n

-- Each application contributes exactly the errors of both operands.
collect : {A B : Set} (f : Check (A → B)) (x : Check A) →
  problems (f <*> x) ≡ problems f ++ problems x
collect (ok f) (ok x) = refl
collect (ok f) (invalid p ps) = refl
collect (invalid p ps) x = refl

all-fields : (p : Maybe Paper) (i : Maybe Ink) (n : Nat) →
  problems (submit p i n) ≡
  (problems (required choose-paper p) ++ problems (required choose-ink i))
    ++ problems (copies n)
all-fields p i n
  rewrite collect (ok print <*> required choose-paper p <*> required choose-ink i) (copies n)
        | collect (ok print <*> required choose-paper p) (required choose-ink i)
        | collect (ok print) (required choose-paper p) = refl

-- A completed form preserves both selections and the requested count.
completed : (p : Paper) (i : Ink) (n : Nat) →
  submit (just p) (just i) (suc n) ≡ ok (print p i (one-more n))
completed p i n = refl

-- Fix the middle field first. Which two problems should remain?
empty-form : List Problem
empty-form = problems (submit nothing nothing 0)

ink-selected : List Problem
ink-selected = problems (submit nothing (just colour) 0)

ready : Check Job
ready = submit (just a4) (just colour) 3

all-three : empty-form ≡ choose-paper ∷ choose-ink ∷ zero-copies ∷ []
all-three = refl

two-left : ink-selected ≡ choose-paper ∷ zero-copies ∷ []
two-left = refl

three-copies : ready ≡ ok (print a4 colour (one-more 2))
three-copies = refl
