module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A verified compiler from arithmetic expressions to a stack machine.

infixr 5 _++_
infixl 6 _⊕_
infixl 7 _⊗_

-- Source language: numerals, addition, multiplication, and a test for zero.
data Expr : Set where
  num        : Nat → Expr
  _⊕_ _⊗_    : Expr → Expr → Expr
  ifZero_then_else_ : Expr → Expr → Expr → Expr

-- Its meaning: the natural number an expression denotes.
eval : Expr → Nat
eval (num n)                 = n
eval (a ⊕ b)                 = eval a + eval b
eval (a ⊗ b)                 = eval a * eval b
eval (ifZero c then a else b) with eval c
... | zero  = eval a
... | suc _ = eval b

-- Target language: instructions over a stack of numbers. A branch holds
-- the code of both arms, so the machine needs no jump offsets, and the
-- machine runs an arm by structural recursion on the instruction.
data Instr : Set where
  push       : Nat → Instr
  add mul    : Instr
  branch     : List Instr → List Instr → Instr

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

Stack : Set
Stack = List Nat

-- The machine. A stack underflow skips the instruction; compiled code
-- never underflows, as the correctness theorem shows.
exec : List Instr → Stack → Stack
exec []                s           = s
exec (push n ∷ is)     s           = exec is (n ∷ s)
exec (add ∷ is)        (n ∷ m ∷ s) = exec is (m + n ∷ s)
exec (mul ∷ is)        (n ∷ m ∷ s) = exec is (m * n ∷ s)
exec (branch t e ∷ is) (zero  ∷ s) = exec is (exec t s)
exec (branch t e ∷ is) (suc _ ∷ s) = exec is (exec e s)
exec (add ∷ is)        s           = exec is s
exec (mul ∷ is)        s           = exec is s
exec (branch t e ∷ is) []          = exec is []

-- Compilation produces postfix code; operands are pushed left to right.
compile : Expr → List Instr
compile (num n)                  = push n ∷ []
compile (a ⊕ b)                  = compile a ++ compile b ++ add ∷ []
compile (a ⊗ b)                  = compile a ++ compile b ++ mul ∷ []
compile (ifZero c then a else b) = compile c ++ branch (compile a) (compile b) ∷ []

++-assoc : ∀ {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs rewrite ++-assoc xs ys zs = refl

-- Running a concatenation runs its parts in order.
exec-++ : ∀ xs ys s → exec (xs ++ ys) s ≡ exec ys (exec xs s)
exec-++ []                ys s           = refl
exec-++ (push n ∷ xs)     ys s           = exec-++ xs ys (n ∷ s)
exec-++ (add ∷ xs)        ys (n ∷ m ∷ s) = exec-++ xs ys (m + n ∷ s)
exec-++ (add ∷ xs)        ys []          = exec-++ xs ys []
exec-++ (add ∷ xs)        ys (n ∷ [])    = exec-++ xs ys (n ∷ [])
exec-++ (mul ∷ xs)        ys (n ∷ m ∷ s) = exec-++ xs ys (m * n ∷ s)
exec-++ (mul ∷ xs)        ys []          = exec-++ xs ys []
exec-++ (mul ∷ xs)        ys (n ∷ [])    = exec-++ xs ys (n ∷ [])
exec-++ (branch t e ∷ xs) ys []          = exec-++ xs ys []
exec-++ (branch t e ∷ xs) ys (zero ∷ s)  = exec-++ xs ys (exec t s)
exec-++ (branch t e ∷ xs) ys (suc _ ∷ s) = exec-++ xs ys (exec e s)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

++-[] : ∀ {A : Set} (xs : List A) → xs ≡ xs ++ []
++-[] []       = refl
++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

-- Compiler correctness: compiled code pushes the value of the expression
-- and then continues with whatever code follows.
correct : ∀ e is s → exec (compile e ++ is) s ≡ exec is (eval e ∷ s)

-- The code of one expression, run alone, pushes its value.
alone : ∀ e s → exec (compile e) s ≡ eval e ∷ s
alone e s = trans (cong (λ c → exec c s) (++-[] (compile e))) (correct e [] s)

correct (num n) is s = refl
correct (a ⊕ b) is s
  rewrite ++-assoc (compile a) (compile b ++ add ∷ []) is
        | correct a ((compile b ++ add ∷ []) ++ is) s
        | ++-assoc (compile b) (add ∷ []) is
        | correct b (add ∷ is) (eval a ∷ s) = refl
correct (a ⊗ b) is s
  rewrite ++-assoc (compile a) (compile b ++ mul ∷ []) is
        | correct a ((compile b ++ mul ∷ []) ++ is) s
        | ++-assoc (compile b) (mul ∷ []) is
        | correct b (mul ∷ is) (eval a ∷ s) = refl
correct (ifZero c then a else b) is s
  rewrite ++-assoc (compile c) (branch (compile a) (compile b) ∷ []) is
        | correct c (branch (compile a) (compile b) ∷ is) s
  with eval c
... | zero  = cong (exec is) (alone a s)
... | suc _ = cong (exec is) (alone b s)

-- On an empty stack, a whole program leaves exactly its value.
runs : ∀ e → exec (compile e ++ []) [] ≡ eval e ∷ []
runs e = correct e [] []

example : exec (compile (ifZero num 0 then num 6 ⊗ num 7 else num 1)) [] ≡ 42 ∷ []
example = refl
