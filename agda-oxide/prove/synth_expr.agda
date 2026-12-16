{-# OPTIONS --safe --without-K #-}
module synth_expr where

-- A model of `render` in synth_expr.ml over tokens instead of bytes. An
-- argument is wrapped in parentheses exactly when it is not an atom, and
-- the rendering of every expression has as many closing as opening
-- parentheses, and eta contraction never makes a candidate larger. Names
-- are numbers, so the model has no operators in mixfix form; it omits
-- binders, records, function types, and the byte budget.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)

data Token : Set where
  word  : Nat → Token
  open′ : Token
  close : Token
  arrow : Token

data Expr : Set where
  name   : Nat → Expr
  apply  : Expr → List Expr → Expr
  lambda : Nat → Expr → Expr

infixr 5 _++_
_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ right = right
(x ∷ left) ++ right = x ∷ (left ++ right)

atomic : Expr → Bool
atomic (name n) = true
atomic (apply head []) = atomic head
atomic (apply head (a ∷ as)) = false
atomic (lambda x body) = false

render : Expr → List Token
argument : Expr → List Token
arguments : List Expr → List Token
wrap : Bool → List Token → List Token

render (name n) = word n ∷ []
render (apply head []) = render head
render (apply head (a ∷ as)) = argument head ++ arguments (a ∷ as)
render (lambda x body) = word x ∷ arrow ∷ render body

argument value = wrap (atomic value) (render value)

wrap true tokens = tokens
wrap false tokens = open′ ∷ (tokens ++ close ∷ [])

arguments [] = []
arguments (a ∷ as) = argument a ++ arguments as

------------------------------------------------------------------------
-- Arguments are parenthesized exactly when they are not atoms

parenthesized : ∀ value → atomic value ≡ false →
                argument value ≡ open′ ∷ (render value ++ close ∷ [])
parenthesized value equal rewrite equal = refl

bare : ∀ value → atomic value ≡ true → argument value ≡ render value
bare value equal rewrite equal = refl

------------------------------------------------------------------------
-- Opening and closing parentheses balance

opens : List Token → Nat
opens [] = zero
opens (open′ ∷ rest) = suc (opens rest)
opens (_ ∷ rest) = opens rest

closes : List Token → Nat
closes [] = zero
closes (close ∷ rest) = suc (closes rest)
closes (_ ∷ rest) = closes rest

opens-++ : ∀ left right → opens (left ++ right) ≡ opens left + opens right
opens-++ [] right = refl
opens-++ (word n ∷ left) right = opens-++ left right
opens-++ (open′ ∷ left) right rewrite opens-++ left right = refl
opens-++ (close ∷ left) right = opens-++ left right
opens-++ (arrow ∷ left) right = opens-++ left right

closes-++ : ∀ left right → closes (left ++ right) ≡ closes left + closes right
closes-++ [] right = refl
closes-++ (word n ∷ left) right = closes-++ left right
closes-++ (open′ ∷ left) right = closes-++ left right
closes-++ (close ∷ left) right rewrite closes-++ left right = refl
closes-++ (arrow ∷ left) right = closes-++ left right

+-zero : ∀ n → n + zero ≡ n
+-zero zero = refl
+-zero (suc n) rewrite +-zero n = refl

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n rewrite +-suc m n = refl

balanced-wrap : ∀ atom tokens → opens tokens ≡ closes tokens →
                opens (wrap atom tokens) ≡ closes (wrap atom tokens)
balanced-wrap true tokens equal = equal
balanced-wrap false tokens equal
  rewrite opens-++ tokens (close ∷ [])
        | closes-++ tokens (close ∷ [])
        | equal
        | +-suc (closes tokens) zero = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl equal = equal

cong₂-+ : ∀ {a b c d} → a ≡ b → c ≡ d → a + c ≡ b + d
cong₂-+ refl refl = refl

balanced-++ : ∀ left right → opens left ≡ closes left → opens right ≡ closes right →
              opens (left ++ right) ≡ closes (left ++ right)
balanced-++ left right first second =
  trans (opens-++ left right)
        (trans (cong₂-+ first second) (sym (closes-++ left right)))

balanced : ∀ value → opens (render value) ≡ closes (render value)
balanced-argument : ∀ value → opens (argument value) ≡ closes (argument value)
balanced-arguments : ∀ values → opens (arguments values) ≡ closes (arguments values)

balanced-argument value = balanced-wrap (atomic value) (render value) (balanced value)

balanced (name n) = refl
balanced (apply head []) = balanced head
balanced (apply head (a ∷ as)) =
  balanced-++ (argument head) (arguments (a ∷ as))
    (balanced-argument head) (balanced-arguments (a ∷ as))
balanced (lambda x body) = balanced body

balanced-arguments [] = refl
balanced-arguments (a ∷ as) =
  balanced-++ (argument a) (arguments as)
    (balanced-argument a) (balanced-arguments as)

------------------------------------------------------------------------
-- Eta contraction never makes a candidate larger

-- `eta` in synth_expr.ml contracts `λ x → h a x` to `h a` when x occurs
-- nowhere else. The ranking breaks cost ties by size, so a contracted
-- candidate must not rank behind its expansion.

size : Expr → Nat
sizes : List Expr → Nat

size (name n) = suc zero
size (apply head as) = size head + sizes as
size (lambda x body) = suc (size body)

sizes [] = zero
sizes (a ∷ as) = size a + sizes as

data Split : List Expr → Set where
  empty : Split []
  snoc  : ∀ init last → Split (init ++ last ∷ [])

split : ∀ as → Split as
split [] = empty
split (a ∷ as) with split as
... | empty = snoc [] a
... | snoc init last = snoc (a ∷ init) last

-- Whether the variable is free to drop: decided outside the model.
contract : (free : Bool) → Nat → Expr → Expr
contract-split : Bool → Nat → Expr → (as : List Expr) → Split as → Expr

contract free x (apply head as) = contract-split free x head as (split as)
contract free x body = lambda x body

contract-split true x head .(init ++ name y ∷ []) (snoc init (name y)) =
  apply head init
contract-split free x head as _ = lambda x (apply head as)

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n = z≤n
≤-step (s≤s below) = s≤s (≤-step below)

≤-+ : ∀ m n → m ≤ (m + n)
≤-+ zero n = z≤n
≤-+ (suc m) n = s≤s (≤-+ m n)

sizes-++ : ∀ left right → sizes (left ++ right) ≡ sizes left + sizes right
sizes-++ [] right = refl
sizes-++ (a ∷ left) right rewrite sizes-++ left right = +-assoc (size a) (sizes left) (sizes right)
  where
    +-assoc : ∀ a b c → a + (b + c) ≡ (a + b) + c
    +-assoc zero b c = refl
    +-assoc (suc a) b c rewrite +-assoc a b c = refl

+-mono-right : ∀ a {b c} → b ≤ c → (a + b) ≤ (a + c)
+-mono-right zero below = below
+-mono-right (suc a) below = s≤s (+-mono-right a below)

shrinks : ∀ free x body → size (contract free x body) ≤ suc (size body)
shrinks-split : ∀ free x head as (view : Split as) →
                size (contract-split free x head as view) ≤ suc (size head + sizes as)

shrinks free x (name n) = ≤-refl _
shrinks free x (apply head as) = shrinks-split free x head as (split as)
shrinks free x (lambda y body) = ≤-refl _

shrinks-split true x head .(init ++ name y ∷ []) (snoc init (name y))
  rewrite sizes-++ init (name y ∷ []) =
    ≤-step (+-mono-right (size head) (≤-+ (sizes init) (suc zero)))
shrinks-split true x head .[] empty = ≤-refl _
shrinks-split true x head .(init ++ apply h bs ∷ []) (snoc init (apply h bs)) = ≤-refl _
shrinks-split true x head .(init ++ lambda y b ∷ []) (snoc init (lambda y b)) = ≤-refl _
shrinks-split false x head as view = ≤-refl _
