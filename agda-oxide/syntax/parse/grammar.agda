{-# OPTIONS --safe --without-K #-}

module grammar where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- A let group binds names for subsequent types and takes no argument.
local-pair : (n : ℕ) → (let (a , b) = _,_ {B = λ _ → ℕ} n (suc n)) →
             a ≡ n → b ≡ suc n
local-pair n _ = refl

local-pair-β : local-pair 2 refl ≡ refl
local-pair-β = refl

-- A shared annotation keeps the type in scope before any binder shadows it.
Number : Set
Number = ℕ

pick-hidden : (Number {x y} ⦃ instance-value ⦄ : Number) → ℕ
pick-hidden Number {x} {y} ⦃ instance-value ⦄ = x

pick-hidden-β : pick-hidden 1 {2} {3} ⦃ 4 ⦄ ≡ 2
pick-hidden-β = refl

-- Two hidden pattern aliases can share the same parameter type.
module Pairs {left@(a , b) right@(c , d) : Σ ℕ (λ _ → ℕ)} where
  endpoints : Σ ℕ (λ _ → ℕ)
  endpoints = a , d

endpoints-β : Pairs.endpoints {left = 1 , 2} {right = 3 , 4} ≡ (1 , 4)
endpoints-β = refl

module Family (A : Set) where
  Carrier : Set
  Carrier = A

local-opening : (A : Set) (open Family A using (Carrier)) → Carrier → Carrier
local-opening A value = value

local-opening-β : local-opening ℕ 3 ≡ 3
local-opening-β = refl

-- Function arrows associate to the right: A → B → C is A → (B → C). A type is
-- therefore a list of domains and a final result.
infixr 5 _⇒_

data Type : Set where
  ι : ℕ → Type
  _⇒_ : Type → Type → Type

-- Build A₁ ⇒ (A₂ ⇒ … ⇒ R).
arrows : List Type → Type → Type
arrows [] R = R
arrows (A ∷ As) R = A ⇒ arrows As R

domains : Type → List Type
domains (ι _) = []
domains (A ⇒ B) = A ∷ domains B

result : Type → Type
result (ι n) = ι n
result (A ⇒ B) = result B

-- Reading back the domains of a right-nested arrow returns them unchanged.
domains-arrows : ∀ As n → domains (arrows As (ι n)) ≡ As
domains-arrows [] n = refl
domains-arrows (A ∷ As) n rewrite domains-arrows As n = refl

result-arrows : ∀ As n → result (arrows As (ι n)) ≡ ι n
result-arrows [] n = refl
result-arrows (A ∷ As) n = result-arrows As n

-- Every type is the arrows of its domains to its result: nothing is lost by
-- viewing a type this way.
arrows-domains : ∀ T → arrows (domains T) (result T) ≡ T
arrows-domains (ι n) = refl
arrows-domains (A ⇒ B) rewrite arrows-domains B = refl

-- A parenthesized domain stays a single domain: (A → B) → C has one.
_ : domains ((ι 0 ⇒ ι 1) ⇒ ι 2) ≡ (ι 0 ⇒ ι 1) ∷ []
_ = refl

_ : domains (ι 0 ⇒ ι 1 ⇒ ι 2) ≡ ι 0 ∷ ι 1 ∷ []
_ = refl

-- This describes the shape of function types only. Applications stay raw
-- sequences in the native grammar and are grouped by operator resolution.

-- Each spelling checks the same function, binder, and application.
read-instance : ⦃ n : ℕ ⦄ → ℕ
read-instance ⦃ n ⦄ = n

ascii-instance : read-instance {{ 7 }} ≡ 7
ascii-instance = refl

unicode-instance : read-instance ⦃ 7 ⦄ ≡ 7
unicode-instance = refl

mixed-instance : read-instance {{ 7 ⦄ ≡ read-instance ⦃ 7 }}
mixed-instance = refl

data Empty : Set where

-- A lambda may bind arguments before an absurd one: λ _ () is λ _ → λ ().
skip-to-absurd : ℕ → Empty → ℕ
skip-to-absurd = λ _ ()

-- An absurd clause of a where lambda ends at the delimiter around it.
absurd-where : Empty → ℕ
absurd-where = (λ where ())

-- A do bind with a record pattern passes a function of the pattern to
-- _>>=_. A where block at the column of the statements is the clause's.
_>>=_ : {A B : Set} → A → (A → B) → B
x >>= k = k x

swap : Σ ℕ (λ _ → ℕ) → Σ ℕ (λ _ → ℕ)
swap p = do
  (a , b) ← p
  pair b a
  where
  pair : ℕ → ℕ → Σ ℕ (λ _ → ℕ)
  pair x y = x , y

swap-β : swap (1 , 2) ≡ (2 , 1)
swap-β = refl

-- A hidden lambda binder may take its argument apart as well.
second-hidden : ({p : Σ ℕ (λ _ → ℕ)} → ℕ) → ℕ
second-hidden k = k {1 , 2}

second-hidden-β : second-hidden (λ {(a , b)} → b) ≡ 2
second-hidden-β = refl

-- Names alone in parentheses are untyped binders of a quantifier.
const-flip : ∀ (b) {c : ℕ} → ℕ → ℕ
const-flip b _ = b

const-flip-β : const-flip 1 {2} 3 ≡ 1
const-flip-β = refl

-- (| f a |) is the ASCII spelling of ⦇ f a ⦈.
module Idioms where
  pure : {A : Set} → A → A
  pure x = x

  _<*>_ : {A B : Set} → (A → B) → A → B
  f <*> x = f x

  ascii-idiom : (| suc (| suc 1 |) |) ≡ ⦇ suc ⦇ suc 1 ⦈ ⦈
  ascii-idiom = refl

-- λ {B = b} binds the hidden argument named B and skips the one before it.
pick-named : ({A : Set} {B : ℕ} → ℕ) → ℕ
pick-named k = k {ℕ} {7}

pick-named-β : pick-named (λ {B = b} → b) ≡ 7
pick-named-β = refl

-- A let statement in a do block scopes over the statements after it.
let-do : ℕ → ℕ
let-do n = do
  let m = suc n
  k ← m
  let r = suc k
  r

let-do-β : let-do 1 ≡ 3
let-do-β = refl

-- λ p@(a , b) names the pair and its parts.
swap-named : Σ ℕ (λ _ → ℕ) → Σ (Σ ℕ (λ _ → ℕ)) (λ _ → ℕ)
swap-named = λ p@(a , b) → p , b

swap-named-β : swap-named (1 , 2) ≡ ((1 , 2) , 2)
swap-named-β = refl

-- Both relevance attributes ignore their arguments independently of quantity.
discard : @irr ℕ → (@irrelevant y : ℕ) → ℕ
discard = λ (@irr x) y → zero

discard-β : discard 1 2 ≡ zero
discard-β = refl
