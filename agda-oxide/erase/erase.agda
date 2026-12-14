{-# OPTIONS --safe --without-K #-}

module erase where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _==_)

------------------------------------------------------------------------
-- Erasing arguments preserves results

-- A definition's checked type telescope gives a mask: true marks an
-- argument that is a type, a level, or erased or irrelevant. The lowered
-- definition takes only the other arguments, and every call passes only
-- them. A body reads its arguments by position, as a case tree reads its
-- environment. Code below shows that when the body reads only retained
-- positions, renumbering those reads into the retained list computes the
-- same value. Keeping an argument is always allowed: an all-false mask
-- keeps every position. Lambda lifting is the same renumbering: the
-- lifted definition's parameters keep the captured positions of the
-- enclosing environment and the bound one, so a body that reads only those
-- computes the same value.

Mask : Set
Mask = List Bool

keep : {A : Set} → Mask → List A → List A
keep [] xs = xs
keep (_ ∷ _) [] = []
keep (true ∷ m) (_ ∷ xs) = keep m xs
keep (false ∷ m) (x ∷ xs) = x ∷ keep m xs

lookup : List Nat → Nat → Nat
lookup [] _ = 0
lookup (x ∷ _) zero = x
lookup (_ ∷ xs) (suc i) = lookup xs i

erased-at : Mask → Nat → Bool
erased-at [] _ = false
erased-at (e ∷ _) zero = e
erased-at (_ ∷ m) (suc i) = erased-at m i

-- The position of argument i among the retained ones.
position : Mask → Nat → Nat
position [] i = i
position (_ ∷ _) zero = zero
position (true ∷ m) (suc i) = position m i
position (false ∷ m) (suc i) = suc (position m i)

data Expr : Set where
  arg : Nat → Expr
  lit : Nat → Expr
  add : Expr → Expr → Expr
  ifz : Expr → Expr → Expr → Expr

eval : List Nat → Expr → Nat
eval xs (arg i) = lookup xs i
eval xs (lit n) = n
eval xs (add a b) = eval xs a + eval xs b
eval xs (ifz c z s) with eval xs c
... | zero = eval xs z
... | suc _ = eval xs s

rename : Mask → Expr → Expr
rename m (arg i) = arg (position m i)
rename m (lit n) = lit n
rename m (add a b) = add (rename m a) (rename m b)
rename m (ifz c z s) = ifz (rename m c) (rename m z) (rename m s)

data Retained (m : Mask) : Expr → Set where
  arg : ∀ {i} → erased-at m i ≡ false → Retained m (arg i)
  lit : ∀ {n} → Retained m (lit n)
  add : ∀ {a b} → Retained m a → Retained m b → Retained m (add a b)
  ifz : ∀ {c z s} → Retained m c → Retained m z → Retained m s →
        Retained m (ifz c z s)

data Same-length : Mask → List Nat → Set where
  nil : Same-length [] []
  cons : ∀ {e m x xs} → Same-length m xs → Same-length (e ∷ m) (x ∷ xs)

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : {A B C : Set} (f : A → B → C) {x y : A} {u v : B} →
        x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

lookup-kept : ∀ {m xs} i → Same-length m xs → erased-at m i ≡ false →
              lookup xs i ≡ lookup (keep m xs) (position m i)
lookup-kept i nil _ = refl
lookup-kept {false ∷ _} zero (cons _) _ = refl
lookup-kept {true ∷ _} zero (cons _) ()
lookup-kept {true ∷ _} (suc i) (cons same) kept = lookup-kept i same kept
lookup-kept {false ∷ _} (suc i) (cons same) kept = lookup-kept i same kept

choose : Nat → Nat → Nat → Nat
choose zero z _ = z
choose (suc _) _ s = s

choose-cong : ∀ {c c′ z z′ s s′} → c ≡ c′ → z ≡ z′ → s ≡ s′ →
              choose c z s ≡ choose c′ z′ s′
choose-cong refl refl refl = refl

eval-choose : ∀ xs c z s → eval xs (ifz c z s) ≡ choose (eval xs c) (eval xs z) (eval xs s)
eval-choose xs c z s with eval xs c
... | zero = refl
... | suc _ = refl

erase-preserves : ∀ {m xs} e → Same-length m xs → Retained m e →
                  eval xs e ≡ eval (keep m xs) (rename m e)
erase-preserves (arg i) same (arg kept) = lookup-kept i same kept
erase-preserves (lit n) same lit = refl
erase-preserves (add a b) same (add ra rb) =
  cong₂ _+_ (erase-preserves a same ra) (erase-preserves b same rb)
erase-preserves {m} {xs} (ifz c z s) same (ifz rc rz rs) =
  trans (eval-choose xs c z s)
    (trans (choose-cong (erase-preserves c same rc) (erase-preserves z same rz)
                        (erase-preserves s same rs))
           (sym (eval-choose (keep m xs) (rename m c) (rename m z) (rename m s))))
  where
    trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
    trans refl q = q
    sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
    sym refl = refl

------------------------------------------------------------------------
-- Natural numbers in JavaScript

-- A builtin natural is a number, or a bigint beyond 2⁵³ − 1 (decision
-- 1397): zero is 0, suc n is $suc(n), and a split tests n === 0 and binds
-- $pred(n). The split selects the clause that pattern matching selects.

split : {A : Set} → Nat → A → (Nat → A) → A
split zero z s = z
split (suc n) z s = s n

if_then_else_ : {A : Set} → Bool → A → A → A
if true then x else y = x
if false then x else y = y

emitted-split : {A : Set} → Nat → A → (Nat → A) → A
emitted-split n z s = if n == 0 then z else s (n - 1)

emitted-split-correct : {A : Set} (n : Nat) (z : A) (s : Nat → A) →
                        emitted-split n z s ≡ split n z s
emitted-split-correct zero z s = refl
emitted-split-correct (suc n) z s = cong s (minus-one n)
  where
    minus-one : (k : Nat) → (suc k - 1) ≡ k
    minus-one zero = refl
    minus-one (suc k) = refl

successor : (n : Nat) → n + 1 ≡ suc n
successor zero = refl
successor (suc n) = cong suc (successor n)

------------------------------------------------------------------------
-- Self tail calls as loops

-- A self call in tail position replaces the parameters and restarts the
-- body. Running the loop for the call's fuel gives the recursive
-- definition's result.

triangle : Nat → Nat → Nat
triangle zero acc = acc
triangle (suc n) acc = triangle n (acc + suc n)

loop : Nat → Nat → Nat → Nat
loop zero n acc = acc
loop (suc fuel) zero acc = acc
loop (suc fuel) (suc n) acc = loop fuel n (acc + suc n)

loop-correct : ∀ fuel n acc → n ≡ fuel → loop (suc fuel) n acc ≡ triangle n acc
loop-correct zero zero acc refl = refl
loop-correct (suc fuel) (suc n) acc refl = loop-correct fuel n (acc + suc n) refl
loop-correct zero (suc n) acc ()
loop-correct (suc fuel) zero acc ()
