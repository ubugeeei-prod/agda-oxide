-- Functor laws, proved with case split and auto.
--
-- A law such as `map id m ≡ m` does not hold by computation for a
-- variable `m`, since `map` matches on it. Split on `m`: in each case
-- both sides compute to the same value, and auto finds `refl`.

module auto_functor_laws where

open import Agda.Builtin.Equality using (_≡_; refl)

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just    : A → Maybe A

record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

data Tree (A : Set) : Set where
  leaf : Tree A
  node : Tree A → A → Tree A → Tree A

id : {A : Set} → A → A
id x = x

_∘_ : {A B C : Set} → (B → C) → (A → B) → A → C
(g ∘ f) x = g (f x)

cong₃ : {A B C D : Set} (f : A → B → C → D) {a a′ : A} {b b′ : B} {c c′ : C}
      → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
cong₃ f refl refl refl = refl

mapMaybe : {A B : Set} → (A → B) → Maybe A → Maybe B
mapMaybe f nothing = nothing
mapMaybe f (just x) = just (f x)

mapSnd : {A B C : Set} → (B → C) → Pair A B → Pair A C
mapSnd f (a , b) = a , f b

mapTree : {A B : Set} → (A → B) → Tree A → Tree B
mapTree f leaf = leaf
mapTree f (node l x r) = node (mapTree f l) (f x) (mapTree f r)

-- 1. Identity law for Maybe: split on `m`, then auto in both cases.
mapMaybe-id : {A : Set} (m : Maybe A) → mapMaybe id m ≡ m
mapMaybe-id m = {! m !}

-- 2. Composition law for Maybe.
mapMaybe-∘ : {A B C : Set} (g : B → C) (f : A → B) (m : Maybe A)
           → mapMaybe (g ∘ f) m ≡ mapMaybe g (mapMaybe f m)
mapMaybe-∘ g f m = {! m !}

-- 3. Pairs are records with eta: `p` equals `(fst p , snd p)`, so
--    `mapSnd id p` computes even for a variable, and auto finds `refl`
--    without a split.
mapSnd-id : {A B : Set} (p : Pair A B) → mapSnd id p ≡ p
mapSnd-id p = ?

-- 4. Trees need induction: after the split, the `node` case uses the
--    recursive calls on both subtrees with `cong₃ node`. Auto finds
--    `refl` for `leaf`; the `node` case is left to you.
mapTree-id : {A : Set} (t : Tree A) → mapTree id t ≡ t
mapTree-id t = {! t !}
