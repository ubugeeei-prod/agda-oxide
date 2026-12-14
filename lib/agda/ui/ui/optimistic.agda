{-# OPTIONS --safe --without-K #-}

-- Optimistic updates as the Composed Async RFC (vuejs/rfcs#822) specifies
-- them.
--
-- A target has a settled base and an ordered list of layers, one per
-- `optimistic` call. A pending layer shows its `update`; a fulfilled one
-- shows its `commit` of the result. The displayed value replays the layers
-- over the base in invocation order. A fulfilled layer folds into the base
-- only when every earlier layer has folded, a rejected layer is removed
-- alone, and a write to the base replays the remaining layers over it.
-- Proved here: with no layers the target shows its base (`no-layers`),
-- folding never changes what is shown (`fold-keeps`), a later layer that
-- settles first stays a layer (`fold-earliest`), and rejecting a layer
-- right after it began restores the target exactly (`rollback`).
module ui.optimistic where

open import prelude.bool using (Bool; true; false)
open import prelude.equality using (_≡_; refl; cong; trans)
open import prelude.list using (List; []; _∷_; _++_; foldl; All)
open import prelude.logic using (_×_; _,_; fst; snd)
open import prelude.maybe using (Maybe; nothing; just)
open import prelude.nat using (ℕ; zero; suc; _==ℕ_; _<_; ≤-step; ≤-refl)

module _ {A B : Set} where

  record Layer : Set where
    constructor layer
    field
      id : ℕ
      update : A → A
      commit : A → B → A
      result : Maybe B

  open Layer public using (id; result)

  record Target : Set where
    constructor target
    field
      base : A
      layers : List Layer
      fresh : ℕ

  open Target public using (base; layers; fresh)

  shown-by : A → Layer → A
  shown-by v (layer _ u _ nothing) = u v
  shown-by v (layer _ _ c (just r)) = c v r

  -- What the target shows.
  value : Target → A
  value (target b ls _) = foldl shown-by b ls

  no-layers : ∀ b n → value (target b [] n) ≡ b
  no-layers b n = refl

  -- Fold the fulfilled layers at the front into the base.
  fold : A → List Layer → A × List Layer
  fold b [] = b , []
  fold b (layer i u c nothing ∷ ls) = b , layer i u c nothing ∷ ls
  fold b (layer i u c (just r) ∷ ls) = fold (c b r) ls

  normalize : Target → Target
  normalize (target b ls n) = finish (fold b ls)
    where
    finish : A × List Layer → Target
    finish (b′ , ls′) = target b′ ls′ n

  fold-value : ∀ b ls → foldl shown-by (fst (fold b ls)) (snd (fold b ls)) ≡
    foldl shown-by b ls
  fold-value b [] = refl
  fold-value b (layer i u c nothing ∷ ls) = refl
  fold-value b (layer i u c (just r) ∷ ls) = fold-value (c b r) ls

  -- Folding never changes what the target shows.
  fold-keeps : ∀ t → value (normalize t) ≡ value t
  fold-keeps (target b ls n) = fold-value b ls

  -- `optimistic`: a new pending layer, last in order.
  begin : (A → A) → (A → B → A) → Target → Target
  begin u c (target b ls n) = target b (ls ++ layer n u c nothing ∷ []) (suc n)

  settle-layer : ℕ → B → List Layer → List Layer
  settle-layer k r [] = []
  settle-layer k r (l ∷ ls) = pick (Layer.id l ==ℕ k) l
    where
    pick : Bool → Layer → List Layer
    pick true (layer i u c _) = layer i u c (just r) ∷ ls
    pick false l = l ∷ settle-layer k r ls

  -- The task of layer `k` succeeded with `r`.
  fulfil : ℕ → B → Target → Target
  fulfil k r (target b ls n) = normalize (target b (settle-layer k r ls) n)

  keep : Bool → Layer → List Layer → List Layer
  keep true _ rest = rest
  keep false l rest = l ∷ rest

  drop-layer : ℕ → List Layer → List Layer
  drop-layer k [] = []
  drop-layer k (l ∷ ls) = keep (Layer.id l ==ℕ k) l (drop-layer k ls)

  -- The task of layer `k` failed: remove that layer only.
  reject : ℕ → Target → Target
  reject k (target b ls n) = normalize (target b (drop-layer k ls) n)

  -- A direct write or a fulfilled generation becomes the new base, and the
  -- layers replay over it.
  rebase : A → Target → Target
  rebase b (target _ ls n) = target b ls n

  ----------------------------------------------------------------------
  -- Ordering and rollback

  -- A layer that settles while an earlier one is pending stays a layer.
  fold-earliest : ∀ b i u c ls → snd (fold b (layer i u c nothing ∷ ls)) ≡
    layer i u c nothing ∷ ls
  fold-earliest b i u c ls = refl

  ==-< : ∀ {j k} → j < k → (j ==ℕ k) ≡ false
  ==-< {zero} {suc zero} _ = refl
  ==-< {zero} {suc (suc k)} _ = refl
  ==-< {suc j} {suc k} (prelude.nat.s≤s j<k) = ==-< j<k

  ==-refl : ∀ n → (n ==ℕ n) ≡ true
  ==-refl zero = refl
  ==-refl (suc n) = ==-refl n

  drop-new : ∀ n u c ls → All (λ l → Layer.id l < n) ls →
    drop-layer n (ls ++ layer n u c nothing ∷ []) ≡ ls
  drop-new n u c [] [] =
    cong (λ β → keep β (layer n u c nothing) []) (==-refl n)
  drop-new n u c (l ∷ ls) (old ∷ olds) =
    trans (cong (λ β → keep β l (drop-layer n (ls ++ layer n u c nothing ∷ [])))
      (==-< old))
    (cong (l ∷_) (drop-new n u c ls olds))

  -- The layers of a target were begun before its next fresh id.
  Issued : Target → Set
  Issued (target _ ls n) = All (λ l → Layer.id l < n) ls

  -- Rejecting a layer right after it began shows exactly what the target
  -- showed before.
  rollback : ∀ u c t → Issued t →
    value (reject (fresh t) (begin u c t)) ≡ value t
  rollback u c (target b ls n) issued =
    trans (fold-keeps (target b (drop-layer n (ls ++ layer n u c nothing ∷ [])) (suc n)))
      (cong (foldl shown-by b) (drop-new n u c ls issued))

------------------------------------------------------------------------
-- Two likes, the first confirmed by the server and the second rejected

private
  likes : Target {A = ℕ} {B = ℕ}
  likes = target 3 [] zero

  replace : ℕ → ℕ → ℕ
  replace _ n = n

  clicked-twice : Target {A = ℕ} {B = ℕ}
  clicked-twice = begin suc replace (begin suc replace likes)

  both-shown : value clicked-twice ≡ 5
  both-shown = refl

  confirmed : Target {A = ℕ} {B = ℕ}
  confirmed = fulfil 0 4 clicked-twice

  -- The first layer folds into the base; the second still shows on top.
  confirmed-base : base confirmed ≡ 4
  confirmed-base = refl

  confirmed-shown : value confirmed ≡ 5
  confirmed-shown = refl

  rejected-shown : value (reject 1 confirmed) ≡ 4
  rejected-shown = refl
