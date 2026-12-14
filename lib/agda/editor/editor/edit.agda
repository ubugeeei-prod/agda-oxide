{-# OPTIONS --safe --without-K #-}

-- Edits of a rope, and their undo.
--
-- `perform` replaces a range and records a `Step`: the offset, the removed
-- text (a persistent subtree, so keeping it costs no copy) and the inserted
-- text. A step stands for the edit of `editor.change` on the code units, and
-- undoing it is applying that edit's inverse, so the algebra's laws carry
-- over to ropes.
module editor.edit where

open import Agda.Builtin.Equality using (_≡_; refl)
open import prelude.bool using (Bool; true; false)
open import prelude.equality using (sym; trans; cong; cong₂; subst)
open import prelude.list using (List; []; _∷_; _++_; take; drop; length; reverse; All)
open import prelude.logic using (_×_; _,_; fst; snd)
open import prelude.maybe using (Maybe; just; nothing)
open import prelude.nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _<ᵇ_; _≟ℕ_; ≤-refl; ≤-trans)
open import editor.list_facts
  using (<ᵇ-true; <ᵇ-false; ≤-+-right; take-++ˡ; drop-++ˡ; length-take; take-++-drop; _∙_)
open import editor.units using (smaller)
open import editor.rope
  using (Rope; size; replace; flatten; Valid; Keeps; keeps; replace-keeps; size-correct)
open import editor.change using (Edit; edit; invert₁; module applying)
open applying _≟ℕ_ using (apply₁; apply₁-invert; apply₁-replace)

----------------------------------------------------------------------
-- Steps

record Step : Set where
  constructor step
  field
    at : ℕ
    removed : Rope
    inserted : Rope

-- The edit of the code units that a step stands for.
model : Step → Edit ℕ
model (step i r s) = edit i (flatten r) (flatten s)

private
  record-step : ℕ → Rope → Rope × Rope → Rope × Step
  record-step i ins (r′ , removed) = r′ , step i removed ins

  perform-at : ℕ → ℕ → Rope → Rope → Rope × Step
  perform-at i n ins r = record-step i ins (replace i (smaller n (size r ∸ i)) ins r)

-- Replace n code units at offset i by `ins`. An offset past the end is the
-- end, and a range past the end stops there, so every step applies.
perform : ℕ → ℕ → Rope → Rope → Rope × Step
perform i n ins r = perform-at (smaller i (size r)) n ins r

undo-step : Step → Rope → Rope
undo-step (step i removed ins) r = fst (replace i (size ins) removed r)

redo-step : Step → Rope → Rope
redo-step (step i removed ins) r = fst (replace i (size removed) ins r)

----------------------------------------------------------------------
-- Transactions: several replacements in one change
--
-- A transaction keeps its steps newest first. Every loop is a self tail
-- call, which compiled code runs without growing the stack, so a
-- transaction of ten thousand cursors is safe.

private
  record-next : Rope × Step → List Step → Rope × List Step
  record-next (r , s) acc = r , (s ∷ acc)

-- Perform the replacements in order, after the steps already in `acc`.
perform-onto : List (ℕ × ℕ × Rope) → Rope × List Step → Rope × List Step
perform-onto [] done = done
perform-onto ((i , n , ins) ∷ rest) (r , acc) = perform-onto rest (record-next (perform i n ins r) acc)

-- Perform the replacements in order and return the steps, newest first. A
-- multi-cursor edit lists its ranges from the last to the first, so each
-- range keeps the coordinates of the original text.
perform-all : List (ℕ × ℕ × Rope) → Rope → Rope × List Step
perform-all ranges r = perform-onto ranges (r , [])

-- Undo the steps of a transaction, newest first.
undo-all : List Step → Rope → Rope
undo-all [] r = r
undo-all (s ∷ ss) r = undo-all ss (undo-step s r)

-- Redo the steps of a transaction, oldest first.
redo-all : List Step → Rope → Rope
redo-all ss r = redo-oldest (reverse ss) r
  where
  redo-oldest : List Step → Rope → Rope
  redo-oldest [] r = r
  redo-oldest (s ∷ ss) r = redo-oldest ss (redo-step s r)

----------------------------------------------------------------------
-- Steps refine the change algebra

private
  smaller-≤ʳ : ∀ m n → smaller m n ≤ n
  smaller-≤ʳ m n with m <ᵇ n in lt
  ... | true = ≤-trans (step-≤ m) (<ᵇ-true m n lt)
    where
    step-≤ : ∀ m → m ≤ suc m
    step-≤ zero = _≤_.z≤n
    step-≤ (suc m) = _≤_.s≤s (step-≤ m)
  ... | false = ≤-refl

  just-injective : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-injective refl = refl

  ≤-size : ∀ {r} i → Valid r → i ≤ size r → i ≤ length (flatten r)
  ≤-size i v p rewrite size-correct v = p

-- The rope a step makes is the text its edit makes.
perform-refines : ∀ i n {r ins} → Valid r → Valid ins →
  apply₁ (model (snd (perform i n ins r))) (flatten r) ≡ just (flatten (fst (perform i n ins r)))
perform-refines i n {r} {ins} vr vi
  with replace-keeps (smaller i (size r)) (smaller n (size r ∸ smaller i (size r))) vr vi
... | keeps v′ p′ , keeps vm pm
  rewrite p′ | pm =
  apply₁-replace (smaller i (size r)) (smaller n (size r ∸ smaller i (size r))) (flatten ins) (flatten r)
    (≤-size (smaller i (size r)) vr (smaller-≤ʳ i (size r)))

-- The result of a step, and its removed text, are valid ropes.
perform-keeps : ∀ i n {r ins} → Valid r → Valid ins →
  Valid (fst (perform i n ins r)) × Valid (Step.removed (snd (perform i n ins r)))
perform-keeps i n {r} vr vi
  with replace-keeps (smaller i (size r)) (smaller n (size r ∸ smaller i (size r))) vr vi
... | keeps v′ _ , keeps vm _ = v′ , vm

private
  front-length : ∀ {A : Set} (xs ys : List A) i → length xs ≡ i → i ≤ length (xs ++ ys)
  front-length [] ys zero p = _≤_.z≤n
  front-length (x ∷ xs) ys (suc i) refl = _≤_.s≤s (front-length xs ys i refl)

  drop-front : ∀ {A : Set} (xs ys : List A) i → length xs ≡ i → drop i (xs ++ ys) ≡ ys
  drop-front [] ys zero p = refl
  drop-front (x ∷ xs) ys (suc i) refl = drop-front xs ys i refl

  take-front : ∀ {A : Set} (xs ys : List A) i → length xs ≡ i → take i (xs ++ ys) ≡ xs
  take-front [] ys zero p = refl
  take-front (x ∷ xs) ys (suc i) refl = cong (x ∷_) (take-front xs ys i refl)

-- Undoing a performed step restores the text: the rope-level form of
-- `apply (invert c) (apply c t) ≡ t`.
undo-perform : ∀ i n {r ins} → Valid r → Valid ins →
  flatten (undo-step (snd (perform i n ins r)) (fst (perform i n ins r))) ≡ flatten r
undo-perform i n {r} {ins} vr vi
  with replace-keeps (smaller i (size r)) (smaller n (size r ∸ smaller i (size r))) vr vi
     | perform-refines i n vr vi
... | keeps v′ p′ , keeps vm pm | refines
  with replace-keeps (smaller i (size r)) (size ins) v′ vm
... | keeps vu pu , _ =
  just-injective (sym undone ∙ apply₁-invert (model st) (flatten r) (flatten r′) refines)
  where
  st = snd (perform i n ins r)
  r′ = fst (perform i n ins r)
  i′ = smaller i (size r)
  t = flatten r
  front-is : length (take i′ t) ≡ i′
  front-is = length-take i′ t (≤-size i′ vr (smaller-≤ʳ i (size r)))
  rest = flatten ins ++ drop (smaller n (size r ∸ i′)) (drop i′ t)
  inserted-back : take (size ins) (drop i′ (flatten r′)) ≡ flatten ins
  inserted-back =
    cong (λ u → take (size ins) (drop i′ u)) p′
    ∙ cong (take (size ins)) (drop-front (take i′ t) rest i′ front-is)
    ∙ cong (λ k → take k rest) (size-correct vi)
    ∙ take-front (flatten ins) _ (length (flatten ins)) refl
  within : i′ ≤ length (flatten r′)
  within = subst (λ u → i′ ≤ length u) (sym p′) (front-length (take i′ t) rest i′ front-is)
  undone : apply₁ (invert₁ (model st)) (flatten r′) ≡ just (flatten (undo-step st r′))
  undone =
    cong (λ x → apply₁ (edit i′ x (flatten (Step.removed st))) (flatten r′)) (sym inserted-back)
    ∙ apply₁-replace i′ (size ins) (flatten (Step.removed st)) (flatten r′) within
    ∙ cong just (sym pu)

private
  undo-keeps : ∀ s {a} → Valid a → Valid (Step.removed s) →
    Valid (undo-step s a) × flatten (undo-step s a) ≡
      take (Step.at s) (flatten a) ++ flatten (Step.removed s)
        ++ drop (size (Step.inserted s)) (drop (Step.at s) (flatten a))
  undo-keeps (step i removed ins) va vm with replace-keeps i (size ins) va vm
  ... | keeps v p , _ = v , p

  undo-respects : ∀ s {a b} → Valid a → Valid b → Valid (Step.removed s) → flatten a ≡ flatten b →
    flatten (undo-step s a) ≡ flatten (undo-step s b)
  undo-respects s va vb vm q =
    snd (undo-keeps s va vm)
    ∙ cong (λ x → take (Step.at s) x ++ flatten (Step.removed s)
                    ++ drop (size (Step.inserted s)) (drop (Step.at s) x)) q
    ∙ sym (snd (undo-keeps s vb vm))

-- The removed text of every step is a valid rope.
Removals : List Step → Set
Removals = All (λ s → Valid (Step.removed s))

private
  undo-all-valid : ∀ ss {a} → Valid a → Removals ss → Valid (undo-all ss a)
  undo-all-valid [] va _ = va
  undo-all-valid (s ∷ ss) va (All._∷_ vm vs) = undo-all-valid ss (fst (undo-keeps s va vm)) vs

  undo-all-respects : ∀ ss {a b} → Valid a → Valid b → Removals ss → flatten a ≡ flatten b →
    flatten (undo-all ss a) ≡ flatten (undo-all ss b)
  undo-all-respects [] va vb _ q = q
  undo-all-respects (s ∷ ss) va vb (All._∷_ vm vs) q =
    undo-all-respects ss (fst (undo-keeps s va vm)) (fst (undo-keeps s vb vm)) vs
      (undo-respects s va vb vm q)

  onto-undo : ∀ ranges {r} acc → Valid r → All (λ x → Valid (snd (snd x))) ranges → Removals acc →
    Valid (fst (perform-onto ranges (r , acc))) × Removals (snd (perform-onto ranges (r , acc))) ×
    flatten (undo-all (snd (perform-onto ranges (r , acc))) (fst (perform-onto ranges (r , acc))))
      ≡ flatten (undo-all acc r)
  onto-undo [] acc vr _ va = vr , va , refl
  onto-undo ((i , n , ins) ∷ rest) {r} acc vr (All._∷_ vi vs) va
    with perform-keeps i n vr vi
  ... | v₁ , vm
    with onto-undo rest (snd (perform i n ins r) ∷ acc) v₁ vs (All._∷_ vm va)
  ... | vf , vrs , p =
    vf , vrs ,
    (p ∙ undo-all-respects acc (fst (undo-keeps st v₁ vm)) vr va (undo-perform i n vr vi))
    where
    st = snd (perform i n ins r)

-- Undoing a transaction restores the text it started from.
undo-perform-all : ∀ ranges {r} → Valid r → All (λ x → Valid (snd (snd x))) ranges →
  flatten (undo-all (snd (perform-all ranges r)) (fst (perform-all ranges r))) ≡ flatten r
undo-perform-all ranges vr vs with onto-undo ranges [] vr vs All.[]
... | _ , _ , p = p
