{-# OPTIONS --safe --without-K #-}

module unify_level_completeness where

open import Agda.Builtin.Nat using (zero; suc; _+_; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import unify_arguments using (trans; cong)
open import unify_level_order
  using (module LevelOrder; module LevelCompleteness; module ZeroSum)

------------------------------------------------------------------------
-- The level order is complete on normal forms

-- `LevelCompleteness` covers a constant or one shifted variable. This
-- section covers every level in normal form, including several variables
-- and a variable with a constant, as in `Set (ℓ ⊔ 1)` or `Set (a ⊔ b)`.
-- A level is normal when its variables are distinct and `make` leaves its
-- constant in place: the constant is zero or above every offset. On normal
-- levels, `leq a b` holds exactly when a ≤ b in every environment
-- (`normal-complete` with `leq-sound`).
--
-- The proof has two halves. `atom-below` reads the semantic order back
-- into structure: each atom of a has an atom of b with the same variable
-- and an offset at least as large, which an environment that sends that
-- variable high would otherwise refute. `merge-inv` then follows the
-- merge one inserted atom at a time and shows that the merged atoms are
-- exactly b's atoms, so `equal` compares equal sizes and finds every atom.
--
-- Normality is an assumption about the levels that evaluation produces;
-- this section does not prove that `level_maximum` in `eval.ml` returns
-- normal levels. Two non-normal levels with the same value can be
-- refused: the duplicated atom below survives the merge and changes the
-- size. This is a specification of the algorithm on the model, not a
-- proof about `unify.ml`.
module LevelNormalCompleteness where
  open LevelOrder using
    (Empty; Either; left; right; cong-suc; max; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc
    ; max-left; max-right; max-least; max-≤; +-left; Atom; atom; Lvl; lvl; Env; sem*; sem
    ; _||_; _≤ᵇ_; step; insert; merge; covered; choose; make; same-atom; elem; all-in; size
    ; equal; leq; ==-sound; ==-refl; ≤ᵇ-sound; _∈_; here; there; member-≤; Below; below-there
    ; self-below; all-below; covered-sound; below)
  open LevelCompleteness using
    (≤ᵇ-complete; at; at-here; at-other; max-zero; ≤-≡; not-suc-≤; ≤-+-left; absurd)
  open ZeroSum using (+-suc)

  _ : leq (lvl 0 (atom 0 0 ∷ atom 0 0 ∷ [])) (lvl 0 (atom 0 0 ∷ [])) ≡ false
  _ = refl

  sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  zero-env : Env
  zero-env _ = zero

  data Distinct : List Atom → Set where
    none : Distinct []
    cons : ∀ {x k as} → (∀ {j} → atom x j ∈ as → Empty) → Distinct as →
      Distinct (atom x k ∷ as)

  record Normal (l : Lvl) : Set where
    constructor normal
    field
      apart : Distinct (Lvl.atoms l)
      settled : make (Lvl.constant l) (Lvl.atoms l) ≡ l

  -- Numeric and boolean facts.
  ≤-antisym : ∀ {m n} → m ≤ n → n ≤ m → m ≡ n
  ≤-antisym z≤n z≤n = refl
  ≤-antisym (s≤s p) (s≤s q) = cong-suc (≤-antisym p q)

  ≤ᵇ-false : ∀ m n → (m ≤ᵇ n) ≡ false → suc n ≤ m
  ≤ᵇ-false zero n ()
  ≤ᵇ-false (suc m) zero _ = s≤s z≤n
  ≤ᵇ-false (suc m) (suc n) p = s≤s (≤ᵇ-false m n p)

  peel : ∀ {m n} → suc m ≤ suc n → m ≤ n
  peel (s≤s p) = p

  max-cases : ∀ {n} a b → n ≤ max a b → Either (n ≤ a) (n ≤ b)
  max-cases zero b p = right p
  max-cases (suc a) zero p = left p
  max-cases {zero} (suc a) (suc b) p = left z≤n
  max-cases {suc n} (suc a) (suc b) (s≤s p) with max-cases a b p
  ... | left q = left (s≤s q)
  ... | right q = right (s≤s q)

  ||-true : ∀ b → (b || true) ≡ true
  ||-true true = refl
  ||-true false = refl

  ||-false-left : ∀ {a b} → (a || b) ≡ false → a ≡ false
  ||-false-left {false} _ = refl
  ||-false-left {true} ()

  ||-false-right : ∀ {a b} → (a || b) ≡ false → b ≡ false
  ||-false-right {false} p = p
  ||-false-right {true} ()

  clash : ∀ {A : Set} {b : Bool} → b ≡ false → b ≡ true → A
  clash refl ()

  -- Each atom of a is below an atom of b with the same variable, or some
  -- environment puts a above b.
  data Under (x k : ℕ) : List Atom → Set where
    end : Under x k []
    apart-var : ∀ {y j bs} → (x == y) ≡ false → Under x k bs → Under x k (atom y j ∷ bs)
    lower : ∀ {j bs} → suc j ≤ k → Under x k bs → Under x k (atom x j ∷ bs)

  same-var : ∀ {x k j bs} → Either (Below (atom x k) bs) (Under x k bs) →
    ∀ e → (k ≤ᵇ j) ≡ e →
    Either (Below (atom x k) (atom x j ∷ bs)) (Under x k (atom x j ∷ bs))
  same-var {k = k} {j} _ true p = left (below here (≤ᵇ-sound k j p))
  same-var (left q) false _ = left (below-there q)
  same-var {k = k} {j} (right u) false p = right (lower (≤ᵇ-false k j p) u)

  next-var : ∀ {x k y j bs} → Either (Below (atom x k) bs) (Under x k bs) →
    ∀ e → (x == y) ≡ e →
    Either (Below (atom x k) (atom y j ∷ bs)) (Under x k (atom y j ∷ bs))
  next-var {x} {k} {y} {j} r true p with ==-sound x y p
  ... | refl = same-var r (k ≤ᵇ j) refl
  next-var (left q) false _ = left (below-there q)
  next-var (right u) false p = right (apart-var p u)

  below? : ∀ x k bs → Either (Below (atom x k) bs) (Under x k bs)
  below? x k [] = right end
  below? x k (atom y j ∷ bs) = next-var (below? x k bs) (x == y) refl

  -- Sending x to v above every offset of bs puts bs below v + k.
  under-< : ∀ {x k bs} v → Under x k bs → suc (sem* bs zero-env) ≤ v →
    suc (sem* bs (at x v)) ≤ v + k
  under-< {k = k} v end h = ≤-trans h (≤-+-left v k)
  under-< {x} {k} {atom y j ∷ bs} v (apart-var p u) h =
    max-least
      (≤-≡ (cong (λ w → suc (w + j)) (sym (at-other x y v p))) refl
        (≤-trans (≤-trans (s≤s (max-left j (sem* bs zero-env))) h) (≤-+-left v k)))
      (under-< v u (≤-trans (s≤s (max-right j (sem* bs zero-env))) h))
  under-< {x} {k} {atom _ j ∷ bs} v (lower q u) h =
    max-least
      (≤-≡ (trans (+-suc v j) (cong (λ w → suc (w + j)) (sym (at-here x v)))) refl
        (+-left v q))
      (under-< v u (≤-trans (s≤s (max-right j (sem* bs zero-env))) h))

  escape : ∀ c as d bs {x k} → (∀ ρ → sem (lvl c as) ρ ≤ sem (lvl d bs) ρ) →
    atom x k ∈ as → Under x k bs → Empty
  escape c as d bs {x} {k} f m u =
    not-suc-≤ (v + k) (≤-trans (s≤s high) (≤-trans (s≤s (f ρ)) low))
    where
      v = suc (max d (sem* bs zero-env))
      ρ = at x v
      high : v + k ≤ sem (lvl c as) ρ
      high = ≤-≡ (cong (λ w → w + k) (at-here x v)) refl
        (≤-trans (member-≤ ρ m) (max-right c (sem* as ρ)))
      low : suc (sem (lvl d bs) ρ) ≤ v + k
      low = max-least
        (≤-trans (s≤s (max-left d (sem* bs zero-env))) (≤-+-left v k))
        (under-< v u (s≤s (max-right d (sem* bs zero-env))))

  atom-below : ∀ c as d bs → (∀ ρ → sem (lvl c as) ρ ≤ sem (lvl d bs) ρ) →
    ∀ {a} → a ∈ as → Below a bs
  atom-below c as d bs f {atom x k} m with below? x k bs
  ... | left q = q
  ... | right u = absurd (escape c as d bs f m u)

  -- Insertion: what it keeps, what it adds, and that variables stay distinct.
  data Inserted (x k : ℕ) (L : List Atom) : Atom → Set where
    new : Inserted x k L (atom x k)
    bumped : ∀ {j} → atom x j ∈ L → Inserted x k L (atom x (max j k))
    old : ∀ {a} → a ∈ L → Inserted x k L a

  lift : ∀ {x k L b a} → Inserted x k L a → Inserted x k (b ∷ L) a
  lift new = new
  lift (bumped m) = bumped (there m)
  lift (old m) = old (there m)

  bump : ∀ {x z i k L} → x ≡ z → Inserted x k (atom z i ∷ L) (atom z (max i k))
  bump refl = bumped here

  step-members : ∀ e {x z i k L rest a} → (x == z) ≡ e →
    a ∈ step e z i L rest k → (a ∈ rest → Inserted x k L a) →
    Inserted x k (atom z i ∷ L) a
  step-members true {x} {z} p here _ = bump (==-sound x z p)
  step-members true p (there m) _ = old (there m)
  step-members false p here _ = old here
  step-members false p (there m) f = lift (f m)

  insert-members : ∀ L x k {a} → a ∈ insert L x k → Inserted x k L a
  insert-members [] x k here = new
  insert-members [] x k (there ())
  insert-members (atom z i ∷ L) x k m =
    step-members (x == z) refl m (insert-members L x k)

  hit-true : ∀ {x y j k L} rest → x ≡ y →
    (∀ {i} → atom x i ∈ (atom y j ∷ L) → i ≤ k) → atom x k ∈ step true y j L rest k
  hit-true rest refl h rewrite max-≤ (h here) = here

  insert-hit : ∀ L x k → (∀ {i} → atom x i ∈ L → i ≤ k) → atom x k ∈ insert L x k
  insert-hit [] x k h = here
  insert-hit (atom y j ∷ L) x k h = go (x == y) refl
    where
      go : ∀ e → (x == y) ≡ e → atom x k ∈ step e y j L (insert L x k) k
      go true p = hit-true (insert L x k) (==-sound x y p) h
      go false _ = there (insert-hit L x k (λ m → h (there m)))

  step-other : ∀ e {x y j z i} L rest k → (x == y) ≡ false → (x == z) ≡ e →
    atom y j ∈ (atom z i ∷ L) → (atom y j ∈ L → atom y j ∈ rest) →
    atom y j ∈ step e z i L rest k
  step-other true L rest k p q here _ = clash p q
  step-other true L rest k p q (there m) _ = there m
  step-other false L rest k p q here _ = here
  step-other false L rest k p q (there m) f = there (f m)

  insert-other : ∀ L x k {y j} → (x == y) ≡ false → atom y j ∈ L →
    atom y j ∈ insert L x k
  insert-other [] x k p ()
  insert-other (atom z i ∷ L) x k {y} {j} p m =
    step-other (x == z) {x} {y} {j} {z} {i} L (insert L x k) k p refl m (insert-other L x k p)

  ==-false : ∀ {x z} → (x == z) ≡ false → x ≡ z → Empty
  ==-false {x} p refl = clash p (==-refl x)

  fresh-gone : ∀ {z x k L j} → (x == z) ≡ false → (∀ {i} → atom z i ∈ L → Empty) →
    Inserted x k L (atom z j) → Empty
  fresh-gone {z} p f new = ==-false {z} p refl
  fresh-gone {z} p f (bumped _) = ==-false {z} p refl
  fresh-gone p f (old n) = f n

  step-distinct : ∀ e {x z i k L rest} → (x == z) ≡ e → Distinct (atom z i ∷ L) →
    (Distinct L → Distinct rest) → (∀ {j} → atom z j ∈ rest → Inserted x k L (atom z j)) →
    Distinct (step e z i L rest k)
  step-distinct true _ (cons f d) _ _ = cons f d
  step-distinct false p (cons f d) g members =
    cons (λ m → fresh-gone p f (members m)) (g d)

  insert-distinct : ∀ L x k → Distinct L → Distinct (insert L x k)
  insert-distinct [] x k _ = cons {x} {k} {[]} (λ ()) none
  insert-distinct (atom z i ∷ L) x k d =
    step-distinct (x == z) refl d (insert-distinct L x k) (insert-members L x k)

  -- A variable has one offset in a list of distinct variables.
  same-offset : ∀ {B x y j h} → Distinct B → atom x j ∈ B → atom y h ∈ B → x ≡ y → j ≡ h
  same-offset (cons _ _) here here _ = refl
  same-offset (cons f _) here (there m) refl = absurd (f m)
  same-offset (cons f _) (there m) here refl = absurd (f m)
  same-offset (cons _ d) (there m) (there n) e = same-offset d m n e

  unique : ∀ {B x j h} → Distinct B → atom x j ∈ B → atom x h ∈ B → j ≡ h
  unique d m n = same-offset d m n refl

  -- Merging b's atoms into a's, one at a time. B is b's atom list, L the
  -- merged list so far, and rest the atoms still to insert.
  record Inv (B L rest : List Atom) : Set where
    field
      apart : Distinct L
      bounded : ∀ {a} → a ∈ L → Below a B
      kept : ∀ {a} → a ∈ B → Either (a ∈ L) (a ∈ rest)
      within : ∀ {a} → a ∈ rest → a ∈ B

  capped : ∀ {B L x k} → Distinct B → (∀ {a} → a ∈ L → Below a B) →
    atom x k ∈ B → ∀ {i} → atom x i ∈ L → i ≤ k
  capped dB bd mk mi with bd mi
  ... | below m le = ≤-≡ refl (unique dB m mk) le

  raised : ∀ {B L x k a} → Distinct B → (∀ {a} → a ∈ L → Below a B) →
    atom x k ∈ B → Inserted x k L a → Below a B
  raised dB bd mk new = self-below mk
  raised dB bd mk (bumped mi) = below mk (max-least (capped dB bd mk mi) (≤-refl _))
  raised dB bd mk (old m) = bd m

  keep-old : ∀ {B L x k y j} → Distinct B → (∀ {a} → a ∈ L → Below a B) →
    atom x k ∈ B → atom y j ∈ B → atom y j ∈ L →
    ∀ e → (x == y) ≡ e → atom y j ∈ insert L x k
  keep-old {L = L} {x} {k} {y} dB bd mk mb ml true p with ==-sound x y p
  ... | refl rewrite unique dB mb mk = insert-hit L x k (capped dB bd mk)
  keep-old {L = L} {x} {k} dB bd mk mb ml false p = insert-other L x k p ml

  keep : ∀ {B L x k rest a} → Distinct B → (∀ {a} → a ∈ L → Below a B) →
    atom x k ∈ B → a ∈ B → Either (a ∈ L) (a ∈ (atom x k ∷ rest)) →
    Either (a ∈ insert L x k) (a ∈ rest)
  keep {x = x} {a = atom y j} dB bd mk mb (left ml) =
    left (keep-old dB bd mk mb ml (x == y) refl)
  keep {L = L} {x} {k} dB bd mk mb (right here) =
    left (insert-hit L x k (capped dB bd mk))
  keep dB bd mk mb (right (there m)) = right m

  insert-inv : ∀ {B L x k rest} → Distinct B → Inv B L (atom x k ∷ rest) →
    Inv B (insert L x k) rest
  insert-inv {B} {L} {x} {k} dB i = record
    { apart = insert-distinct L x k (Inv.apart i)
    ; bounded = λ m → raised dB (Inv.bounded i) mk (insert-members L x k m)
    ; kept = λ m → keep dB (Inv.bounded i) mk m (Inv.kept i m)
    ; within = λ m → Inv.within i (there m)
    }
    where
      mk = Inv.within i here

  merge-inv : ∀ {B} → Distinct B → ∀ L rest → Inv B L rest → Inv B (merge L rest) []
  merge-inv dB L [] i = i
  merge-inv dB L (atom x k ∷ rest) i = merge-inv dB (insert L x k) rest (insert-inv dB i)

  -- At the end the merged atoms are exactly B's.
  merged-in : ∀ {B L} → Inv B L [] → ∀ {a} → a ∈ L → a ∈ B
  merged-in i {atom y j} m with Inv.bounded i m
  ... | below mb le with Inv.kept i mb
  ...   | left ml rewrite unique (Inv.apart i) m ml = mb
  ...   | right ()

  merged-has : ∀ {B L} → Inv B L [] → ∀ {a} → a ∈ B → a ∈ L
  merged-has i m with Inv.kept i m
  ... | left ml = ml
  ... | right ()

  -- Two lists that contain each other, with distinct entries, have one size.
  drop : ∀ {a : Atom} {M} → a ∈ M → List Atom
  drop {M = _ ∷ M} here = M
  drop {M = b ∷ _} (there m) = b ∷ drop m

  drop-size : ∀ {a M} (m : a ∈ M) → size M ≡ suc (size (drop m))
  drop-size here = refl
  drop-size (there m) = cong suc (drop-size m)

  drop-keeps : ∀ {a b M} (m : a ∈ M) → b ∈ M → Either (b ≡ a) (b ∈ drop m)
  drop-keeps here here = left refl
  drop-keeps here (there n) = right n
  drop-keeps (there m) here = right here
  drop-keeps (there m) (there n) with drop-keeps m n
  ... | left e = left e
  ... | right k = right (there k)

  size-≤ : ∀ {L M} → Distinct L → (∀ {a} → a ∈ L → a ∈ M) → size L ≤ size M
  size-≤ {[]} _ _ = z≤n
  size-≤ {atom x k ∷ L} (cons f d) sub =
    ≤-≡ refl (sym (drop-size (sub here))) (s≤s (size-≤ d inner))
    where
      inner : ∀ {a} → a ∈ L → a ∈ drop (sub here)
      inner m with drop-keeps (sub here) (sub (there m))
      ... | left refl = absurd (f m)
      ... | right n = n

  -- equal finds each atom.
  elem-complete : ∀ {a bs} → a ∈ bs → elem a bs ≡ true
  elem-complete {atom x k} here rewrite ==-refl x | ==-refl k = refl
  elem-complete {a} {b ∷ bs} (there m) rewrite elem-complete m = ||-true (same-atom a b)

  all-in-complete : ∀ L {bs} → (∀ {a} → a ∈ L → a ∈ bs) → all-in L bs ≡ true
  all-in-complete [] _ = refl
  all-in-complete (a ∷ L) sub
    rewrite elem-complete (sub here) = all-in-complete L (λ m → sub (there m))

  -- The constant: covered decides whether an offset reaches it.
  covered-complete : ∀ n M → suc n ≤ sem* M zero-env → covered (suc n) M ≡ true
  covered-complete n [] ()
  covered-complete n (atom y k ∷ M) p with max-cases k (sem* M zero-env) p
  ... | left q rewrite ≤ᵇ-complete q = refl
  ... | right q rewrite covered-complete n M q = ||-true (suc n ≤ᵇ k)

  covered-bound : ∀ d M → covered (suc d) M ≡ false → sem* M zero-env ≤ d
  covered-bound d [] _ = z≤n
  covered-bound d (atom y k ∷ M) p =
    max-least (peel (≤ᵇ-false (suc d) k (||-false-left p)))
      (covered-bound d M (||-false-right {suc d ≤ᵇ k} p))

  zero-suc : ∀ {n} → zero ≡ suc n → Empty
  zero-suc ()

  uncovered : ∀ d bs → make (suc d) bs ≡ lvl (suc d) bs → covered (suc d) bs ≡ false
  uncovered d bs = go (covered (suc d) bs) refl
    where
      go : ∀ e → covered (suc d) bs ≡ e → choose e (suc d) bs ≡ lvl (suc d) bs →
        covered (suc d) bs ≡ false
      go true _ e = absurd (zero-suc (cong Lvl.constant e))
      go false p _ = p

  -- With the same atoms, the merged constant settles to b's.
  constant-settles : ∀ c d L bs → make d bs ≡ lvl d bs →
    sem* L zero-env ≤ sem* bs zero-env → sem* bs zero-env ≤ sem* L zero-env →
    c ≤ max d (sem* bs zero-env) → make (max c d) L ≡ lvl d L
  constant-settles zero zero L bs _ _ _ _ = refl
  constant-settles (suc c) zero L bs _ _ up p
    rewrite covered-complete c L (≤-trans p up) = refl
  constant-settles c (suc d) L bs s down _ p
    rewrite max-≤ (≤-trans p (max-least (≤-refl (suc d))
      (≤-trans (covered-bound d bs (uncovered d bs s)) (≤-suc d)))) =
    go (covered (suc d) L) refl
    where
      go : ∀ e → covered (suc d) L ≡ e → choose e (suc d) L ≡ lvl (suc d) L
      go true q = absurd (not-suc-≤ d (≤-trans (covered-sound (suc d) L zero-env q)
        (≤-trans down (covered-bound d bs (uncovered d bs s)))))
      go false _ = refl

  settle-equal : ∀ {m d L bs} → m ≡ lvl d L → size L ≡ size bs →
    all-in L bs ≡ true → equal m (lvl d bs) ≡ true
  settle-equal {d = d} {bs = bs} refl s a
    rewrite ==-refl d | s | ==-refl (size bs) | a = refl

  normal-complete : ∀ {a b} → Normal a → Normal b →
    (∀ ρ → sem a ρ ≤ sem b ρ) → leq a b ≡ true
  normal-complete {lvl c as} {lvl d bs} (normal da _) (normal db sb) f =
    settle-equal
      (constant-settles c d L bs sb
        (all-below zero-env L bs (λ _ m → self-below (merged-in i m)))
        (all-below zero-env bs L (λ _ m → self-below (merged-has i m)))
        (≤-trans (max-left c (sem* as zero-env)) (f zero-env)))
      (≤-antisym (size-≤ (Inv.apart i) (merged-in i)) (size-≤ db (merged-has i)))
      (all-in-complete L (merged-in i))
    where
      L = merge as bs
      i : Inv bs L []
      i = merge-inv db as bs record
        { apart = da
        ; bounded = atom-below c as d bs f
        ; kept = right
        ; within = λ m → m
        }

  -- Two variables, and a variable with a constant.
  set-a⊔b set-b⊔a set-a⊔1 set-a⊔2 set-suc-a⊔b : Lvl
  set-a⊔b = lvl 0 (atom 0 0 ∷ atom 1 0 ∷ [])
  set-b⊔a = lvl 0 (atom 1 0 ∷ atom 0 0 ∷ [])
  set-a⊔1 = lvl 1 (atom 0 0 ∷ [])
  set-a⊔2 = lvl 2 (atom 0 0 ∷ [])
  set-suc-a⊔b = lvl 0 (atom 0 1 ∷ atom 1 0 ∷ [])

  _ : leq set-a⊔b set-b⊔a ≡ true
  _ = refl

  _ : leq set-a⊔1 set-a⊔2 ≡ true
  _ = refl

  _ : leq set-a⊔2 set-a⊔1 ≡ false
  _ = refl

  _ : leq set-a⊔b set-suc-a⊔b ≡ true
  _ = refl
