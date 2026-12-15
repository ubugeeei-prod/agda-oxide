{-# OPTIONS --safe --without-K #-}

module eval_paths where

open import Agda.Builtin.Nat using (zero; suc; _+_; _-_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import eval_bounds using (sym)
open import eval_faces using (module FaceSystems)

------------------------------------------------------------------------
-- Endpoint reduction of path application commutes with substitution

-- `p @ r`, with the endpoints x and y of p's type, is x at i0 and y at i1
-- whatever p is. It beta-reduces on a path lambda and is otherwise
-- neutral. Substituting an endpoint for an interval variable can turn a
-- beta redex `(λ k → b) @ n` into an endpoint redex `(λ k → b) @ i0`, so
-- reducing before or after the substitution gives b[k := i0] or x. The two
-- agree up to conversion exactly when the boundary checks hold.
--
-- Terms denote values in an environment that places each interval
-- variable (`val`); a path also denotes a line over positions (`line`).
-- `Γ` gives the lines of path variables. `WF` asks, at every application,
-- that the path's line meet the given endpoints (`Ends`: the boundary
-- check of a path lambda, or the typing of a path variable), and that the
-- argument's variable is not captured by the lambda's binders. The section
-- proves:
--
-- * `sub-val`, `sub-line`: substitution is updating the environment.
-- * `red-sound`: a reduction step keeps the denotation.
-- * `commute`: reducing then substituting an endpoint denotes the same as
--   substituting then reducing, for well-formed terms.
-- * `Unchecked`: without the boundary check, a lambda whose body is not x
--   at i0 makes the two orders denote different values.
--
-- Conversion is read as equal denotation; the model omits types, levels,
-- dependent lines, and functions waiting for their interval argument.
module PathEndpoints (V : Set) (Γ : ℕ → FaceSystems.Position → V) where
  open FaceSystems using (Position; at0; at1; inside; Empty; absurd)
  open import Agda.Builtin.Unit using (⊤; tt)
  open import Agda.Builtin.Nat using (_==_)

  infixr 4 _,_
  infixr 2 _×_
  record _×_ (A B : Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B

  trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
  cong f refl = refl

  data I : Set where
    i0 i1 : I
    var : ℕ → I

  data Tm : Set where
    pt : V → Tm
    pv : ℕ → Tm
    plam : ℕ → Tm → Tm
    app : Tm → Tm → Tm → I → Tm

  Env : Set
  Env = ℕ → Position

  choose : {A : Set} → Bool → A → A → A
  choose true a _ = a
  choose false _ b = b

  upd : Env → ℕ → Position → Env
  upd ρ k q n = choose (n == k) q (ρ n)

  pos : Env → I → Position
  pos ρ i0 = at0
  pos ρ i1 = at1
  pos ρ (var n) = ρ n

  val : Tm → Env → V
  line : Tm → Env → Position → V
  val (pt v) ρ = v
  val (pv n) ρ = Γ n inside
  val (plam k b) ρ = val b (upd ρ k inside)
  val (app x y p r) ρ = line p ρ (pos ρ r)
  line (pt v) ρ q = v
  line (pv n) ρ q = Γ n q
  line (plam k b) ρ q = val b (upd ρ k q)
  line (app x y p r) ρ q = line p ρ (pos ρ r)

  -- Denotations depend on the environment pointwise.
  _≈_ : Env → Env → Set
  ρ ≈ ρ′ = ∀ n → ρ n ≡ ρ′ n

  choose-cong : {A : Set} (b : Bool) (a : A) {c d : A} → c ≡ d → choose b a c ≡ choose b a d
  choose-cong b a refl = refl

  upd-ext : ∀ {ρ ρ′} k q → ρ ≈ ρ′ → upd ρ k q ≈ upd ρ′ k q
  upd-ext k q e n = choose-cong (n == k) q (e n)

  pos-ext : ∀ {ρ ρ′} r → ρ ≈ ρ′ → pos ρ r ≡ pos ρ′ r
  pos-ext i0 e = refl
  pos-ext i1 e = refl
  pos-ext (var n) e = e n

  val-ext : ∀ t {ρ ρ′} → ρ ≈ ρ′ → val t ρ ≡ val t ρ′
  line-ext : ∀ t {ρ ρ′} q → ρ ≈ ρ′ → line t ρ q ≡ line t ρ′ q
  val-ext (pt v) e = refl
  val-ext (pv n) e = refl
  val-ext (plam k b) e = val-ext b (upd-ext k inside e)
  val-ext (app x y p r) {ρ} {ρ′} e =
    trans (cong (line p ρ) (pos-ext r e)) (line-ext p (pos ρ′ r) e)
  line-ext (pt v) q e = refl
  line-ext (pv n) q e = refl
  line-ext (plam k b) q e = val-ext b (upd-ext k q e)
  line-ext (app x y p r) {ρ} {ρ′} q e =
    trans (cong (line p ρ) (pos-ext r e)) (line-ext p (pos ρ′ r) e)

  ==-refl : ∀ n → (n == n) ≡ true
  ==-refl zero = refl
  ==-refl (suc n) = ==-refl n

  ==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
  ==-sound zero zero _ = refl
  ==-sound zero (suc n) ()
  ==-sound (suc m) zero ()
  ==-sound (suc m) (suc n) q = cong suc (==-sound m n q)

  ==-sym : ∀ m n → (m == n) ≡ (n == m)
  ==-sym zero zero = refl
  ==-sym zero (suc n) = refl
  ==-sym (suc m) zero = refl
  ==-sym (suc m) (suc n) = ==-sym m n

  -- Updating a variable twice keeps the second value.
  upd-twice : ∀ ρ n a b → upd (upd ρ n a) n b ≈ upd ρ n b
  upd-twice ρ n a b m with m == n
  ... | true = refl
  ... | false = refl

  -- Updates of different variables commute.
  upd-swap : ∀ ρ n k a b → (k == n) ≡ false → upd (upd ρ n a) k b ≈ upd (upd ρ k b) n a
  upd-swap ρ n k a b d m with m == k in mk | m == n in mn
  ... | true | true with ==-sound m k mk | ==-sound m n mn
  ...   | refl | refl with trans (sym (==-refl m)) d
  ...     | ()
  upd-swap ρ n k a b d m | true | false = refl
  upd-swap ρ n k a b d m | false | true = refl
  upd-swap ρ n k a b d m | false | false = refl

  ----------------------------------------------------------------------
  -- Substitution of an interval variable

  isub : ℕ → I → I → I
  isub n e i0 = i0
  isub n e i1 = i1
  isub n e (var m) = choose (m == n) e (var m)

  sub : ℕ → I → Tm → Tm
  sub n e (pt v) = pt v
  sub n e (pv m) = pv m
  sub n e (plam k b) = choose (k == n) (plam k b) (plam k (sub n e b))
  sub n e (app x y p r) = app (sub n e x) (sub n e y) (sub n e p) (isub n e r)

  or : Bool → Bool → Bool
  or true _ = true
  or false b = b

  binds : ℕ → Tm → Bool
  binds m (pt v) = false
  binds m (pv n) = false
  binds m (plam k b) = or (k == m) (binds m b)
  binds m (app x y p r) = or (binds m x) (or (binds m y) (binds m p))

  -- The argument's variable, if any, is not bound inside the term.
  Free : I → Tm → Set
  Free (var m) t = binds m t ≡ false
  Free _ t = ⊤

  or-l : ∀ {a b} → or a b ≡ false → a ≡ false
  or-l {true} ()
  or-l {false} _ = refl

  or-r : ∀ {a b} → or a b ≡ false → b ≡ false
  or-r {true} ()
  or-r {false} q = q

  free-x : ∀ r {x y p s} → Free r (app x y p s) → Free r x
  free-x i0 _ = tt
  free-x i1 _ = tt
  free-x (var m) {x} f = or-l {binds m x} f

  free-y : ∀ r {x y p s} → Free r (app x y p s) → Free r y
  free-y i0 _ = tt
  free-y i1 _ = tt
  free-y (var m) {x} {y} f = or-l {binds m y} (or-r {binds m x} f)

  free-p : ∀ r {x y p s} → Free r (app x y p s) → Free r p
  free-p i0 _ = tt
  free-p i1 _ = tt
  free-p (var m) {x} {y} f = or-r {binds m y} (or-r {binds m x} f)

  free-body : ∀ r {k b} → Free r (plam k b) → Free r b
  free-body i0 _ = tt
  free-body i1 _ = tt
  free-body (var m) {k} f = or-r {k == m} f

  -- The binder of a lambda is not the argument's variable.
  free-binder : ∀ r ρ k q {b} → Free r (plam k b) → pos (upd ρ k q) r ≡ pos ρ r
  free-binder i0 ρ k q _ = refl
  free-binder i1 ρ k q _ = refl
  free-binder (var m) ρ k q f rewrite ==-sym m k | or-l {k == m} f = refl

  pos-isub : ∀ ρ n e r → pos ρ (isub n e r) ≡ pos (upd ρ n (pos ρ e)) r
  pos-isub ρ n e i0 = refl
  pos-isub ρ n e i1 = refl
  pos-isub ρ n e (var m) with m == n
  ... | true = refl
  ... | false = refl

  -- Substitution is an update of the environment.
  sub-val : ∀ n e t ρ → Free e t → val (sub n e t) ρ ≡ val t (upd ρ n (pos ρ e))
  sub-line : ∀ n e t ρ q → Free e t → line (sub n e t) ρ q ≡ line t (upd ρ n (pos ρ e)) q
  sub-val n e (pt v) ρ f = refl
  sub-val n e (pv m) ρ f = refl
  sub-val n e (plam k b) ρ f with k == n in kn
  ... | true rewrite ==-sound k n kn =
    sym (val-ext b (upd-twice ρ n (pos ρ e) inside))
  ... | false =
    trans (sub-val n e b (upd ρ k inside) (free-body e f))
      (trans (cong (λ a → val b (upd (upd ρ k inside) n a)) (free-binder e ρ k inside f))
        (sym (val-ext b (upd-swap ρ n k (pos ρ e) inside kn))))
  sub-val n e (app x y p r) ρ f =
    trans (cong (line (sub n e p) ρ) (pos-isub ρ n e r))
      (sub-line n e p ρ _ (free-p e f))
  sub-line n e (pt v) ρ q f = refl
  sub-line n e (pv m) ρ q f = refl
  sub-line n e (plam k b) ρ q f with k == n in kn
  ... | true rewrite ==-sound k n kn =
    sym (val-ext b (upd-twice ρ n (pos ρ e) q))
  ... | false =
    trans (sub-val n e b (upd ρ k q) (free-body e f))
      (trans (cong (λ a → val b (upd (upd ρ k q) n a)) (free-binder e ρ k q f))
        (sym (val-ext b (upd-swap ρ n k (pos ρ e) q kn))))
  sub-line n e (app x y p r) ρ q f =
    trans (cong (line (sub n e p) ρ) (pos-isub ρ n e r))
      (sub-line n e p ρ _ (free-p e f))

  ----------------------------------------------------------------------
  -- Reduction and well-formedness

  red : Tm → Tm
  red (app x y p i0) = x
  red (app x y p i1) = y
  red (app x y (plam k b) (var m)) = sub k (var m) b
  red t = t

  Ends : Tm → Tm → Tm → Set
  Ends x y p = ∀ ρ → (line p ρ at0 ≡ val x ρ) × (line p ρ at1 ≡ val y ρ)

  WF : Tm → Set
  WF (pt v) = ⊤
  WF (pv n) = ⊤
  WF (plam k b) = WF b
  WF (app x y p r) = WF x × WF y × WF p × Ends x y p × Free r p

  red-sound : ∀ t → WF t → ∀ ρ → val (red t) ρ ≡ val t ρ
  red-sound (pt v) w ρ = refl
  red-sound (pv n) w ρ = refl
  red-sound (plam k b) w ρ = refl
  red-sound (app x y p i0) (_ , _ , _ , ends , _) ρ = sym (_×_.fst (ends ρ))
  red-sound (app x y p i1) (_ , _ , _ , ends , _) ρ = sym (_×_.snd (ends ρ))
  red-sound (app x y (pt v) (var m)) w ρ = refl
  red-sound (app x y (pv n) (var m)) w ρ = refl
  red-sound (app x y (plam k b) (var m)) (_ , _ , _ , _ , f) ρ =
    sub-val k (var m) b ρ (or-r {k == m} f)
  red-sound (app x y (app x′ y′ p r) (var m)) w ρ = refl

  -- An observation can omit any operands that do not contribute to the
  -- selected reduct. Both applications must meet their boundary checks.
  same-reduct : ∀ {t u} → WF t → WF u → red t ≡ red u → ∀ ρ → val t ρ ≡ val u ρ
  same-reduct {t} {u} wt wu eq ρ =
    trans (sym (red-sound t wt ρ))
      (trans (cong (λ r → val r ρ) eq) (red-sound u wu ρ))

  left-demand : ∀ x y p y′ p′ → WF (app x y p i0) → WF (app x y′ p′ i0) →
    ∀ ρ → val (app x y p i0) ρ ≡ val (app x y′ p′ i0) ρ
  left-demand x y p y′ p′ = λ w w′ → same-reduct {app x y p i0} {app x y′ p′ i0} w w′ refl

  right-demand : ∀ x y p x′ p′ → WF (app x y p i1) → WF (app x′ y p′ i1) →
    ∀ ρ → val (app x y p i1) ρ ≡ val (app x′ y p′ i1) ρ
  right-demand x y p x′ p′ = λ w w′ → same-reduct {app x y p i1} {app x′ y p′ i1} w w′ refl

  body-demand : ∀ x y x′ y′ k b m → WF (app x y (plam k b) (var m)) →
    WF (app x′ y′ (plam k b) (var m)) → ∀ ρ →
    val (app x y (plam k b) (var m)) ρ ≡ val (app x′ y′ (plam k b) (var m)) ρ
  body-demand x y x′ y′ k b m w w′ =
    same-reduct {app x y (plam k b) (var m)} {app x′ y′ (plam k b) (var m)} w w′ refl

  -- The opening of a checked path wrapper and a direct opening of its
  -- captured body may choose different fresh names for the same point.
  -- Only the body needs to admit substitution of the second name.
  open-captured : ∀ x y k b m n → WF (app x y (plam k b) (var m)) →
    Free (var n) b → ∀ ρ → ρ m ≡ ρ n →
    val (red (app x y (plam k b) (var m))) ρ ≡ val (sub k (var n) b) ρ
  open-captured x y k b m n w f ρ point =
    trans (red-sound (app x y (plam k b) (var m)) w ρ)
      (trans (cong (line (plam k b) ρ) point) (sym (sub-val k (var n) b ρ f)))

  -- An endpoint.
  data End : Set where
    zero-end one-end : End

  ⌜_⌝ : End → I
  ⌜ zero-end ⌝ = i0
  ⌜ one-end ⌝ = i1

  end-free : ∀ e t → Free ⌜ e ⌝ t
  end-free zero-end t = tt
  end-free one-end t = tt

  binds-sub : ∀ m n e t → binds m (sub n ⌜ e ⌝ t) ≡ binds m t
  binds-sub m n e (pt v) = refl
  binds-sub m n e (pv k) = refl
  binds-sub m n e (plam k b) with k == n
  ... | true = refl
  ... | false = cong (or (k == m)) (binds-sub m n e b)
  binds-sub m n e (app x y p r)
    rewrite binds-sub m n e x | binds-sub m n e y | binds-sub m n e p = refl

  free-sub : ∀ n e r p → Free r p → Free (isub n ⌜ e ⌝ r) (sub n ⌜ e ⌝ p)
  free-sub n e i0 p f = tt
  free-sub n e i1 p f = tt
  free-sub n e (var m) p f with m == n
  ... | true = end-free e (sub n ⌜ e ⌝ p)
  ... | false = trans (binds-sub m n e p) f

  -- Substituting an endpoint keeps a term well formed.
  wf-sub : ∀ n e t → WF t → WF (sub n ⌜ e ⌝ t)
  wf-sub n e (pt v) w = tt
  wf-sub n e (pv m) w = tt
  wf-sub n e (plam k b) w with k == n
  ... | true = w
  ... | false = wf-sub n e b w
  wf-sub n e (app x y p r) (wx , wy , wp , ends , f) =
    wf-sub n e x wx , wf-sub n e y wy , wf-sub n e p wp , ends′ ,
    free-sub n e r p f
    where
    ends′ : Ends (sub n ⌜ e ⌝ x) (sub n ⌜ e ⌝ y) (sub n ⌜ e ⌝ p)
    ends′ ρ =
      trans (sub-line n ⌜ e ⌝ p ρ at0 (end-free e p))
        (trans (_×_.fst (ends (upd ρ n (pos ρ ⌜ e ⌝)))) (sym (sub-val n ⌜ e ⌝ x ρ (end-free e x)))) ,
      trans (sub-line n ⌜ e ⌝ p ρ at1 (end-free e p))
        (trans (_×_.snd (ends (upd ρ n (pos ρ ⌜ e ⌝)))) (sym (sub-val n ⌜ e ⌝ y ρ (end-free e y))))

  -- Reducing commutes with substituting an endpoint, up to denotation.
  commute : ∀ t → WF t → ∀ n e ρ →
            val (red (sub n ⌜ e ⌝ t)) ρ ≡ val (sub n ⌜ e ⌝ (red t)) ρ
  commute t w n e ρ =
    trans (red-sound (sub n ⌜ e ⌝ t) (wf-sub n e t w) ρ)
      (trans (sub-val n ⌜ e ⌝ t ρ (end-free e t))
        (trans (sym (red-sound t w ρ′))
          (sym (sub-val n ⌜ e ⌝ (red t) ρ (end-free e (red t))))))
    where
    ρ′ : Env
    ρ′ = upd ρ n (pos ρ ⌜ e ⌝)

  -- A square boundary checks both ends of each incident edge.
  -- This condition alone does not assert the existence of a filler.
  record Boundary (a₀₀ a₀₁ a₁₀ a₁₁ p q r s : Tm) : Set where
    constructor boundary
    field
      row₀ : Ends a₀₀ a₀₁ p
      row₁ : Ends a₁₀ a₁₁ q
      col₀ : Ends a₀₀ a₁₀ r
      col₁ : Ends a₀₁ a₁₁ s

  flip : ∀ {a b c d p q r s} → Boundary a b c d p q r s → Boundary a c b d r s p q
  flip (boundary top bottom left right) = boundary left right top bottom

  -- One fixed edge already determines its first corner. This also
  -- applies after transposition, when that edge becomes a column.
  first-unique : ∀ a a′ b b′ p → Ends a b p → Ends a′ b′ p →
    ∀ ρ → val a ρ ≡ val a′ ρ
  first-unique a a′ b b′ p left right ρ = trans (sym (_×_.fst (left ρ))) (_×_.fst (right ρ))

-- Without the boundary check the two orders differ: a path from true to
-- false whose lambda body is constantly false, applied to a variable that
-- is then set to i0.
module Unchecked where
  open FaceSystems using (Position; inside; Empty)
  open PathEndpoints Bool (λ _ _ → true) using
    (i0; var; Tm; pt; plam; app; Env; val; sub; red; Ends; module _×_)

  lam-false : Tm
  lam-false = plam 0 (pt false)

  redex : Tm
  redex = app (pt true) (pt false) lam-false (var 1)

  everywhere-inside : Env
  everywhere-inside _ = inside

  substitute-first : val (red (sub 1 i0 redex)) everywhere-inside ≡ true
  substitute-first = refl

  reduce-first : val (sub 1 i0 (red redex)) everywhere-inside ≡ false
  reduce-first = refl

  -- The lambda fails its boundary check, so the term is not well formed.
  unchecked : Ends (pt true) (pt false) lam-false → Empty
  unchecked ends with _×_.fst (ends everywhere-inside)
  ... | ()

-- The open square of decision 0705. A and B are grammars of neutral
-- forms. In particular g stands for the first projection of an unknown
-- section. A line can join two distinct forms without making them the
-- same form. This models endpoint conversion in this fragment only.
module SquareCorner where
  open FaceSystems using (Position; at0; inside; at1; Empty)
  open import Agda.Builtin.Unit using (tt)

  mutual
    data A : Set where
      x ηᵢ : A
      g : B → A
    data B : Set where
      f : A → B
      εᵢ : B

  η : Position → A
  η at0 = g (f x)
  η inside = ηᵢ
  η at1 = x

  -- Path variable zero stands for cong f (η x), variable one for
  -- ε (f x). Both run from f (g (f x)) to f x.
  edges : ℕ → Position → B
  edges zero i = f (η i)
  edges (suc _) at0 = f (g (f x))
  edges (suc _) inside = εᵢ
  edges (suc _) at1 = f x

  open PathEndpoints B edges using
    (trans; i0; var; Tm; pt; pv; plam; app; Env; val; sub; red; Ends; WF; commute; Boundary
    ; boundary; _,_; flip; first-unique; ⌜_⌝)

  start end : Tm
  start = pt (f (g (f x)))
  end = pt (f x)

  -- Expose a beta step by eta-expanding the first edge.
  first : Tm
  first = plam 0 (app start end (pv 0) (var 0))

  first-ends : Ends start end first
  first-ends ρ = refl , refl

  checked : Boundary start end start end first (pv 1) start end
  checked = boundary first-ends (λ ρ → refl , refl)
    (λ ρ → refl , refl) (λ ρ → refl , refl)

  flipped : Boundary start start end end start end first (pv 1)
  flipped = flip checked

  ρ₀ : Env
  ρ₀ _ = inside

  distinct : f (g (f x)) ≡ f x → Empty
  distinct ()

  -- Even if all the other edges and corners can be chosen freely,
  -- the first row cannot start at f x.
  mismatched : ∀ {b c d q r s} → Boundary end b c d first q r s → Empty
  mismatched {b} bad =
    distinct (first-unique start end end b first first-ends (Boundary.row₀ bad) ρ₀)

  application : Tm → Tm
  application corner = app corner end first (var 1)

  -- Supplying f x instead would select that corner by endpoint
  -- reduction, while beta reduction would expose the edge's own start.
  substitute-first : val (red (sub 1 i0 (application end))) ρ₀ ≡ f x
  substitute-first = refl

  reduce-first : val (sub 1 i0 (red (application end))) ρ₀ ≡ f (g (f x))
  reduce-first = refl

  disagree : val (red (sub 1 i0 (application end))) ρ₀ ≡
             val (sub 1 i0 (red (application end))) ρ₀ → Empty
  disagree eq = distinct (trans (sym reduce-first) (trans (sym eq) substitute-first))

  well-formed : WF (application start)
  well-formed = tt , tt , (tt , tt , tt , (λ ρ → refl , refl) , refl) , first-ends , refl

  agree : ∀ e ρ → val (red (sub 1 ⌜ e ⌝ (application start))) ρ ≡
                  val (sub 1 ⌜ e ⌝ (red (application start))) ρ
  agree e ρ = commute (application start) well-formed 1 e ρ
