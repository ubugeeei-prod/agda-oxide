{-# OPTIONS --safe --without-K --erasure #-}

module ui.compile_templates (Backend : Set) where

open import prelude.bool using (Bool; true; false)
open import prelude.decidable using (Dec; yes; no; DecEq; map′)
open import prelude.equality using (_≡_; refl; trans; cong; cong₂)
open import prelude.list using (List; []; _∷_; _++_)
open import prelude.logic using (⊤; _×_; _,_; fst; snd)
open import prelude.maybe using (Maybe; nothing; just)
open import prelude.string using (String; _≟ˢ_)
open import prelude.nat using (ℕ; _≟ℕ_)
open import signals.graph using (Ctx; Env; Mask)
open import signals.dynamic using (Reader; give; _>>=ʳ_; Reads) renaming (value to result)
open import ui.availability using
  ( Availability; ready; mayWait; _⊔_; ErrorName; rejected; network; remote
  )
open import ui.dom using (Node; Attribute; _≟ⁿˢ_)
open import ui.html using (tag-name; attr-name; encode)
open import ui.keyed using (Entry)
open import ui.core Backend using
  ( View; text; show; element; void; switch; each; suspense; catch; island; nested; for
  ; Children; Props; attr; []; _∷_
  )
open import ui.ssr_render Backend using
  ( Status; waiting; value; failed; Fault; fault; Avail; status; map-avail; both; props
  ; render-setup; text-node; map-status; pair-status; element-node; void-node; attribute
  ; concatenate; second; widen-left; widen-right
  )
open import ui.compile_readers Backend using
  ( Ref; props-at; signal-reader; draw-setup; then; signal-read
  )

------------------------------------------------------------------------
-- Templates

-- The newest value of an environment, and the rest.
top : ∀ {X Δ} → Env (X ∷ Δ) → X
top (x , _) = x

pop : ∀ {X Δ} → Env (X ∷ Δ) → Env Δ
pop (_ , vs) = vs

-- A value a hole holds, with its decision of equality and the reader that
-- computes it from the cells.
record Bind (Γ : Ctx) (X : Set) : Set₁ where
  constructor bind
  field
    eq : DecEq X
    reader : Reader Γ X

-- The value of a hole at the cells.
at : ∀ {Γ X} → Bind Γ X → Env Γ → X
at b vs = result (Bind.reader b) vs

-- A template is the static structure of a view with holes. `branch` keeps
-- both branches compiled and shows one; `region` is a hole whose whole
-- fragment is recomputed, used for nested components; `boundary` is a
-- Suspense boundary. A `listing` is a list whose items each mount their
-- own template: it adds no hole, and the runtime keeps its table beside
-- the graph. It keys an element by its position and value.
data Template (Γ : Ctx) : Availability → Set₁
data Attributes (Γ : Ctx) : Availability → Set₁
data Templates (Γ : Ctx) : Availability → Set₁

data Template Γ where
  static : ∀ {p} → Avail p (List Node) → Template Γ p
  bind-text : ∀ {p} → Bind Γ (Avail p String) → Template Γ p
  tag : ∀ {p q} → String → Attributes Γ p → Templates Γ q → Template Γ (p ⊔ q)
  void-tag : ∀ {p} → String → Attributes Γ p → Template Γ p
  branch : ∀ {p q r} → Bind Γ (Avail p Bool) → Template Γ q → Template Γ r →
    Template Γ (p ⊔ (q ⊔ r))
  region : ∀ {p} → Bind Γ (Avail p (List Node)) → Template Γ p
  boundary : Template Γ ready → Template Γ mayWait → Template Γ ready
  listing : ∀ {p q} {A K : Set} → (ℕ → A → K) → DecEq K → Reader Γ (Avail p (List A)) →
    (A → Template Γ q) → Template Γ (p ⊔ q)

data Attributes Γ where
  [] : Attributes Γ ready
  bind-attribute : ∀ {p q} → String → Bind Γ (Avail p (Maybe String)) →
    Attributes Γ q → Attributes Γ (p ⊔ q)

data Templates Γ where
  [] : Templates Γ ready
  _∷_ : ∀ {p q} → Template Γ p → Templates Γ q → Templates Γ (p ⊔ q)

------------------------------------------------------------------------
-- The tables of lists

-- A mounted item of a list: the element, its key and DOM node, and the
-- item's own state.
record Item (A K : Set) (M : A → Set) : Set where
  constructor item
  field
    datum : A
    entry : Entry K
    held : M datum

-- The table of a list: the list its reader gave last, the cells that
-- reader read, and the mounted items in order.
record Table (Γ : Ctx) (p : Availability) (A K : Set) (M : A → Set) : Set where
  constructor table
  field
    list : Avail p (List A)
    seen : Mask Γ
    members : List (Item A K M)

-- A template mounted over the cells: the values and reads of its graph,
-- and the tables of its lists.
record Mounted (Δ : Ctx) (T : Set) : Set where
  constructor mounted
  field
    cached : Env Δ
    recorded : Reads Δ
    inner : T

-- The items' output in order, joined as `ui.ssr.items` joins them.
fill-items : ∀ {q} {A K : Set} {M : A → Set} → (∀ x → M x → Avail q (List Node)) →
  List (Item A K M) → Avail q (List Node)
fill-items {ready} out [] = []
fill-items {mayWait} out [] = value []
fill-items {ready} out (item x _ m ∷ is) = out x m ++ fill-items out is
fill-items {mayWait} out (item x _ m ∷ is) =
  map-status concatenate (pair-status (out x m) (fill-items out is))

------------------------------------------------------------------------
-- Decisions of equality for the holes

name-eq : DecEq ErrorName
name-eq rejected rejected = yes refl
name-eq rejected network = no (λ ())
name-eq rejected remote = no (λ ())
name-eq network rejected = no (λ ())
name-eq network network = yes refl
name-eq network remote = no (λ ())
name-eq remote rejected = no (λ ())
name-eq remote network = no (λ ())
name-eq remote remote = yes refl

fault-eq : DecEq Fault
fault-eq (fault n m) (fault n′ m′) = both-eq (name-eq n n′) (m ≟ˢ m′)
  where
  both-eq : Dec (n ≡ n′) → Dec (m ≡ m′) → Dec (fault n m ≡ fault n′ m′)
  both-eq (yes refl) (yes refl) = yes refl
  both-eq (yes _) (no ne) = no (λ eq → ne (cong Fault.message eq))
  both-eq (no ne) _ = no (λ eq → ne (cong Fault.name eq))

status-eq : ∀ {X} → DecEq X → DecEq (Status X)
status-eq eq waiting waiting = yes refl
status-eq eq waiting (value _) = no (λ ())
status-eq eq waiting (failed _) = no (λ ())
status-eq eq (value _) waiting = no (λ ())
status-eq eq (value x) (value y) = map′ (cong value) (cong (unwrap x)) (eq x y)
  where
  unwrap : ∀ {X} → X → Status X → X
  unwrap d (value z) = z
  unwrap d _ = d
status-eq eq (value _) (failed _) = no (λ ())
status-eq eq (failed _) waiting = no (λ ())
status-eq eq (failed _) (value _) = no (λ ())
status-eq eq (failed e) (failed e′) = map′ (cong failed) (cong (cause e)) (fault-eq e e′)
  where
  cause : ∀ {X} → Fault → Status X → Fault
  cause d (failed z) = z
  cause d _ = d

avail-eq : ∀ p {X} → DecEq X → DecEq (Avail p X)
avail-eq ready eq = eq
avail-eq mayWait eq = status-eq eq

bool-eq : DecEq Bool
bool-eq true true = yes refl
bool-eq true false = no (λ ())
bool-eq false true = no (λ ())
bool-eq false false = yes refl

list-eq : ∀ {A : Set} → DecEq A → DecEq (List A)
list-eq eq [] [] = yes refl
list-eq eq [] (_ ∷ _) = no (λ ())
list-eq eq (_ ∷ _) [] = no (λ ())
list-eq eq (x ∷ xs) (y ∷ ys) = both-eq (eq x y) (list-eq eq xs ys)
  where
  both-eq : ∀ {A : Set} {x y : A} {xs ys} → Dec (x ≡ y) → Dec (xs ≡ ys) →
    Dec (_≡_ {A = List A} (x ∷ xs) (y ∷ ys))
  both-eq (yes refl) (yes refl) = yes refl
  both-eq (yes _) (no ne) = no (λ { refl → ne refl })
  both-eq (no ne) _ = no (λ { refl → ne refl })

maybe-eq : DecEq (Maybe String)
maybe-eq nothing nothing = yes refl
maybe-eq nothing (just _) = no (λ ())
maybe-eq (just _) nothing = no (λ ())
maybe-eq (just s) (just t) = map′ (cong just) (cong (unwrap s)) (s ≟ˢ t)
  where
  unwrap : String → Maybe String → String
  unwrap d nothing = d
  unwrap _ (just z) = z

------------------------------------------------------------------------
-- Compilation

module _ {Γ : Ctx} where

  compile : ∀ {p} {@0 ε k} → View (Ref Γ) p ε k → Template Γ p
  compile-props : ∀ {p} {@0 ε} {t} → Props (Ref Γ) p ε t → Attributes Γ p
  compile-children : ∀ {p} {@0 ε k} → Children (Ref Γ) p ε k → Templates Γ p

  compile (text s) = static (text-node s)
  compile {p} (show s) = bind-text (bind (avail-eq p _≟ˢ_) (signal-reader s))
  compile (element t ps _ cs) =
    tag (tag-name t) (compile-props ps) (compile-children cs)
  compile (void t ps _) = void-tag (tag-name t) (compile-props ps)
  compile (switch {p} c a b) =
    branch (bind (avail-eq p bool-eq) (signal-reader c)) (compile a) (compile b)
  -- A plain list keys its elements by position, a keyed list by its key.
  compile (each s f) = listing (λ i _ → i) _≟ℕ_ (signal-reader s) (λ x → compile (f x))
  compile (suspense f c) = boundary (compile f) (compile c)
  compile (catch _ c) = compile c
  compile (island c) = static (render-setup c)
  compile {p} (nested c) = region (bind (avail-eq p _≟ⁿˢ_) (draw-setup c))
  compile (for eq key s f) =
    listing (λ _ x → key x) eq (signal-reader s) (λ x → compile (f x))

  compile-props [] = []
  compile-props (_∷_ {p} (attr k s) ps) =
    bind-attribute (attr-name k)
      (bind (avail-eq p maybe-eq)
        (signal-reader s >>=ʳ λ x → give (map-avail p (encode k) x)))
      (compile-props ps)

  compile-children [] = []
  compile-children (v ∷ cs) = compile v ∷ compile-children cs

------------------------------------------------------------------------
-- The holes of a template, newest first on top of a context

  holes : ∀ {p} → Template Γ p → Ctx → Ctx
  holes-attributes : ∀ {p} → Attributes Γ p → Ctx → Ctx
  holes-list : ∀ {p} → Templates Γ p → Ctx → Ctx

  holes (static _) Δ = Δ
  holes (bind-text {p} _) Δ = Avail p String ∷ Δ
  holes (tag _ as ts) Δ = holes-list ts (holes-attributes as Δ)
  holes (void-tag _ as) Δ = holes-attributes as Δ
  holes (branch {p} _ a b) Δ = holes b (holes a (Avail p Bool ∷ Δ))
  holes (region {p} _) Δ = Avail p (List Node) ∷ Δ
  holes (boundary f c) Δ = holes c (holes f Δ)
  holes (listing _ _ _ _) Δ = Δ

  holes-attributes [] Δ = Δ
  holes-attributes (bind-attribute {p} _ _ as) Δ =
    holes-attributes as (Avail p (Maybe String) ∷ Δ)

  holes-list [] Δ = Δ
  holes-list (t ∷ ts) Δ = holes-list ts (holes t Δ)

  -- The values of the holes at the cells `e`, on top of `vs`.
  fill-env : ∀ {p Δ} (t : Template Γ p) → Env Γ → Env Δ → Env (holes t Δ)
  fill-env-attributes : ∀ {p Δ} (as : Attributes Γ p) → Env Γ → Env Δ →
    Env (holes-attributes as Δ)
  fill-env-list : ∀ {p Δ} (ts : Templates Γ p) → Env Γ → Env Δ →
    Env (holes-list ts Δ)

  fill-env (static _) e vs = vs
  fill-env (bind-text b) e vs = at b e , vs
  fill-env (tag _ as ts) e vs = fill-env-list ts e (fill-env-attributes as e vs)
  fill-env (void-tag _ as) e vs = fill-env-attributes as e vs
  fill-env (branch c a b) e vs = fill-env b e (fill-env a e (at c e , vs))
  fill-env (region b) e vs = at b e , vs
  fill-env (boundary f c) e vs = fill-env c e (fill-env f e vs)
  fill-env (listing _ _ _ _) e vs = vs

  fill-env-attributes [] e vs = vs
  fill-env-attributes (bind-attribute _ b as) e vs =
    fill-env-attributes as e (at b e , vs)

  fill-env-list [] e vs = vs
  fill-env-list (t ∷ ts) e vs = fill-env-list ts e (fill-env t e vs)

  -- The context below a template's holes.
  rest : ∀ {p Δ} (t : Template Γ p) → Env (holes t Δ) → Env Δ
  rest-attributes : ∀ {p Δ} (as : Attributes Γ p) → Env (holes-attributes as Δ) →
    Env Δ
  rest-list : ∀ {p Δ} (ts : Templates Γ p) → Env (holes-list ts Δ) → Env Δ

  rest (static _) vs = vs
  rest (bind-text _) (_ , vs) = vs
  rest (tag _ as ts) vs = rest-attributes as (rest-list ts vs)
  rest (void-tag _ as) vs = rest-attributes as vs
  rest (branch _ a b) vs = pop (rest a (rest b vs))
  rest (region _) (_ , vs) = vs
  rest (boundary f c) vs = rest f (rest c vs)
  rest (listing _ _ _ _) vs = vs

  rest-attributes [] vs = vs
  rest-attributes (bind-attribute _ _ as) vs = pop (rest-attributes as vs)

  rest-list [] vs = vs
  rest-list (t ∷ ts) vs = rest t (rest-list ts vs)

------------------------------------------------------------------------
-- The tables of a template's lists

  -- One table per list, each item holding its own mounted template.
  Tables : ∀ {p} → Template Γ p → Set
  Tables-list : ∀ {p} → Templates Γ p → Set

  Tables (static _) = ⊤
  Tables (bind-text _) = ⊤
  Tables (tag _ _ ts) = Tables-list ts
  Tables (void-tag _ _) = ⊤
  Tables (branch _ a b) = Tables a × Tables b
  Tables (region _) = ⊤
  Tables (boundary f c) = Tables f × Tables c
  Tables (listing {p} {A = A} {K} _ _ _ g) =
    Table Γ p A K (λ x → Mounted (holes (g x) Γ) (Tables (g x)))

  Tables-list [] = ⊤
  Tables-list (t ∷ ts) = Tables t × Tables-list ts

------------------------------------------------------------------------
-- The output of a template, read from its holes

  -- A list shows its items' templates filled from their own holes.
  fill : ∀ {p Δ} (t : Template Γ p) → Tables t → Env (holes t Δ) → Avail p (List Node)
  fill-attributes : ∀ {p Δ} (as : Attributes Γ p) → Env (holes-attributes as Δ) →
    Avail p (List Attribute)
  fill-list : ∀ {p Δ} (ts : Templates Γ p) → Tables-list ts → Env (holes-list ts Δ) →
    Avail p (List Node)
  -- The two branches of a switch, read from the holes above its condition.
  fill-branch : ∀ {q r Δ} (a : Template Γ q) (b : Template Γ r) → Tables a → Tables b →
    Env (holes b (holes a Δ)) → Bool → Avail (q ⊔ r) (List Node)
  fill-pick : ∀ {q r Δ} (a : Template Γ q) (b : Template Γ r) → Tables a → Tables b →
    Env (holes b (holes a Δ)) → Status Bool → Avail (q ⊔ r) (List Node)
  condition : ∀ {p q r Δ} (a : Template Γ q) (b : Template Γ r) →
    Env (holes b (holes a (Avail p Bool ∷ Δ))) → Avail p Bool
  fill-settle : Status (List Node) → List Node → List Node

  fill (static ns) _ _ = ns
  fill (bind-text {p} _) _ (x , _) = map-avail p text-node x
  fill (tag {p} {q} n as ts) tb vs =
    map-avail (p ⊔ q) (element-node n)
      (both p q (fill-attributes as (rest-list ts vs)) (fill-list ts tb vs))
  fill (void-tag {p} n as) _ vs = map-avail p (void-node n) (fill-attributes as vs)
  fill (branch {p} {q} {r} _ a b) tb vs =
    map-avail (p ⊔ (q ⊔ r)) second
      (both p (q ⊔ r) (condition a b vs)
        (fill-pick a b (fst tb) (snd tb) vs (status p (condition a b vs))))
  fill (region _) _ (x , _) = x
  fill (boundary f c) tb vs = fill-settle (fill c (snd tb) vs) (fill f (fst tb) (rest c vs))
  fill (listing {p} {q} _ _ _ g) tb _ =
    map-avail (p ⊔ q) second
      (both p q (Table.list tb)
        (fill-items (λ x m → fill (g x) (Mounted.inner m) (Mounted.cached m)) (Table.members tb)))

  fill-attributes [] _ = []
  fill-attributes (bind-attribute {p} {q} n _ as) vs =
    map-avail (p ⊔ q) (attribute n)
      (both p q (top (rest-attributes as vs)) (fill-attributes as vs))

  fill-list [] _ _ = []
  fill-list (_∷_ {p} {q} t ts) tb vs =
    map-avail (p ⊔ q) concatenate
      (both p q (fill t (fst tb) (rest-list ts vs)) (fill-list ts (snd tb) vs))

  fill-branch {q} {r} a b ta tb vs true = widen-left q r (fill a ta (rest b vs))
  fill-branch {q} {r} a b ta tb vs false = widen-right q r (fill b tb vs)

  fill-pick a b ta tb vs (value β) = fill-branch a b ta tb vs β
  fill-pick a b ta tb vs waiting = fill-branch a b ta tb vs true
  fill-pick a b ta tb vs (failed _) = fill-branch a b ta tb vs true

  condition a b vs = top (rest a (rest b vs))

  fill-settle (value ns) _ = ns
  fill-settle waiting fallback = fallback
  fill-settle (failed _) fallback = fallback

------------------------------------------------------------------------
-- Holes filled from the cells

  rest-fill : ∀ {p Δ} (t : Template Γ p) (e : Env Γ) (vs : Env Δ) →
    rest t (fill-env t e vs) ≡ vs
  rest-fill-attributes : ∀ {p Δ} (as : Attributes Γ p) (e : Env Γ) (vs : Env Δ) →
    rest-attributes as (fill-env-attributes as e vs) ≡ vs
  rest-fill-list : ∀ {p Δ} (ts : Templates Γ p) (e : Env Γ) (vs : Env Δ) →
    rest-list ts (fill-env-list ts e vs) ≡ vs

  rest-fill (static _) e vs = refl
  rest-fill (bind-text _) e vs = refl
  rest-fill (tag _ as ts) e vs =
    trans (cong (rest-attributes as) (rest-fill-list ts e (fill-env-attributes as e vs)))
      (rest-fill-attributes as e vs)
  rest-fill (void-tag _ as) e vs = rest-fill-attributes as e vs
  rest-fill (branch c a b) e vs =
    cong pop
      (trans (cong (rest a) (rest-fill b e (fill-env a e (at c e , vs))))
        (rest-fill a e (at c e , vs)))
  rest-fill (region _) e vs = refl
  rest-fill (boundary f c) e vs =
    trans (cong (rest f) (rest-fill c e (fill-env f e vs))) (rest-fill f e vs)
  rest-fill (listing _ _ _ _) e vs = refl

  rest-fill-attributes [] e vs = refl
  rest-fill-attributes (bind-attribute _ b as) e vs =
    cong pop (rest-fill-attributes as e (at b e , vs))

  rest-fill-list [] e vs = refl
  rest-fill-list (t ∷ ts) e vs =
    trans (cong (rest t) (rest-fill-list ts e (fill-env t e vs))) (rest-fill t e vs)

  -- The hole of an attribute holds its encoded value.
  head-fill : ∀ {p Δ} (as : Attributes Γ p) {X : Set} (x : X) (e : Env Γ)
    (vs : Env Δ) → rest-attributes as (fill-env-attributes as e (x , vs)) ≡ (x , vs)
  head-fill as x e vs = rest-fill-attributes as e (x , vs)

  -- An attribute list compiles to holes that hold its encoded values.
  compiled-props : ∀ {p} {@0 ε} {t} {Δ} (ps : Props (Ref Γ) p ε t) (e : Env Γ)
    (vs : Env Δ) →
    fill-attributes (compile-props ps) (fill-env-attributes (compile-props ps) e vs) ≡
      props (props-at e ps)

  compiled-props [] e vs = refl
  compiled-props (_∷_ {p} {q} (attr k s) ps) e vs =
    cong (map-avail (p ⊔ q) (attribute (attr-name k)))
      (cong₂ (both p q)
        (trans (cong top (head-fill (compile-props ps) X e vs))
          (trans (then (signal-reader s) (map-avail p (encode k)) e)
            (cong (map-avail p (encode k)) (signal-read s e))))
        (compiled-props ps e (X , vs)))
    where
    X = result (signal-reader s >>=ʳ λ x → give (map-avail p (encode k) x)) e
