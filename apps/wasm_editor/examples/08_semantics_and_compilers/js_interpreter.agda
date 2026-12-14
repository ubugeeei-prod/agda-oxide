module js_interpreter where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _==_; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.Char.Properties using (primCharToNatInjective)
open import Agda.Builtin.String using (String; primStringToList; primStringAppend)
open import Agda.Builtin.String.Properties using (primStringToListInjective)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- An interpreter for a subset of JavaScript with objects and closures.
--
-- The language has numbers (naturals here, with subtraction truncated at
-- zero), strings, booleans, `undefined`, object literals allocated on a
-- heap, property reads and writes, `const` bindings, anonymous functions
-- that capture their defining environment, calls, the conditional
-- operator, `+`, `-`, `<`, `===`, and the comma operator. A missing
-- property reads as `undefined`; reading or writing a property of a
-- non-object, and calling a non-function, are TypeErrors; an unbound name
-- is a ReferenceError. Objects have no prototypes, and functions are never
-- `===` to anything, which is a simplification of JavaScript's identity.
-- Recursion goes through the heap, as `o.f = function …` does in
-- JavaScript, so the interpreter takes fuel and may answer "timeout".
--
-- Proved: more fuel never changes an answer that was found; the heap never
-- shrinks, so an address stays allocated; writing a property and reading
-- it back gives the written value, and leaves every other property alone.
-- Computed only: the example programs at the end.

infixr 4 _,_
infixr 5 _++_
infixl 1 _>>=_

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

------------------------------------------------------------------------
-- Names

Name : Set
Name = String

eqChars : List Char → List Char → Bool
eqChars []       []       = true
eqChars (c ∷ cs) (d ∷ ds) with primCharToNat c == primCharToNat d
... | true  = eqChars cs ds
... | false = false
eqChars _        _        = false

_≟_ : Name → Name → Bool
a ≟ b = eqChars (primStringToList a) (primStringToList b)

------------------------------------------------------------------------
-- Syntax, values and the heap

data Expr : Set where
  num   : Nat → Expr
  str   : String → Expr
  bool  : Bool → Expr
  undef : Expr
  var   : Name → Expr
  plus minus less same : Expr → Expr → Expr      -- + - < ===
  cond  : Expr → Expr → Expr → Expr              -- c ? t : e
  const : Name → Expr → Expr → Expr              -- const x = e; body
  fun   : Name → Expr → Expr                     -- function (x) { return e }
  call  : Expr → Expr → Expr
  obj   : List (Name × Expr) → Expr              -- { k: e, … }
  get   : Expr → Name → Expr                     -- e.k
  set   : Expr → Name → Expr → Expr              -- e.k = e′
  comma : Expr → Expr → Expr                     -- e, e′

data Value : Set
Env : Set

data Value where
  num   : Nat → Value
  str   : String → Value
  bool  : Bool → Value
  undef : Value
  ref   : Nat → Value                            -- a heap address
  clo   : Name → Expr → List (Name × Value) → Value

Env = List (Name × Value)

Obj : Set
Obj = List (Name × Value)

Heap : Set
Heap = List Obj

data Error : Set where
  reference : Name → Error
  type      : Error

data Result (A : Set) : Set where
  ok      : A → Heap → Result A
  err     : Error → Result A
  timeout : Result A

_>>=_ : ∀ {A B} → Result A → (A → Heap → Result B) → Result B
ok x h  >>= k = k x h
err e   >>= k = err e
timeout >>= k = timeout

length : ∀ {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- Properties.
getF : Name → Obj → Value
getF k []             = undef
getF k ((k′ , v) ∷ o) with k ≟ k′
... | true  = v
... | false = getF k o

setF : Name → Value → Obj → Obj
setF k v []             = (k , v) ∷ []
setF k v ((k′ , w) ∷ o) with k ≟ k′
... | true  = (k′ , v) ∷ o
... | false = (k′ , w) ∷ setF k v o

-- The heap.
lookupH : Heap → Nat → Maybe Obj
lookupH []      _       = nothing
lookupH (o ∷ h) zero    = just o
lookupH (o ∷ h) (suc a) = lookupH h a

updateH : Heap → Nat → Obj → Heap
updateH []      _       o′ = []
updateH (o ∷ h) zero    o′ = o′ ∷ h
updateH (o ∷ h) (suc a) o′ = o ∷ updateH h a o′

lookupE : Name → Env → Maybe Value
lookupE x []             = nothing
lookupE x ((y , v) ∷ ρ) with x ≟ y
... | true  = just v
... | false = lookupE x ρ

------------------------------------------------------------------------
-- Primitive operations

truthy : Value → Bool
truthy (num zero)    = false
truthy (num (suc _)) = true
truthy (str s)       = not-empty (primStringToList s)
  where
  not-empty : List Char → Bool
  not-empty []      = false
  not-empty (_ ∷ _) = true
truthy (bool b)      = b
truthy undef         = false
truthy (ref _)       = true
truthy (clo _ _ _)   = true

strictEq : Value → Value → Bool
strictEq (num m)  (num n)  = m == n
strictEq (str a)  (str b)  = a ≟ b
strictEq (bool a) (bool b) = eqB a b
  where
  eqB : Bool → Bool → Bool
  eqB true  b = b
  eqB false true  = false
  eqB false false = true
strictEq undef    undef    = true
strictEq (ref a)  (ref b)  = a == b
strictEq _        _        = false

addV : Value → Value → Heap → Result Value
addV (num m) (num n) h = ok (num (m + n)) h
addV (str a) (str b) h = ok (str (primStringAppend a b)) h
addV _       _       h = err type

subV : Value → Value → Heap → Result Value
subV (num m) (num n) h = ok (num (m - n)) h
subV _       _       h = err type

lessV : Value → Value → Heap → Result Value
lessV (num m) (num n) h = ok (bool (m < n)) h
lessV _       _       h = err type

getV : Value → Name → Heap → Result Value
getV (ref a) k h with lookupH h a
... | just o  = ok (getF k o) h
... | nothing = err type
getV _       k h = err type

setV : Value → Name → Value → Heap → Result Value
setV (ref a) k v h with lookupH h a
... | just o  = ok v (updateH h a (setF k v o))
... | nothing = err type
setV _       k v h = err type

alloc : Obj → Heap → Result Value
alloc o h = ok (ref (length h)) (h ++ (o ∷ []))

choose : ∀ {A : Set} → Bool → (Heap → A) → (Heap → A) → Heap → A
choose true  f g h = f h
choose false f g h = g h

------------------------------------------------------------------------
-- The interpreter. Each nested evaluation costs one unit of fuel.

eval   : Nat → Env → Expr → Heap → Result Value
fields : Nat → Env → List (Name × Expr) → Obj → Heap → Result Obj
apply  : Nat → Value → Value → Heap → Result Value

eval zero    ρ e h = timeout
eval (suc n) ρ (num k)  h = ok (num k) h
eval (suc n) ρ (str s)  h = ok (str s) h
eval (suc n) ρ (bool b) h = ok (bool b) h
eval (suc n) ρ undef    h = ok undef h
eval (suc n) ρ (var x)  h with lookupE x ρ
... | just v  = ok v h
... | nothing = err (reference x)
eval (suc n) ρ (plus a b)  h = eval n ρ a h >>= λ x h₁ → eval n ρ b h₁ >>= λ y h₂ → addV x y h₂
eval (suc n) ρ (minus a b) h = eval n ρ a h >>= λ x h₁ → eval n ρ b h₁ >>= λ y h₂ → subV x y h₂
eval (suc n) ρ (less a b)  h = eval n ρ a h >>= λ x h₁ → eval n ρ b h₁ >>= λ y h₂ → lessV x y h₂
eval (suc n) ρ (same a b)  h = eval n ρ a h >>= λ x h₁ → eval n ρ b h₁ >>= λ y h₂ → ok (bool (strictEq x y)) h₂
eval (suc n) ρ (cond c t e) h = eval n ρ c h >>= λ v h₁ → choose (truthy v) (eval n ρ t) (eval n ρ e) h₁
eval (suc n) ρ (const x e b) h = eval n ρ e h >>= λ v h₁ → eval n ((x , v) ∷ ρ) b h₁
eval (suc n) ρ (fun x b)  h = ok (clo x b ρ) h
eval (suc n) ρ (call f a) h = eval n ρ f h >>= λ g h₁ → eval n ρ a h₁ >>= λ v h₂ → apply n g v h₂
eval (suc n) ρ (obj fs)   h = fields n ρ fs [] h >>= alloc
eval (suc n) ρ (get e k)  h = eval n ρ e h >>= λ v h₁ → getV v k h₁
eval (suc n) ρ (set e k a) h = eval n ρ e h >>= λ v h₁ → eval n ρ a h₁ >>= λ w h₂ → setV v k w h₂
eval (suc n) ρ (comma a b) h = eval n ρ a h >>= λ _ h₁ → eval n ρ b h₁

-- Object literals are evaluated left to right; a later key overrides.
fields n ρ []             o h = ok o h
fields n ρ ((k , e) ∷ fs) o h = eval n ρ e h >>= λ v h₁ → fields n ρ fs (setF k v o) h₁

apply n (clo x b ρ) v h = eval n ((x , v) ∷ ρ) b h
apply n _           v h = err type

------------------------------------------------------------------------
-- More fuel never changes an answer.

data _⊑_ {A : Set} : Result A → Result A → Set where
  unknown : ∀ {r} → timeout ⊑ r
  known   : ∀ {r} → r ⊑ r

infix 4 _⊑_

bind-mono : ∀ {A B} {r r′ : Result A} {k k′ : A → Heap → Result B} →
  r ⊑ r′ → (∀ x h → k x h ⊑ k′ x h) → (r >>= k) ⊑ (r′ >>= k′)
bind-mono {r = .timeout} unknown f = unknown
bind-mono {r = ok x h}   known   f = f x h
bind-mono {r = err e}    known   f = known
bind-mono {r = timeout}  known   f = unknown

choose-mono : ∀ {A} b {f f′ g g′ : Heap → Result A} h →
  f h ⊑ f′ h → g h ⊑ g′ h → choose b f g h ⊑ choose b f′ g′ h
choose-mono true  h p q = p
choose-mono false h p q = q

mono   : ∀ n ρ e h → eval n ρ e h ⊑ eval (suc n) ρ e h
monoF  : ∀ n ρ fs o h → fields n ρ fs o h ⊑ fields (suc n) ρ fs o h
monoA  : ∀ n f v h → apply n f v h ⊑ apply (suc n) f v h

mono zero ρ e h = unknown
mono (suc n) ρ (num k)  h = known
mono (suc n) ρ (str s)  h = known
mono (suc n) ρ (bool b) h = known
mono (suc n) ρ undef    h = known
mono (suc n) ρ (var x)  h with lookupE x ρ
... | just v  = known
... | nothing = known
mono (suc n) ρ (plus a b) h =
  bind-mono (mono n ρ a h) λ x h₁ → bind-mono (mono n ρ b h₁) λ y h₂ → known
mono (suc n) ρ (minus a b) h =
  bind-mono (mono n ρ a h) λ x h₁ → bind-mono (mono n ρ b h₁) λ y h₂ → known
mono (suc n) ρ (less a b) h =
  bind-mono (mono n ρ a h) λ x h₁ → bind-mono (mono n ρ b h₁) λ y h₂ → known
mono (suc n) ρ (same a b) h =
  bind-mono (mono n ρ a h) λ x h₁ → bind-mono (mono n ρ b h₁) λ y h₂ → known
mono (suc n) ρ (cond c t e) h =
  bind-mono (mono n ρ c h) λ v h₁ → choose-mono (truthy v) h₁ (mono n ρ t h₁) (mono n ρ e h₁)
mono (suc n) ρ (const x e b) h =
  bind-mono (mono n ρ e h) λ v h₁ → mono n ((x , v) ∷ ρ) b h₁
mono (suc n) ρ (fun x b) h = known
mono (suc n) ρ (call f a) h =
  bind-mono (mono n ρ f h) λ g h₁ → bind-mono (mono n ρ a h₁) λ v h₂ → monoA n g v h₂
mono (suc n) ρ (obj fs) h = bind-mono (monoF n ρ fs [] h) λ o h₁ → known
mono (suc n) ρ (get e k) h = bind-mono (mono n ρ e h) λ v h₁ → known
mono (suc n) ρ (set e k a) h =
  bind-mono (mono n ρ e h) λ v h₁ → bind-mono (mono n ρ a h₁) λ w h₂ → known
mono (suc n) ρ (comma a b) h = bind-mono (mono n ρ a h) λ _ h₁ → mono n ρ b h₁

monoF n ρ []             o h = known
monoF n ρ ((k , e) ∷ fs) o h = bind-mono (mono n ρ e h) λ v h₁ → monoF n ρ fs (setF k v o) h₁

monoA n (clo x b ρ) v h = mono n ((x , v) ∷ ρ) b h
monoA n (num _)     v h = known
monoA n (str _)     v h = known
monoA n (bool _)    v h = known
monoA n undef       v h = known
monoA n (ref _)     v h = known

data ⊥ : Set where

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

settle : ∀ {A} {r r′ : Result A} → r ⊑ r′ → (r ≡ timeout → ⊥) → r′ ≡ r
settle unknown nt with nt refl
... | ()
settle known   nt = refl

-- Once the interpreter answers, any larger fuel gives the same answer.
-- A timeout is the only answer that more fuel can change.
stable : ∀ k n ρ e h → (eval n ρ e h ≡ timeout → ⊥) → eval (k + n) ρ e h ≡ eval n ρ e h
stable zero    n ρ e h nt = refl
stable (suc k) n ρ e h nt =
  trans (settle (mono (k + n) ρ e h) (λ t → nt (trans (sym (stable k n ρ e h nt)) t)))
        (stable k n ρ e h nt)

------------------------------------------------------------------------
-- The heap never shrinks.

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

infix 4 _≤_

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     q       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

-- A result grows a heap when a successful run ends on a heap at least
-- as long.
data Grows {A : Set} (h : Heap) : Result A → Set where
  ok      : ∀ {x h′} → length h ≤ length h′ → Grows h (ok x h′)
  err     : ∀ {e} → Grows h (err e)
  timeout : Grows h timeout

weaken : ∀ {A} {h h′} {r : Result A} → length h ≤ length h′ → Grows h′ r → Grows h r
weaken p (ok q)  = ok (≤-trans p q)
weaken p err     = err
weaken p timeout = timeout

bind-grows : ∀ {A B} {h} {r : Result A} {k : A → Heap → Result B} →
  Grows h r → (∀ x h′ → Grows h′ (k x h′)) → Grows h (r >>= k)
bind-grows {r = ok x h′} (ok p) f = weaken p (f x h′)
bind-grows err     f = err
bind-grows timeout f = timeout

length-updateH : ∀ h a o → length (updateH h a o) ≡ length h
length-updateH []      a       o = refl
length-updateH (x ∷ h) zero    o = refl
length-updateH (x ∷ h) (suc a) o = cong suc (length-updateH h a o)

length-snoc : ∀ (h : Heap) o → length h ≤ length (h ++ (o ∷ []))
length-snoc []      o = z≤n
length-snoc (x ∷ h) o = s≤s (length-snoc h o)

stays : ∀ {A} {h} {x : A} → Grows h (ok x h)
stays = ok ≤-refl

addV-grows : ∀ x y h → Grows h (addV x y h)
addV-grows (num m) (num n) h = stays
addV-grows (num m) (str b) h = err
addV-grows (num m) (bool b) h = err
addV-grows (num m) undef h = err
addV-grows (num m) (ref _) h = err
addV-grows (num m) (clo _ _ _) h = err
addV-grows (str a) (str b) h = stays
addV-grows (str a) (num _) h = err
addV-grows (str a) (bool _) h = err
addV-grows (str a) undef h = err
addV-grows (str a) (ref _) h = err
addV-grows (str a) (clo _ _ _) h = err
addV-grows (bool _) y h = err
addV-grows undef y h = err
addV-grows (ref _) y h = err
addV-grows (clo _ _ _) y h = err

subV-grows : ∀ x y h → Grows h (subV x y h)
subV-grows (num m) (num n) h = stays
subV-grows (num m) (str b) h = err
subV-grows (num m) (bool b) h = err
subV-grows (num m) undef h = err
subV-grows (num m) (ref _) h = err
subV-grows (num m) (clo _ _ _) h = err
subV-grows (str _) y h = err
subV-grows (bool _) y h = err
subV-grows undef y h = err
subV-grows (ref _) y h = err
subV-grows (clo _ _ _) y h = err

lessV-grows : ∀ x y h → Grows h (lessV x y h)
lessV-grows (num m) (num n) h = stays
lessV-grows (num m) (str b) h = err
lessV-grows (num m) (bool b) h = err
lessV-grows (num m) undef h = err
lessV-grows (num m) (ref _) h = err
lessV-grows (num m) (clo _ _ _) h = err
lessV-grows (str _) y h = err
lessV-grows (bool _) y h = err
lessV-grows undef y h = err
lessV-grows (ref _) y h = err
lessV-grows (clo _ _ _) y h = err

getV-grows : ∀ v k h → Grows h (getV v k h)
getV-grows (ref a) k h with lookupH h a
... | just o  = stays
... | nothing = err
getV-grows (num _)     k h = err
getV-grows (str _)     k h = err
getV-grows (bool _)    k h = err
getV-grows undef       k h = err
getV-grows (clo _ _ _) k h = err

setV-grows : ∀ v k w h → Grows h (setV v k w h)
setV-grows (ref a) k w h with lookupH h a
... | just o  = ok (subst′ (length-updateH h a (setF k w o)))
  where
  subst′ : ∀ {m} → m ≡ length h → length h ≤ m
  subst′ refl = ≤-refl
... | nothing = err
setV-grows (num _)     k w h = err
setV-grows (str _)     k w h = err
setV-grows (bool _)    k w h = err
setV-grows undef       k w h = err
setV-grows (clo _ _ _) k w h = err

choose-grows : ∀ {A} b {f g : Heap → Result A} h → Grows h (f h) → Grows h (g h) → Grows h (choose b f g h)
choose-grows true  h p q = p
choose-grows false h p q = q

grows  : ∀ n ρ e h → Grows h (eval n ρ e h)
growsF : ∀ n ρ fs o h → Grows h (fields n ρ fs o h)
growsA : ∀ n f v h → Grows h (apply n f v h)

grows zero ρ e h = timeout
grows (suc n) ρ (num k)  h = stays
grows (suc n) ρ (str s)  h = stays
grows (suc n) ρ (bool b) h = stays
grows (suc n) ρ undef    h = stays
grows (suc n) ρ (var x)  h with lookupE x ρ
... | just v  = stays
... | nothing = err
grows (suc n) ρ (plus a b) h =
  bind-grows (grows n ρ a h) λ x h₁ → bind-grows (grows n ρ b h₁) λ y h₂ → addV-grows x y h₂
grows (suc n) ρ (minus a b) h =
  bind-grows (grows n ρ a h) λ x h₁ → bind-grows (grows n ρ b h₁) λ y h₂ → subV-grows x y h₂
grows (suc n) ρ (less a b) h =
  bind-grows (grows n ρ a h) λ x h₁ → bind-grows (grows n ρ b h₁) λ y h₂ → lessV-grows x y h₂
grows (suc n) ρ (same a b) h =
  bind-grows (grows n ρ a h) λ x h₁ → bind-grows (grows n ρ b h₁) λ y h₂ → stays
grows (suc n) ρ (cond c t e) h =
  bind-grows (grows n ρ c h) λ v h₁ → choose-grows (truthy v) h₁ (grows n ρ t h₁) (grows n ρ e h₁)
grows (suc n) ρ (const x e b) h =
  bind-grows (grows n ρ e h) λ v h₁ → grows n ((x , v) ∷ ρ) b h₁
grows (suc n) ρ (fun x b) h = stays
grows (suc n) ρ (call f a) h =
  bind-grows (grows n ρ f h) λ g h₁ → bind-grows (grows n ρ a h₁) λ v h₂ → growsA n g v h₂
grows (suc n) ρ (obj fs) h = bind-grows (growsF n ρ fs [] h) λ o h₁ → ok (length-snoc h₁ o)
grows (suc n) ρ (get e k) h = bind-grows (grows n ρ e h) λ v h₁ → getV-grows v k h₁
grows (suc n) ρ (set e k a) h =
  bind-grows (grows n ρ e h) λ v h₁ → bind-grows (grows n ρ a h₁) λ w h₂ → setV-grows v k w h₂
grows (suc n) ρ (comma a b) h = bind-grows (grows n ρ a h) λ _ h₁ → grows n ρ b h₁

growsF n ρ []             o h = stays
growsF n ρ ((k , e) ∷ fs) o h = bind-grows (grows n ρ e h) λ v h₁ → growsF n ρ fs (setF k v o) h₁

growsA n (clo x b ρ) v h = grows n ((x , v) ∷ ρ) b h
growsA n (num _)     v h = err
growsA n (str _)     v h = err
growsA n (bool _)    v h = err
growsA n undef       v h = err
growsA n (ref _)     v h = err

data IsJust {A : Set} : Maybe A → Set where
  found : ∀ x → IsJust (just x)

allocated : ∀ (h : Heap) a → suc a ≤ length h → IsJust (lookupH h a)
allocated (o ∷ h) zero    p       = found o
allocated (o ∷ h) (suc a) (s≤s p) = allocated h a p

grown : ∀ {A} {h h′} {x : A} {r} → Grows h r → r ≡ ok x h′ → length h ≤ length h′
grown (ok p) refl = p

-- An address allocated before a run is still allocated after it.
still-allocated : ∀ n ρ e h {v h′} a → eval n ρ e h ≡ ok v h′ → suc a ≤ length h →
  IsJust (lookupH h′ a)
still-allocated n ρ e h a eq p = allocated _ a (≤-trans p (grown (grows n ρ e h) eq))

------------------------------------------------------------------------
-- Writing and reading properties

==-refl : ∀ n → (n == n) ≡ true
==-refl zero    = refl
==-refl (suc n) = ==-refl n

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero    zero    e = refl
==-sound (suc m) (suc n) e = cong suc (==-sound m n e)
==-sound zero    (suc n) ()
==-sound (suc m) zero    ()

eqChars-refl : ∀ cs → eqChars cs cs ≡ true
eqChars-refl []       = refl
eqChars-refl (c ∷ cs) rewrite ==-refl (primCharToNat c) = eqChars-refl cs

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x x′ y y′} → x ≡ x′ → y ≡ y′ → f x y ≡ f x′ y′
cong₂ f refl refl = refl

eqChars-sound : ∀ cs ds → eqChars cs ds ≡ true → cs ≡ ds
eqChars-sound []       []       e = refl
eqChars-sound (c ∷ cs) (d ∷ ds) e with primCharToNat c == primCharToNat d in t
... | true  = cong₂ _∷_ (primCharToNatInjective c d (==-sound _ _ t)) (eqChars-sound cs ds e)
eqChars-sound (c ∷ cs) (d ∷ ds) () | false
eqChars-sound []       (d ∷ ds) ()
eqChars-sound (c ∷ cs) []       ()

≟-refl : ∀ k → (k ≟ k) ≡ true
≟-refl k = eqChars-refl (primStringToList k)

≟-sound : ∀ a b → (a ≟ b) ≡ true → a ≡ b
≟-sound a b e = primStringToListInjective a b (eqChars-sound _ _ e)

true≢false : true ≡ false → ⊥
true≢false ()

-- Reading a property just written gives the written value …
get-set : ∀ k v o → getF k (setF k v o) ≡ v
get-set k v [] rewrite ≟-refl k = refl
get-set k v ((j , w) ∷ o) with k ≟ j in t
... | true  rewrite t = refl
... | false rewrite t = get-set k v o

-- … and every other property is unchanged.
get-set-other : ∀ k k′ v o → (k′ ≟ k) ≡ false → getF k′ (setF k v o) ≡ getF k′ o
get-set-other k k′ v [] ne rewrite ne = refl
get-set-other k k′ v ((j , w) ∷ o) ne with k ≟ j in t
get-set-other k k′ v ((j , w) ∷ o) ne | true with k′ ≟ j in t′
... | true  with true≢false (trans (sym (lemma (≟-sound k j t) t′)) ne)
  where
  lemma : k ≡ j → (k′ ≟ j) ≡ true → (k′ ≟ k) ≡ true
  lemma refl e = e
...   | ()
get-set-other k k′ v ((j , w) ∷ o) ne | true | false = refl
get-set-other k k′ v ((j , w) ∷ o) ne | false with k′ ≟ j
... | true  = refl
... | false = get-set-other k k′ v o ne

lookup-update : ∀ h a {o o′} → lookupH h a ≡ just o → lookupH (updateH h a o′) a ≡ just o′
lookup-update (x ∷ h) zero    e = refl
lookup-update (x ∷ h) (suc a) e = lookup-update h a e

lookup-update-other : ∀ h a b {o′} → (a == b) ≡ false → lookupH (updateH h a o′) b ≡ lookupH h b
lookup-update-other []      a       b       ne = refl
lookup-update-other (x ∷ h) zero    zero    ()
lookup-update-other (x ∷ h) zero    (suc b) ne = refl
lookup-update-other (x ∷ h) (suc a) zero    ne = refl
lookup-update-other (x ∷ h) (suc a) (suc b) ne = lookup-update-other h a b ne

-- After `e.k = v` succeeds on an object, `e.k` reads `v`.
write-read : ∀ a k v h {w h′} → setV (ref a) k v h ≡ ok w h′ → getV (ref a) k h′ ≡ ok v h′
write-read a k v h eq with lookupH h a in t
write-read a k v h refl | just o
  rewrite lookup-update h a {o′ = setF k v o} t | get-set k v o = refl
write-read a k v h () | nothing

-- A write to one object leaves every other object as it was.
write-frame : ∀ a b k v h {w h′} → (a == b) ≡ false → setV (ref a) k v h ≡ ok w h′ →
  lookupH h′ b ≡ lookupH h b
write-frame a b k v h ne eq with lookupH h a
write-frame a b k v h ne refl | just o  = lookup-update-other h a b ne
write-frame a b k v h ne ()   | nothing

------------------------------------------------------------------------
-- Running programs

data Outcome : Set where
  value   : Value → Outcome
  thrown  : Error → Outcome
  gave-up : Outcome

run : Expr → Outcome
run e with eval 1000 [] e []
... | ok v _  = value v
... | err x   = thrown x
... | timeout = gave-up

-- const c = { n: 0 };
-- const inc = function (u) { return c.n = c.n + 1 };
-- inc(0), inc(0), c.n
counter : Expr
counter =
  const "c" (obj (("n" , num 0) ∷ []))
  (const "inc" (fun "u" (set (var "c") "n" (plus (get (var "c") "n") (num 1))))
  (comma (call (var "inc") undef) (comma (call (var "inc") undef) (get (var "c") "n"))))

counts : run counter ≡ value (num 2)
counts = refl

-- Two names for one object see the same write.
-- const a = { x: 1 }; const b = a; b.x = 5; a.x
aliasing : run (const "a" (obj (("x" , num 1) ∷ []))
                 (const "b" (var "a") (comma (set (var "b") "x" (num 5)) (get (var "a") "x"))))
           ≡ value (num 5)
aliasing = refl

-- A closure sees the binding where it was defined, not where it is called.
-- const x = 1; const f = function (u) { return x }; const x = 2; f(0)
lexical : run (const "x" (num 1) (const "f" (fun "u" (var "x"))
                (const "x" (num 2) (call (var "f") (num 0)))))
          ≡ value (num 1)
lexical = refl

-- Curried addition: (function (a) { return function (b) { return a + b } })(2)(3)
curried : run (call (call (fun "a" (fun "b" (plus (var "a") (var "b")))) (num 2)) (num 3))
          ≡ value (num 5)
curried = refl

-- Recursion through the heap:
-- const o = {}; o.f = function (n) { return n === 0 ? 0 : n + o.f(n - 1) }; o.f(4)
recursive : Expr
recursive =
  const "o" (obj [])
  (comma (set (var "o") "f"
           (fun "n" (cond (same (var "n") (num 0)) (num 0)
                      (plus (var "n") (call (get (var "o") "f") (minus (var "n") (num 1)))))))
         (call (get (var "o") "f") (num 4)))

sums : run recursive ≡ value (num 10)
sums = refl

-- A function that calls itself forever exhausts the fuel instead.
-- const o = {}; o.f = function (n) { return o.f(n) }; o.f(0)
forever : run (const "o" (obj [])
                (comma (set (var "o") "f" (fun "n" (call (get (var "o") "f") (var "n"))))
                       (call (get (var "o") "f") (num 0))))
          ≡ gave-up
forever = refl

strings : run (plus (str "ag") (str "2o")) ≡ value (str "ag2o")
strings = refl

missing : run (get (obj (("x" , num 1) ∷ [])) "y") ≡ value undef
missing = refl

not-a-function : run (call (num 3) (num 4)) ≡ thrown type
not-a-function = refl

unbound : run (var "nope") ≡ thrown (reference "nope")
unbound = refl

-- A later key in a literal overrides an earlier one.
override : run (get (obj (("k" , num 1) ∷ ("k" , num 2) ∷ [])) "k") ≡ value (num 2)
override = refl
