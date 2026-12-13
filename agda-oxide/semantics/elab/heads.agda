{-# OPTIONS --safe --without-K #-}

module heads where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
open import Agda.Primitive using (Level; lzero; _⊔_)

module QuotedShadow where
  open import Agda.Builtin.Reflection using (Name)

  value = 1

  -- The new variable only hides the definition after the right-hand side.
  earlier : Name
  earlier = let value = quote value in value

  resolves : earlier ≡ quote value
  resolves = refl

module NestedLambda where
  data Box (A : Set) : Set where
    box : A → Box A

  map : {A B : Set} → (A → B) → Box A → Box B
  map f (box x) = box (f x)

  apply : {A B : Set} → (A → B) → A → B
  apply f x = f x

  -- The box tells us that p takes an implicit natural number.
  run : Box ({n : ℕ} → n ≡ zero → ℕ) → Box ℕ
  run q = apply (map (λ p → p refl)) q

  computes : ∀ k → run (box (λ _ → k)) ≡ box k
  computes k = refl

module NestedCopattern where
  record R (A : Set) : Set where
    no-eta-equality
    field force : A
  open R using (force)

  data Witness : Bool → Set where
    witness : (x : Bool) → Witness x

  data Family : (Bool → R Bool) → Set where
    pack : ∀ {f} → (Σ Bool λ _ → (b : Bool) → R (Witness (force (f b)))) → Family f

  wrap : Bool → R Bool
  wrap b .force = b

  test : (g : Bool → Bool) → Family (λ b → wrap (g b))
  test g = pack (true , λ where b .force → witness (g _))

  view : ∀ {f} → Family f → (b : Bool) → Witness (force (f b))
  view (pack (_ , p)) b = force (p b)

  computes : (g : Bool → Bool) (b : Bool) → view (test g) b ≡ witness (g b)
  computes g b = refl

module DependentOperand where
  data Choice (A B : Set) : Set where
    left : A → Choice A B
    right : B → Choice A B

  choose : ∀ {A B : Set} {C : Choice A B → Set} →
           ((x : A) → C (left x)) → ((y : B) → C (right y)) →
           ((decision : Choice A B) → C decision)
  choose f _ (left x) = f x
  choose _ g (right y) = g y

  data Tagged (n : ℕ) : Set where
    tag : Tagged n

  Poly : Set
  Poly = {n : ℕ} → Tagged n → ℕ

  apply-choice : Choice Poly Poly → ℕ
  apply-choice decision = choose (λ f → f (tag {3})) (λ f → f (tag {4})) decision

  finds-domain : apply-choice (right (λ {n} _ → n)) ≡ 4
  finds-domain = refl

  _∘_ : {A B C : Set} → (B → C) → (A → B) → A → C
  (f ∘ g) x = f (g x)

  -- The result of choose supplies both section domains. The missing
  -- functions take a hidden natural before the explicit tag.
  inject : Choice Poly Poly → {n : ℕ} → Tagged n → Choice ℕ ℕ
  inject = choose (left ∘_) (right ∘_)

  left-law : inject (left (λ {n} _ → n)) (tag {3}) ≡ left 3
  left-law = refl

  right-law : inject (right (λ {n} _ → n)) (tag {4}) ≡ right 4
  right-law = refl

module AppliedProducer where
  _∘₂_ : ∀ {a b c d} {A : Set a} {D : A → Set d}
      {B : (x : A) → D x → Set b}
      {C : {x : A} {y : D x} → B x y → Set c} →
      ({x : A} {y : D x} (z : B x y) → C z) →
      (g : (x : A) (y : D x) → B x y) →
      ((x : A) (y : D x) → C (g x y))
  (f ∘₂ g) x y = f (g x y)

  wrap : ∀ {ℓ} {A : Set ℓ} → (Bool → A) → Bool → A
  wrap f b = f b

  lift : (ℕ → ℕ → ℕ) → ℕ → ℕ → Bool → ℕ
  lift f x y b = f x y

  -- The two inputs of lift f determine the hidden indices. The level
  -- and type of wrap are inferred separately at the produced value.
  lifted : (ℕ → ℕ → ℕ) → ℕ → ℕ → Bool → ℕ
  lifted f = wrap ∘₂ lift f

  computes : (f : ℕ → ℕ → ℕ) (m n : ℕ) (b : Bool) → lifted f m n b ≡ f m n
  computes f m n b = refl

module RelationCarrier where
  Rel : Set → Set₁
  Rel A = A → A → Set

  data Less : Rel ℕ where

  less-empty : ∀ {x y} → Less x y → ℕ
  less-empty ()

  data Closure {A : Set} (R : Rel A) (x : A) : A → Set where
    same : Closure R x x

  carry : ∀ {A : Set} {R : Rel A} (E : Rel A) →
    (∀ {x y} → R x y → ℕ) →
    ∀ {x y} → Closure R x y → E x y → E x y
  carry E code closure equality = equality

  less-char : Rel Char
  less-char c d = Less (primCharToNat c) (primCharToNat d)

  at-char : ∀ {c d} → Closure less-char c d → c ≡ d → c ≡ d
  at-char = carry _≡_ less-empty

  inferred-carrier : ∀ {c d} (closure : Closure less-char c d) (eq : c ≡ d) →
    at-char closure eq ≡ carry {A = Char} {R = less-char} _≡_ less-empty closure eq
  inferred-carrier closure eq = refl

data Box (A : Set) : Set where
  pack : A → Box A

data OtherBox (A : Set) : Set where
  pack : A → OtherBox A

map-box : ∀ {A B : Set} → (A → B) → Box A → Box B
map-box f (pack x) = pack (f x)

-- The call to map-box determines the type of the earlier constructor.
map-pack : ∀ {A B : Set} {f : A → B} {b a} →
           b ≡ pack a → map-box f b ≡ pack (f a)
map-pack refl = refl

record Unit : Set where
  constructor unit

record Lifted (ℓ : Level) : Set ℓ where
  constructor lift
  field lower : Unit

lifted : ∀ {ℓ} → Lifted ℓ
lifted = lift unit

record Inverse {a b : Level} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  field
    forward : A → B
    back : B → A
    left : (x : A) → back (forward x) ≡ x
    right : (y : B) → forward (back y) ≡ y

inverse : ∀ {a b} {A : Set a} {B : Set b} →
          (f : A → B) (g : B → A) →
          ((x : A) → g (f x) ≡ x) → ((y : B) → f (g y) ≡ y) → Inverse A B
inverse f g p q = record { forward = f ; back = g ; left = p ; right = q }

-- The expected result fixes the section's codomain before the supplied
-- operand is checked. The laws refer to both maps.
unit-product : (ℓ : Level) (A : Set ℓ) → Inverse (Σ (Lifted ℓ) (λ _ → A)) A
unit-product ℓ A = inverse snd (lifted ,_) (λ _ → refl) (λ _ → refl)

unit-product-back : Inverse.back (unit-product lzero ℕ) 3 ≡ (lifted , 3)
unit-product-back = refl

data One : Set where
  one : One

one-unit : Inverse One Unit
one-unit = inverse (λ { one → unit }) (λ { unit → one })
                   (λ { one → refl }) (λ { unit → refl })

one-unit-back : Inverse.back one-unit unit ≡ one
one-unit-back = refl

-- A name refers to the innermost local variable of that spelling, and to a
-- definition in scope only when no local variable has it.

data Head : Set where
  local : ℕ → Head
  global : ℕ → Head
  unbound : Head

position : ℕ → List ℕ → Maybe ℕ
position x [] = nothing
position x (y ∷ ys) with x == y | position x ys
... | true | _ = just 0
... | false | just i = just (suc i)
... | false | nothing = nothing

resolve : ℕ → (locals globals : List ℕ) → Head
resolve x locals globals with position x locals | position x globals
... | just i | _ = local i
... | nothing | just g = global g
... | nothing | nothing = unbound

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

-- The innermost binding wins: a variable bound last is at index 0.
innermost : ∀ x locals → position x (x ∷ locals) ≡ just 0
innermost x locals rewrite ==-refl x = refl

-- A local variable shadows every definition of the same name.
local-shadows : ∀ x locals globals → resolve x (x ∷ locals) globals ≡ local 0
local-shadows x locals globals rewrite innermost x locals = refl

-- Without a local variable the definition in scope is used.
falls-through : ∀ x globals g →
  position x globals ≡ just g → resolve x [] globals ≡ global g
falls-through x globals g p rewrite p = refl

-- A name bound nowhere is an error, never a guess.
nowhere : ∀ x → resolve x [] [] ≡ unbound
nowhere x = refl

-- Binding another name leaves the index of an outer variable one deeper.
weaken : ∀ x y locals i → (x == y) ≡ false →
  position x locals ≡ just i → position x (y ∷ locals) ≡ just (suc i)
weaken x y locals i x≢y p rewrite x≢y | p = refl

-- Checking an application against a type. While the rest of a function
-- type does not depend on an argument, the argument is set aside and the
-- result is compared first. That is sound because the result is then the
-- same whatever the argument turns out to be: a placeholder stands for it.

Independent : ∀ {A : Set} → (A → Set) → Set₁
Independent {A} B = (x y : A) → B x ≡ B y

-- A codomain that does not mention its argument is independent of it,
constant-independent : ∀ {A : Set} (C : Set) → Independent {A} (λ _ → C)
constant-independent C x y = refl

-- so the result read off with a placeholder is the result of the real
-- application,
early : ∀ {A : Set} (B : A → Set) → Independent B →
        (placeholder actual : A) → B placeholder ≡ B actual
early B independent placeholder actual = independent placeholder actual

-- and that holds through any number of such arguments.
early₂ : ∀ {A₁ A₂ : Set} (B : A₁ → A₂ → Set) →
         ((x₁ y₁ : A₁) (x₂ y₂ : A₂) → B x₁ x₂ ≡ B y₁ y₂) →
         (p₁ a₁ : A₁) (p₂ a₂ : A₂) → B p₁ p₂ ≡ B a₁ a₂
early₂ B independent p₁ a₁ p₂ a₂ = independent p₁ a₁ p₂ a₂

-- Dependency requires a stronger premise. A typed metavariable can stand
-- for an operand only if its solution equals the checked operand.
resolved-result : ∀ {A : Set} (B : A → Set) (placeholder actual : A) →
                  placeholder ≡ actual → B placeholder ≡ B actual
resolved-result B placeholder .placeholder refl = refl

data Numbers : Set where
  _∙_ : ℕ → ℕ → Numbers

data WithFlag : Set where
  _∙_ : Bool → ℕ → WithFlag

congruence : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
congruence f refl = refl

-- The equality result chooses the overloaded section's constructor.
number-section : ∀ {x y : ℕ} → x ≡ y → _≡_ {A = Numbers} (3 ∙ x) (3 ∙ y)
number-section equality = congruence (3 ∙_) equality

number-section-β : number-section {4} refl ≡ refl
number-section-β = refl

-- Both result endpoints determine the same tail in the checked section.
prepend : (f g : ℕ → ℕ) (x : ℕ) (ys : List ℕ) →
  f x ≡ g x → (f x ∷ ys) ≡ (g x ∷ ys)
prepend f g x ys = congruence (_∷ _)

prepend-check : ∀ f g x ys (eq : f x ≡ g x) →
  prepend f g x ys eq ≡ congruence (λ n → n ∷ ys) eq
prepend-check f g x ys eq = refl

-- With ℕ for A, this family has different results at 0 and 1.
Dependent : ℕ → Set
Dependent zero = ℕ
Dependent (suc n) = Bool

-- Constructor overloading, sort names with level subscripts, and the
-- relevance check on variables are covered by the executable cases.

-- The visible index fixes the overloaded constructor in an equality
-- whose carrier type is still unknown.
data Indexed : ℕ → Set where
  start : {n : ℕ} → Indexed (suc n)
  suc : {n : ℕ} → Indexed n → Indexed (suc n)

private
  variable
    n : ℕ

same-successor : suc n ≡ suc n
same-successor = refl

raise-index : {n : ℕ} → Indexed n → Indexed (suc n)
raise-index = suc

raises-start : raise-index (start {n = zero}) ≡ suc start
raises-start = refl

first : {A B : Set} → Σ A (λ _ → B) → A → A
first (a , _) _ = a

-- The second operand determines which result datatype suc builds in the first.
late-successor : first (suc , true) (raise-index {n = 1}) start ≡ raise-index start
late-successor = refl

-- The input to the choice contains only visible records with the
-- requested fields. Multiple paths to a single identity leave it unique.
module RecordChoice where
  data Selection : Set where
    absent : Selection
    one : ℕ → Selection
    several : Selection

  add : Selection → ℕ → Selection
  add absent next = one next
  add several next = several
  add (one chosen) next with chosen == next
  ... | true = one chosen
  ... | false = several

  repeated : ∀ id → add (one id) id ≡ one id
  repeated id rewrite ==-refl id = refl

  distinct : ∀ chosen next → (chosen == next) ≡ false →
    add (one chosen) next ≡ several
  distinct chosen next different rewrite different = refl

------------------------------------------------------------------------
-- Erased fields, erased definitions, and erased binders at runtime

-- `Context.Quantities` proves noninterference for erased variables of
-- natural-number type. Programs also hide data in an erased field of a
-- constructor or record, behind an erased definition, or behind a
-- function's erased parameter, and `heads.ml` reports a runtime use of any
-- of them as VariableIsErased or DefinitionIsErased. This model adds those
-- forms. A value is a number or a pair whose first field is erased, as in
--
--   data W : Set where w : @0 ℕ → ℕ → W
--   record R : Set where field @0 hidden : ℕ; shown : ℕ
--
-- The check lets runtime code read only the second field, bind the first
-- only as an erased variable, call an erased definition only in an erased
-- position, and pass anything to an erased parameter. The result:
-- replacing every erased part by a dummy leaves a program whose value is
-- the source program's value up to the contents of erased fields, so
-- changing erased variables, erased fields, or erased definitions never
-- changes a runtime number.
module ErasedFields where
  data Quantity : Set where
    erased runtime : Quantity

  data Mode : Set where
    compile-time run-time : Mode

  under : Mode → Quantity → Mode
  under run-time runtime = run-time
  under _ _ = compile-time

  data Expr : Set where
    var : ℕ → Expr
    lit : ℕ → Expr
    succ : Expr → Expr
    -- w e₀ e₁: the first field is erased
    pair : Expr → Expr → Expr
    -- the fields of a pair, as projections
    hidden shown : Expr → Expr
    -- g (w a b) = body: a is bound erased, b at runtime (index 0)
    open-pair : Expr → Expr → Expr
    -- a global definition, erased or not
    def : ℕ → Expr
    -- (λ (@q x) → body) argument
    apply : Quantity → Expr → Expr → Expr

  Context : Set
  Context = List Quantity

  -- The quantity of each global definition.
  Globals : Set
  Globals = ℕ → Quantity

  data Uses (G : Globals) : Mode → Context → Expr → Set where
    here-runtime : ∀ {m Γ} → Uses G m (runtime ∷ Γ) (var zero)
    here-erased : ∀ {q Γ} → Uses G compile-time (q ∷ Γ) (var zero)
    there : ∀ {m q Γ i} → Uses G m Γ (var i) → Uses G m (q ∷ Γ) (var (suc i))
    lit : ∀ {m Γ n} → Uses G m Γ (lit n)
    succ : ∀ {m Γ e} → Uses G m Γ e → Uses G m Γ (succ e)
    pair : ∀ {m Γ e₀ e₁} → Uses G compile-time Γ e₀ → Uses G m Γ e₁ →
      Uses G m Γ (pair e₀ e₁)
    hidden : ∀ {Γ e} → Uses G compile-time Γ e → Uses G compile-time Γ (hidden e)
    shown : ∀ {m Γ e} → Uses G m Γ e → Uses G m Γ (shown e)
    open-pair : ∀ {m Γ e b} → Uses G m Γ e → Uses G m (runtime ∷ erased ∷ Γ) b →
      Uses G m Γ (open-pair e b)
    def-runtime : ∀ {m Γ i} → G i ≡ runtime → Uses G m Γ (def i)
    def-erased : ∀ {Γ i} → Uses G compile-time Γ (def i)
    apply : ∀ {m Γ q b a} → Uses G m (q ∷ Γ) b → Uses G (under m q) Γ a →
      Uses G m Γ (apply q b a)

  data Value : Set where
    num : ℕ → Value
    two : Value → Value → Value

  Env : Set
  Env = List Value

  value-of : Env → ℕ → Value
  value-of [] _ = num zero
  value-of (v ∷ _) zero = v
  value-of (_ ∷ ρ) (suc i) = value-of ρ i

  bump : Value → Value
  bump (num n) = num (suc n)
  bump (two _ _) = num zero

  field₀ field₁ : Value → Value
  field₀ (two v _) = v
  field₀ (num _) = num zero
  field₁ (two _ v) = v
  field₁ (num _) = num zero

  -- The values of global definitions.
  Table : Set
  Table = ℕ → Value

  mutual
    eval : Table → Env → Expr → Value
    eval δ ρ (var i) = value-of ρ i
    eval δ ρ (lit n) = num n
    eval δ ρ (succ e) = bump (eval δ ρ e)
    eval δ ρ (pair e₀ e₁) = two (eval δ ρ e₀) (eval δ ρ e₁)
    eval δ ρ (hidden e) = field₀ (eval δ ρ e)
    eval δ ρ (shown e) = field₁ (eval δ ρ e)
    eval δ ρ (open-pair e b) = opened δ ρ (eval δ ρ e) b
    eval δ ρ (def i) = δ i
    eval δ ρ (apply _ b a) = eval δ (eval δ ρ a ∷ ρ) b

    opened : Table → Env → Value → Expr → Value
    opened δ ρ (two v w) b = eval δ (w ∷ v ∷ ρ) b
    opened δ ρ (num _) b = num zero

  -- Remove erased parts: erased fields and arguments become 0, and so does
  -- a projection of an erased field, which only erased code contains.
  erase : Expr → Expr
  erase (var i) = var i
  erase (lit n) = lit n
  erase (succ e) = succ (erase e)
  erase (pair _ e₁) = pair (lit zero) (erase e₁)
  erase (hidden _) = lit zero
  erase (shown e) = shown (erase e)
  erase (open-pair e b) = open-pair (erase e) (erase b)
  erase (def i) = def i
  erase (apply erased b _) = apply erased (erase b) (lit zero)
  erase (apply runtime b a) = apply runtime (erase b) (erase a)

  -- Two values agree except inside erased fields.
  data Same : Value → Value → Set where
    num : ∀ n → Same (num n) (num n)
    two : ∀ {v v′ w w′} → Same w w′ → Same (two v w) (two v′ w′)

  -- Environments agree on runtime variables, up to erased fields.
  data Agree : Context → Env → Env → Set where
    [] : Agree [] [] []
    runtime : ∀ {Γ ρ σ v w} → Same v w → Agree Γ ρ σ →
      Agree (runtime ∷ Γ) (v ∷ ρ) (w ∷ σ)
    erased : ∀ {Γ ρ σ v w} → Agree Γ ρ σ → Agree (erased ∷ Γ) (v ∷ ρ) (w ∷ σ)

  -- Tables agree on runtime definitions.
  Tables : Globals → Table → Table → Set
  Tables G δ ε = ∀ i → G i ≡ runtime → Same (δ i) (ε i)

  value-of-agrees : ∀ {G Γ ρ σ i} → Agree Γ ρ σ → Uses G run-time Γ (var i) →
    Same (value-of ρ i) (value-of σ i)
  value-of-agrees (runtime s _) here-runtime = s
  value-of-agrees (runtime _ a) (there u) = value-of-agrees a u
  value-of-agrees (erased a) (there u) = value-of-agrees a u

  bump-same : ∀ {v w} → Same v w → Same (bump v) (bump w)
  bump-same (num n) = num (suc n)
  bump-same (two _) = num zero

  field₁-same : ∀ {v w} → Same v w → Same (field₁ v) (field₁ w)
  field₁-same (num n) = num zero
  field₁-same (two s) = s

  -- The erased program, on one environment and table, computes what the
  -- source computes on any that agree on runtime parts.
  mutual
    sound : ∀ {G Γ δ ε ρ σ e} → Uses G run-time Γ e → Tables G δ ε →
      Agree Γ ρ σ → Same (eval δ ρ (erase e)) (eval ε σ e)
    sound u@here-runtime t a = value-of-agrees a u
    sound u@(there _) t a = value-of-agrees a u
    sound lit t a = num _
    sound (succ u) t a = bump-same (sound u t a)
    sound (pair _ u) t a = two (sound u t a)
    sound (shown u) t a = field₁-same (sound u t a)
    sound (open-pair ue ub) t a = opened-sound ub t a (sound ue t a)
    sound (def-runtime {i = i} r) t a = t i r
    sound (apply {q = erased} ub _) t a = sound ub t (erased a)
    sound (apply {q = runtime} ub ua) t a = sound ub t (runtime (sound ua t a) a)

    opened-sound : ∀ {G Γ δ ε ρ σ b v w} →
      Uses G run-time (runtime ∷ erased ∷ Γ) b → Tables G δ ε → Agree Γ ρ σ →
      Same v w → Same (opened δ ρ v (erase b)) (opened ε σ w b)
    opened-sound ub t a (num n) = num zero
    opened-sound ub t a (two s) = sound ub t (runtime s (erased a))

  -- Runtime numbers do not depend on erased variables, erased fields, or
  -- erased definitions.
  data Fits : Context → Env → Set where
    [] : Fits [] []
    _∷_ : ∀ {q Γ ρ} v → Fits Γ ρ → Fits (q ∷ Γ) (v ∷ ρ)

  same-refl : ∀ v → Same v v
  same-refl (num n) = num n
  same-refl (two v w) = two (same-refl w)

  reflexive : ∀ {Γ ρ} → Fits Γ ρ → Agree Γ ρ ρ
  reflexive [] = []
  reflexive {runtime ∷ _} (v ∷ f) = runtime (same-refl v) (reflexive f)
  reflexive {erased ∷ _} (_ ∷ f) = erased (reflexive f)

  same-num : ∀ {n w} → Same (num n) w → w ≡ num n
  same-num (num n) = refl

  chain : ∀ {u v w} → Same u v → Same u w → Same v w
  chain (num n) (num .n) = num n
  chain (two s) (two s′) = two (chain s s′)

  noninterference : ∀ {G Γ δ ε ρ σ e n} → Uses G run-time Γ e → Fits Γ ρ →
    Tables G δ ε → Agree Γ ρ σ → eval δ ρ e ≡ num n → eval ε σ e ≡ num n
  noninterference {δ = δ} u f t a result =
    same-num (at result
      (chain (sound u (λ i _ → same-refl (δ i)) (reflexive f)) (sound u t a)))
    where
      at : ∀ {n v w} → v ≡ num n → Same v w → Same (num n) w
      at refl s = s

  data Empty : Set where

  -- g (w a b) = a reads the erased field at runtime and is refused.
  read-erased : Uses (λ _ → runtime) run-time [] (open-pair (pair (lit 1) (lit 2)) (var 1)) →
    Empty
  read-erased (open-pair _ (there ()))

  -- So is hidden (r 1 2) and a call of an erased definition.
  project-erased : Uses (λ _ → runtime) run-time [] (hidden (pair (lit 1) (lit 2))) → Empty
  project-erased ()

  call-erased : Uses (λ _ → erased) run-time [] (def 0) → Empty
  call-erased (def-runtime ())

  -- Reading the kept field, and passing the erased one to an erased
  -- parameter, are accepted.
  read-kept : Uses (λ _ → runtime) run-time [] (open-pair (pair (lit 1) (lit 2)) (var 0))
  read-kept = open-pair (pair lit lit) here-runtime

  pass-erased : Uses (λ _ → erased) run-time []
    (open-pair (pair (def 0) (lit 2)) (apply erased (var 1) (var 1)))
  pass-erased = open-pair (pair def-erased lit) (apply (there here-runtime) (there here-erased))
