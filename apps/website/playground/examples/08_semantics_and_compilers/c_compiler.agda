module c_compiler where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _*_; _==_; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A compiler from a subset of C to a stack machine with jumps, proved to
-- preserve the meaning of every terminating program.
--
-- The source fragment: unsigned expressions with constants, variables,
-- +, - (saturating at zero, since values are naturals and do not overflow),
-- *, <, == and !, and statements skip, x = e, s₁; s₂, if (e) s₁ else s₂ and
-- while (e) s. As in C, a condition holds when its value is not zero, and
-- < , == and ! produce 1 or 0.
--
-- The meaning of statements is a big-step relation s ⊢ c ⇓ s′, so loops are
-- covered without fuel: a derivation exists exactly when the program
-- terminates. The theorem `compile-correct` is a forward simulation: every
-- terminating source run is matched by a machine run that halts with the
-- same store. Diverging programs are not covered, and the converse (that a
-- halting machine run comes from a terminating source run) is not proved.
-- A fuel-bounded interpreter is proved sound against the relation, so a
-- concrete run of it yields a derivation, which the compiler theorem turns
-- into a machine run.

infixr 5 _++_
infixl 6 _⊕_ _⊖_
infixl 7 _⊗_
infix  4 _<ₑ_ _==ₑ_
infix  3 _≔_
infixr 2 _⨾_
infix  1 _⊢_⇓_ _↠_

data ⊥ : Set where

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

select : {A : Set} → Bool → A → A → A
select true  a b = a
select false a b = b

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

------------------------------------------------------------------------
-- Lists

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

length : ∀ {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

-- revApp xs L puts the elements of xs onto L, last one on top.
revApp : ∀ {A : Set} → List A → List A → List A
revApp []       L = L
revApp (x ∷ xs) L = revApp xs (x ∷ L)

++-assoc : ∀ {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

++-[] : ∀ {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-[] []       = refl
++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

revApp-++ : ∀ {A : Set} (xs ys : List A) L → revApp (xs ++ ys) L ≡ revApp ys (revApp xs L)
revApp-++ []       ys L = refl
revApp-++ (x ∷ xs) ys L = revApp-++ xs ys (x ∷ L)

revApp-split : ∀ {A : Set} (xs : List A) L M → revApp xs (L ++ M) ≡ revApp xs L ++ M
revApp-split []       L M = refl
revApp-split (x ∷ xs) L M = revApp-split xs (x ∷ L) M

revApp-revApp : ∀ {A : Set} (xs L R : List A) → revApp (revApp xs L) R ≡ revApp L (xs ++ R)
revApp-revApp []       L R = refl
revApp-revApp (x ∷ xs) L R = revApp-revApp xs (x ∷ L) R

+-zero : ∀ n → n + 0 ≡ n
+-zero zero    = refl
+-zero (suc n) = cong suc (+-zero n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

length-++ : ∀ {A : Set} (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
length-++ []       ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

length-revApp : ∀ {A : Set} (xs L : List A) → length (revApp xs L) ≡ length xs + length L
length-revApp []       L = refl
length-revApp (x ∷ xs) L = trans (length-revApp xs (x ∷ L)) (+-suc (length xs) (length L))

------------------------------------------------------------------------
-- The source language

Var : Set
Var = Nat

Store : Set
Store = Var → Nat

_[_↦_] : Store → Var → Nat → Store
(s [ x ↦ v ]) y = select (x == y) v (s y)

data Expr : Set where
  lit          : Nat → Expr
  var          : Var → Expr
  _⊕_ _⊖_ _⊗_  : Expr → Expr → Expr
  _<ₑ_ _==ₑ_   : Expr → Expr → Expr
  !_           : Expr → Expr

bit : Bool → Nat
bit true  = 1
bit false = 0

eval : Expr → Store → Nat
eval (lit n)    s = n
eval (var x)    s = s x
eval (a ⊕ b)    s = eval a s + eval b s
eval (a ⊖ b)    s = eval a s - eval b s
eval (a ⊗ b)    s = eval a s * eval b s
eval (a <ₑ b)   s = bit (eval a s < eval b s)
eval (a ==ₑ b)  s = bit (eval a s == eval b s)
eval (! a)      s = bit (eval a s == 0)

data Stmt : Set where
  skip           : Stmt
  _≔_            : Var → Expr → Stmt
  _⨾_            : Stmt → Stmt → Stmt
  if_then_else_  : Expr → Stmt → Stmt → Stmt
  while_loop_      : Expr → Stmt → Stmt

-- Big-step semantics: from store s, statement c terminates in store s′.
data _⊢_⇓_ : Store → Stmt → Store → Set where
  skip        : ∀ {s} → s ⊢ skip ⇓ s
  assign      : ∀ {s x e} → s ⊢ x ≔ e ⇓ (s [ x ↦ eval e s ])
  seq         : ∀ {s s₁ s₂ c₁ c₂} → s ⊢ c₁ ⇓ s₁ → s₁ ⊢ c₂ ⇓ s₂ → s ⊢ c₁ ⨾ c₂ ⇓ s₂
  if-true     : ∀ {s s′ e c₁ c₂ n} → eval e s ≡ suc n → s ⊢ c₁ ⇓ s′ →
                s ⊢ if e then c₁ else c₂ ⇓ s′
  if-false    : ∀ {s s′ e c₁ c₂} → eval e s ≡ zero → s ⊢ c₂ ⇓ s′ →
                s ⊢ if e then c₁ else c₂ ⇓ s′
  while-false : ∀ {s e c} → eval e s ≡ zero → s ⊢ while e loop c ⇓ s
  while-true  : ∀ {s s₁ s₂ e c n} → eval e s ≡ suc n → s ⊢ c ⇓ s₁ →
                s₁ ⊢ while e loop c ⇓ s₂ → s ⊢ while e loop c ⇓ s₂

zero≢suc : ∀ {n} → zero ≡ suc n → ⊥
zero≢suc ()

-- The source semantics is deterministic.
⇓-deterministic : ∀ {s c s₁ s₂} → s ⊢ c ⇓ s₁ → s ⊢ c ⇓ s₂ → s₁ ≡ s₂
⇓-deterministic skip skip = refl
⇓-deterministic assign assign = refl
⇓-deterministic (seq p q) (seq p′ q′) with ⇓-deterministic p p′
... | refl = ⇓-deterministic q q′
⇓-deterministic (if-true _ p) (if-true _ p′) = ⇓-deterministic p p′
⇓-deterministic (if-true e p) (if-false e′ _) with zero≢suc (trans (sym e′) e)
... | ()
⇓-deterministic (if-false e _) (if-true e′ _) with zero≢suc (trans (sym e) e′)
... | ()
⇓-deterministic (if-false _ p) (if-false _ p′) = ⇓-deterministic p p′
⇓-deterministic (while-false _) (while-false _) = refl
⇓-deterministic (while-false e) (while-true e′ _ _) with zero≢suc (trans (sym e) e′)
... | ()
⇓-deterministic (while-true e _ _) (while-false e′) with zero≢suc (trans (sym e′) e)
... | ()
⇓-deterministic (while-true _ p q) (while-true _ p′ q′) with ⇓-deterministic p p′
... | refl = ⇓-deterministic q q′

------------------------------------------------------------------------
-- A fuel-bounded interpreter, sound for the big-step relation

ifz : {A : Set} → Nat → A → A → A
ifz zero    z s = z
ifz (suc _) z s = s

bind : Maybe Store → (Store → Maybe Store) → Maybe Store
bind nothing  k = nothing
bind (just s) k = k s

exec : Nat → Stmt → Store → Maybe Store
exec zero    _                       s = nothing
exec (suc n) skip                    s = just s
exec (suc n) (x ≔ e)                 s = just (s [ x ↦ eval e s ])
exec (suc n) (c₁ ⨾ c₂)               s = bind (exec n c₁ s) (exec n c₂)
exec (suc n) (if e then c₁ else c₂)  s = ifz (eval e s) (exec n c₂ s) (exec n c₁ s)
exec (suc n) (while e loop c)          s =
  ifz (eval e s) (just s) (bind (exec n c s) (exec n (while e loop c)))

exec-sound : ∀ n c s s′ → exec n c s ≡ just s′ → s ⊢ c ⇓ s′
exec-sound zero    c s s′ ()
exec-sound (suc n) skip s .s refl = skip
exec-sound (suc n) (x ≔ e) s ._ refl = assign
exec-sound (suc n) (c₁ ⨾ c₂) s s′ h with exec n c₁ s in e₁
... | just s₁ = seq (exec-sound n c₁ s s₁ e₁) (exec-sound n c₂ s₁ s′ h)
exec-sound (suc n) (if e then c₁ else c₂) s s′ h with eval e s in v
... | zero  = if-false v (exec-sound n c₂ s s′ h)
... | suc _ = if-true v (exec-sound n c₁ s s′ h)
exec-sound (suc n) (while e loop c) s s′ h with eval e s in v
exec-sound (suc n) (while e loop c) s .s refl | zero = while-false v
... | suc _ with exec n c s in e₁
...   | just s₁ = while-true v (exec-sound n c s s₁ e₁) (exec-sound n (while e loop c) s₁ s′ h)

------------------------------------------------------------------------
-- The target machine

-- jmp n and jz n skip the next n instructions; jmpb n moves the program
-- counter back over n instructions, itself included.
data Instr : Set where
  push        : Nat → Instr
  load store  : Var → Instr
  add sub mul : Instr
  lt eq not   : Instr
  jmp jz jmpb : Nat → Instr

-- The code is held as a zipper around the program counter: `done` holds
-- the instructions before it, nearest first, and `todo` starts with the
-- instruction it points at. This is equivalent to a code array and a
-- numeric program counter, and it keeps the proofs free of index
-- arithmetic.
record Config : Set where
  constructor ⟨_,_,_,_⟩
  field
    done  : List Instr
    todo  : List Instr
    stack : List Nat
    mem   : Store

open Config using (mem)

forward : Nat → List Instr → List Instr → Maybe (List Instr × List Instr)
forward zero    L R       = just (L , R)
forward (suc n) L []      = nothing
forward (suc n) L (i ∷ R) = forward n (i ∷ L) R

backward : Nat → List Instr → List Instr → Maybe (List Instr × List Instr)
backward zero    L       R = just (L , R)
backward (suc n) []      R = nothing
backward (suc n) (i ∷ L) R = backward n L (i ∷ R)

goto : Maybe (List Instr × List Instr) → List Nat → Store → Maybe Config
goto nothing        σ s = nothing
goto (just (L , R)) σ s = just ⟨ L , R , σ , s ⟩

-- One machine step. An empty `todo` has halted; stack underflow and jumps
-- out of the code are stuck. Both give nothing.
step : Config → Maybe Config
step ⟨ L , []          , σ         , s ⟩ = nothing
step ⟨ L , push n ∷ R  , σ         , s ⟩ = just ⟨ push n ∷ L , R , n ∷ σ , s ⟩
step ⟨ L , load x ∷ R  , σ         , s ⟩ = just ⟨ load x ∷ L , R , s x ∷ σ , s ⟩
step ⟨ L , store x ∷ R , v ∷ σ     , s ⟩ = just ⟨ store x ∷ L , R , σ , s [ x ↦ v ] ⟩
step ⟨ L , add ∷ R     , b ∷ a ∷ σ , s ⟩ = just ⟨ add ∷ L , R , a + b ∷ σ , s ⟩
step ⟨ L , sub ∷ R     , b ∷ a ∷ σ , s ⟩ = just ⟨ sub ∷ L , R , a - b ∷ σ , s ⟩
step ⟨ L , mul ∷ R     , b ∷ a ∷ σ , s ⟩ = just ⟨ mul ∷ L , R , a * b ∷ σ , s ⟩
step ⟨ L , lt ∷ R      , b ∷ a ∷ σ , s ⟩ = just ⟨ lt ∷ L , R , bit (a < b) ∷ σ , s ⟩
step ⟨ L , eq ∷ R      , b ∷ a ∷ σ , s ⟩ = just ⟨ eq ∷ L , R , bit (a == b) ∷ σ , s ⟩
step ⟨ L , not ∷ R     , a ∷ σ     , s ⟩ = just ⟨ not ∷ L , R , bit (a == 0) ∷ σ , s ⟩
step ⟨ L , jmp n ∷ R   , σ         , s ⟩ = goto (forward n (jmp n ∷ L) R) σ s
step ⟨ L , jz n ∷ R    , zero ∷ σ  , s ⟩ = goto (forward n (jz n ∷ L) R) σ s
step ⟨ L , jz n ∷ R    , suc _ ∷ σ , s ⟩ = just ⟨ jz n ∷ L , R , σ , s ⟩
step ⟨ L , jmpb n ∷ R  , σ         , s ⟩ = goto (backward n (jmpb n ∷ L) R) σ s
step ⟨ L , _ ∷ R       , σ         , s ⟩ = nothing

-- Runs of the machine: the reflexive, transitive closure of step.
data _↠_ : Config → Config → Set where
  stay : ∀ {c} → c ↠ c
  go   : ∀ {c c′ c″} → step c ≡ just c′ → c′ ↠ c″ → c ↠ c″

_▸_ : ∀ {a b c} → a ↠ b → b ↠ c → a ↠ c
stay     ▸ r = r
go p r′  ▸ r = go p (r′ ▸ r)

infixr 4 _▸_

from : ∀ {a b c} → a ≡ b → b ↠ c → a ↠ c
from refl r = r

to : ∀ {a b c} → b ≡ c → a ↠ b → a ↠ c
to refl r = r

Halted : Config → Set
Halted c = step c ≡ nothing

just≢nothing : ∀ {A : Set} {a : A} → just a ≡ nothing → ⊥
just≢nothing ()

-- The machine is deterministic, so a run reaches at most one halted
-- configuration.
halt-unique : ∀ {c h₁ h₂} → c ↠ h₁ → c ↠ h₂ → Halted h₁ → Halted h₂ → h₁ ≡ h₂
halt-unique stay      stay      _  _  = refl
halt-unique stay      (go p _)  h₁ _  with just≢nothing (trans (sym p) h₁)
... | ()
halt-unique (go p _)  stay      _  h₂ with just≢nothing (trans (sym p) h₂)
... | ()
halt-unique (go p r)  (go q r′) h₁ h₂ with trans (sym p) q
... | refl = halt-unique r r′ h₁ h₂

-- Run with fuel, to compute examples.
run : Nat → Config → Config
run zero    c = c
run (suc n) c with step c
... | nothing = c
... | just c′ = run n c′

------------------------------------------------------------------------
-- The compiler

compileE : Expr → List Instr
compileE (lit n)   = push n ∷ []
compileE (var x)   = load x ∷ []
compileE (a ⊕ b)   = compileE a ++ compileE b ++ add ∷ []
compileE (a ⊖ b)   = compileE a ++ compileE b ++ sub ∷ []
compileE (a ⊗ b)   = compileE a ++ compileE b ++ mul ∷ []
compileE (a <ₑ b)  = compileE a ++ compileE b ++ lt ∷ []
compileE (a ==ₑ b) = compileE a ++ compileE b ++ eq ∷ []
compileE (! a)     = compileE a ++ not ∷ []

-- if (e) c₁ else c₂   ↦   e; jz |c₁|+1; c₁; jmp |c₂|; c₂
-- while (e) c         ↦   e; jz |c|+1; c; jmpb |the whole loop|
compileS : Stmt → List Instr
compileS skip                    = []
compileS (x ≔ e)                 = compileE e ++ store x ∷ []
compileS (c₁ ⨾ c₂)               = compileS c₁ ++ compileS c₂
compileS (if e then c₁ else c₂)  =
  compileE e ++ jz (length (compileS c₁) + 1) ∷
  compileS c₁ ++ jmp (length (compileS c₂)) ∷ compileS c₂
compileS (while e loop c)          =
  compileE e ++ jz (length (compileS c) + 1) ∷
  compileS c ++ jmpb (length (compileE e) + suc (length (compileS c) + 1)) ∷ []

------------------------------------------------------------------------
-- Jumps over compiled code

forward-over : ∀ xs k L R → forward (length xs + k) L (xs ++ R) ≡ forward k (revApp xs L) R
forward-over []       k L R = refl
forward-over (x ∷ xs) k L R = forward-over xs k (x ∷ L) R

forward-skip : ∀ xs L R → forward (length xs) L (xs ++ R) ≡ just (revApp xs L , R)
forward-skip []       L R = refl
forward-skip (x ∷ xs) L R = forward-skip xs (x ∷ L) R

backward-over : ∀ ys L R → backward (length ys) (ys ++ L) R ≡ just (L , revApp ys R)
backward-over []       L R = refl
backward-over (y ∷ ys) L R = backward-over ys L (y ∷ R)

-- Jumping back over the code W just run returns to its start.
backward-rewind : ∀ W L R → backward (length W) (revApp W L) R ≡ just (L , W ++ R)
backward-rewind W L R =
  trans (cong (λ n → backward n (revApp W L) R)
              (sym (trans (length-revApp W []) (+-zero (length W)))))
  (trans (cong (λ D → backward (length (revApp W [])) D R) (revApp-split W [] L))
  (trans (backward-over (revApp W []) L R)
         (cong (λ T → just (L , T)) (revApp-revApp W [] R))))

------------------------------------------------------------------------
-- Correctness of expressions

-- Code that pushes the value v s and otherwise leaves the machine alone.
Pushes : List Instr → (Store → Nat) → Set
Pushes code v = ∀ L R σ s →
  ⟨ L , code ++ R , σ , s ⟩ ↠ ⟨ revApp code L , R , v s ∷ σ , s ⟩

binary : ∀ ca cb i (f : Nat → Nat → Nat) {va vb} →
  (∀ L R a b σ s → step ⟨ L , i ∷ R , b ∷ a ∷ σ , s ⟩ ≡ just ⟨ i ∷ L , R , f a b ∷ σ , s ⟩) →
  Pushes ca va → Pushes cb vb → Pushes (ca ++ cb ++ i ∷ []) (λ s → f (va s) (vb s))
binary ca cb i f {va} {vb} st pa pb L R σ s =
  from (cong (λ t → ⟨ L , t , σ , s ⟩)
             (trans (++-assoc ca (cb ++ i ∷ []) R)
                    (cong (ca ++_) (++-assoc cb (i ∷ []) R))))
  (to (cong (λ d → ⟨ d , R , f (va s) (vb s) ∷ σ , s ⟩)
            (sym (trans (revApp-++ ca (cb ++ i ∷ []) L) (revApp-++ cb (i ∷ []) (revApp ca L)))))
  (pa L (cb ++ i ∷ R) σ s ▸ pb (revApp ca L) (i ∷ R) (va s ∷ σ) s ▸
   go (st (revApp cb (revApp ca L)) R (va s) (vb s) σ s) stay))

compileE-correct : ∀ e → Pushes (compileE e) (eval e)
compileE-correct (lit n)   L R σ s = go refl stay
compileE-correct (var x)   L R σ s = go refl stay
compileE-correct (a ⊕ b)   = binary (compileE a) (compileE b) add _+_ (λ _ _ _ _ _ _ → refl)
                               (compileE-correct a) (compileE-correct b)
compileE-correct (a ⊖ b)   = binary (compileE a) (compileE b) sub _-_ (λ _ _ _ _ _ _ → refl)
                               (compileE-correct a) (compileE-correct b)
compileE-correct (a ⊗ b)   = binary (compileE a) (compileE b) mul _*_ (λ _ _ _ _ _ _ → refl)
                               (compileE-correct a) (compileE-correct b)
compileE-correct (a <ₑ b)  = binary (compileE a) (compileE b) lt (λ x y → bit (x < y))
                               (λ _ _ _ _ _ _ → refl) (compileE-correct a) (compileE-correct b)
compileE-correct (a ==ₑ b) = binary (compileE a) (compileE b) eq (λ x y → bit (x == y))
                               (λ _ _ _ _ _ _ → refl) (compileE-correct a) (compileE-correct b)
compileE-correct (! a) L R σ s =
  from (cong (λ t → ⟨ L , t , σ , s ⟩) (++-assoc (compileE a) (not ∷ []) R))
  (to (cong (λ d → ⟨ d , R , bit (eval a s == 0) ∷ σ , s ⟩)
            (sym (revApp-++ (compileE a) (not ∷ []) L)))
  (compileE-correct a L (not ∷ R) σ s ▸ go refl stay))

-- The value computed by e, known through an equation.
pushes : ∀ e L R σ s {v} → eval e s ≡ v →
  ⟨ L , compileE e ++ R , σ , s ⟩ ↠ ⟨ revApp (compileE e) L , R , v ∷ σ , s ⟩
pushes e L R σ s refl = compileE-correct e L R σ s

------------------------------------------------------------------------
-- Correctness of statements

-- Every terminating source run is matched by a machine run of the
-- compiled code, which ends just after that code with the same store.
compileS-correct : ∀ {s c s′} → s ⊢ c ⇓ s′ → ∀ L R σ →
  ⟨ L , compileS c ++ R , σ , s ⟩ ↠ ⟨ revApp (compileS c) L , R , σ , s′ ⟩

compileS-correct skip L R σ = stay

compileS-correct {s} (assign {x = x} {e = e}) L R σ =
  from (cong (λ t → ⟨ L , t , σ , s ⟩) (++-assoc (compileE e) (store x ∷ []) R))
  (to (cong (λ d → ⟨ d , R , σ , s [ x ↦ eval e s ] ⟩)
            (sym (revApp-++ (compileE e) (store x ∷ []) L)))
  (compileE-correct e L (store x ∷ R) σ s ▸ go refl stay))

compileS-correct {s} {s′ = s₂} (seq {c₁ = c₁} {c₂ = c₂} p q) L R σ =
  from (cong (λ t → ⟨ L , t , σ , s ⟩) (++-assoc (compileS c₁) (compileS c₂) R))
  (to (cong (λ d → ⟨ d , R , σ , s₂ ⟩) (sym (revApp-++ (compileS c₁) (compileS c₂) L)))
  (compileS-correct p L (compileS c₂ ++ R) σ ▸ compileS-correct q (revApp (compileS c₁) L) R σ))

compileS-correct {s} {s′ = s′} (if-true {e = e} {c₁ = c₁} {c₂ = c₂} v p) L R σ =
  from (cong (λ t → ⟨ L , t , σ , s ⟩) (if-code e c₁ c₂ R))
  (to (cong (λ d → ⟨ d , R , σ , s′ ⟩) (sym (if-done e c₁ c₂ L)))
  (pushes e L _ σ s v ▸ go refl
   (compileS-correct p (jz k ∷ revApp ce L) (jmp m ∷ compileS c₂ ++ R) σ ▸
    go (cong (λ r → goto r σ s′) (forward-skip (compileS c₂) (jmp m ∷ D₁) R)) stay)))
  where
    ce = compileE e
    k  = length (compileS c₁) + 1
    m  = length (compileS c₂)
    D₁ = revApp (compileS c₁) (jz k ∷ revApp ce L)

    if-code : ∀ e c₁ c₂ R → compileS (if e then c₁ else c₂) ++ R ≡
      compileE e ++ jz (length (compileS c₁) + 1) ∷
      compileS c₁ ++ jmp (length (compileS c₂)) ∷ compileS c₂ ++ R
    if-code e c₁ c₂ R =
      trans (++-assoc (compileE e) _ R)
            (cong (λ t → compileE e ++ jz (length (compileS c₁) + 1) ∷ t)
                  (++-assoc (compileS c₁) _ R))

    if-done : ∀ e c₁ c₂ L → revApp (compileS (if e then c₁ else c₂)) L ≡
      revApp (compileS c₂) (jmp (length (compileS c₂)) ∷
        revApp (compileS c₁) (jz (length (compileS c₁) + 1) ∷ revApp (compileE e) L))
    if-done e c₁ c₂ L =
      trans (revApp-++ (compileE e) _ L) (revApp-++ (compileS c₁) _ _)

compileS-correct {s} {s′ = s′} (if-false {e = e} {c₁ = c₁} {c₂ = c₂} v p) L R σ =
  from (cong (λ t → ⟨ L , t , σ , s ⟩)
             (trans (++-assoc ce _ R) (cong (λ t → ce ++ jz k ∷ t) (++-assoc (compileS c₁) _ R))))
  (to (cong (λ d → ⟨ d , R , σ , s′ ⟩)
            (sym (trans (revApp-++ ce _ L) (revApp-++ (compileS c₁) _ _))))
  (pushes e L _ σ s v ▸
   go (cong (λ r → goto r σ s)
            (forward-over (compileS c₁) 1 (jz k ∷ revApp ce L) (jmp m ∷ compileS c₂ ++ R)))
   (compileS-correct p (jmp m ∷ revApp (compileS c₁) (jz k ∷ revApp ce L)) R σ)))
  where
    ce = compileE e
    k  = length (compileS c₁) + 1
    m  = length (compileS c₂)

compileS-correct {s} (while-false {e = e} {c = c} v) L R σ =
  from (cong (λ t → ⟨ L , t , σ , s ⟩) (loop-code e c R))
  (to (cong (λ d → ⟨ d , R , σ , s ⟩) (sym (loop-done e c L)))
  (pushes e L _ σ s v ▸
   go (cong (λ r → goto r σ s) (forward-over (compileS c) 1 (jz k ∷ revApp (compileE e) L) (jmpb n ∷ R)))
   stay))
  where
    k = length (compileS c) + 1
    n = length (compileE e) + suc (length (compileS c) + 1)

    loop-code : ∀ e c R → compileS (while e loop c) ++ R ≡
      compileE e ++ jz (length (compileS c) + 1) ∷ compileS c ++
      jmpb (length (compileE e) + suc (length (compileS c) + 1)) ∷ R
    loop-code e c R =
      trans (++-assoc (compileE e) _ R)
            (cong (λ t → compileE e ++ jz (length (compileS c) + 1) ∷ t)
                  (++-assoc (compileS c) _ R))

    loop-done : ∀ e c L → revApp (compileS (while e loop c)) L ≡
      jmpb (length (compileE e) + suc (length (compileS c) + 1)) ∷
      revApp (compileS c) (jz (length (compileS c) + 1) ∷ revApp (compileE e) L)
    loop-done e c L = trans (revApp-++ (compileE e) _ L) (revApp-++ (compileS c) _ _)

compileS-correct {s} {s′ = s₂} (while-true {s₁ = s₁} {e = e} {c = c} v p q) L R σ =
  from (cong (λ t → ⟨ L , t , σ , s ⟩) (loop-code e c R))
  (pushes e L _ σ s v ▸ go refl
   (compileS-correct p (jz k ∷ revApp (compileE e) L) (jmpb n ∷ R) σ ▸
    go (cong (λ r → goto r σ s₁) rewind) (compileS-correct q L R σ)))
  where
    W = compileS (while e loop c)
    k = length (compileS c) + 1
    n = length (compileE e) + suc (length (compileS c) + 1)

    loop-code : ∀ e c R → compileS (while e loop c) ++ R ≡
      compileE e ++ jz (length (compileS c) + 1) ∷ compileS c ++
      jmpb (length (compileE e) + suc (length (compileS c) + 1)) ∷ R
    loop-code e c R =
      trans (++-assoc (compileE e) _ R)
            (cong (λ t → compileE e ++ jz (length (compileS c) + 1) ∷ t)
                  (++-assoc (compileS c) _ R))

    loop-length : length W ≡ n
    loop-length =
      trans (length-++ (compileE e) _)
            (cong (λ t → length (compileE e) + suc t) (length-++ (compileS c) (jmpb n ∷ [])))

    loop-done : revApp W L ≡ jmpb n ∷ revApp (compileS c) (jz k ∷ revApp (compileE e) L)
    loop-done = trans (revApp-++ (compileE e) _ L) (revApp-++ (compileS c) _ _)

    rewind : backward n (jmpb n ∷ revApp (compileS c) (jz k ∷ revApp (compileE e) L)) R ≡
             just (L , W ++ R)
    rewind =
      trans (cong (λ m → backward m (jmpb n ∷ revApp (compileS c) (jz k ∷ revApp (compileE e) L)) R)
                  (sym loop-length))
      (trans (cong (λ D → backward (length W) D R) (sym loop-done))
             (backward-rewind W L R))

-- The whole program, from an empty stack: the machine halts with the
-- store the source program ends in, and no other halting configuration is
-- reachable.
Final : Store → Stmt → Store → Set
Final s c s′ = ⟨ [] , compileS c , [] , s ⟩ ↠ ⟨ revApp (compileS c) [] , [] , [] , s′ ⟩

compile-correct : ∀ {s c s′} → s ⊢ c ⇓ s′ → Final s c s′
compile-correct {s} {c} d =
  from (cong (λ t → ⟨ [] , t , [] , s ⟩) (sym (++-[] (compileS c)))) (compileS-correct d [] [] [])

compiled-halts-with : ∀ {s c s′ h} → s ⊢ c ⇓ s′ →
  ⟨ [] , compileS c , [] , s ⟩ ↠ h → Halted h → mem h ≡ s′
compiled-halts-with d r stop with halt-unique r (compile-correct d) stop refl
... | refl = refl

------------------------------------------------------------------------
-- An example: factorial
--
--   y = 1;
--   while (0 < x) { y = y * x; x = x - 1; }

x y : Var
x = 0
y = 1

factorial : Stmt
factorial =
  y ≔ lit 1 ⨾
  while lit 0 <ₑ var x loop (y ≔ var y ⊗ var x ⨾ x ≔ var x ⊖ lit 1)

start : Store
start = (λ _ → 0) [ x ↦ 5 ]

result : Maybe Store → Store
result nothing  = λ _ → 0
result (just s) = s

-- The interpreter terminates within its fuel and computes 5! = 120.
interpreted : exec 30 factorial start ≡ just (result (exec 30 factorial start))
interpreted = refl

answer : result (exec 30 factorial start) y ≡ 120
answer = refl

-- So the source program has a derivation, and the compiled code halts with
-- y = 120 on every run that halts.
derivation : start ⊢ factorial ⇓ result (exec 30 factorial start)
derivation = exec-sound 30 factorial start _ interpreted

machine-run : Final start factorial (result (exec 30 factorial start))
machine-run = compile-correct derivation

machine-answer : ∀ {h} → ⟨ [] , compileS factorial , [] , start ⟩ ↠ h → Halted h → mem h y ≡ 120
machine-answer r stop = cong (λ s → s y) (compiled-halts-with derivation r stop)

-- Running the machine itself with fuel agrees.
machine-computes : mem (run 200 ⟨ [] , compileS factorial , [] , start ⟩) y ≡ 120
machine-computes = refl

code-size : length (compileS factorial) ≡ 15
code-size = refl
