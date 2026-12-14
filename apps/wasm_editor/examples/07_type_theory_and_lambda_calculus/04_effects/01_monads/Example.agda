module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; div-helper)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Equality

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

------------------------------------------------------------------------
-- Monads
--
-- Without function extensionality, two computations of a function type
-- (Reader, State) can only be compared pointwise. So each monad names its
-- own equivalence _≈_ of computations, and binding must respect it. For
-- Maybe, List and Writer the equivalence is just _≡_.

record Monad (M : Set → Set) : Set₁ where
  infixl 1 _>>=_
  infix  4 _≈_
  field
    _≈_      : ∀ {A} → M A → M A → Set
    ≈-refl   : ∀ {A} {m : M A} → m ≈ m
    ≈-sym    : ∀ {A} {m n : M A} → m ≈ n → n ≈ m
    ≈-trans  : ∀ {A} {m n o : M A} → m ≈ n → n ≈ o → m ≈ o

    return   : ∀ {A} → A → M A
    _>>=_    : ∀ {A B} → M A → (A → M B) → M B
    >>=-cong : ∀ {A B} {m n : M A} {f g : A → M B} →
               m ≈ n → (∀ a → f a ≈ g a) → (m >>= f) ≈ (n >>= g)

    left-identity  : ∀ {A B} (a : A) (f : A → M B) → (return a >>= f) ≈ f a
    right-identity : ∀ {A} (m : M A) → (m >>= return) ≈ m
    associativity  : ∀ {A B C} (m : M A) (f : A → M B) (g : B → M C) →
                     (m >>= f >>= g) ≈ (m >>= λ a → f a >>= g)

  ----------------------------------------------------------------------
  -- Every monad is a functor ...

  fmap : ∀ {A B} → (A → B) → M A → M B
  fmap f m = m >>= λ a → return (f a)

  fmap-id : ∀ {A} (m : M A) → fmap (λ a → a) m ≈ m
  fmap-id m = right-identity m

  fmap-∘ : ∀ {A B C} (f : A → B) (g : B → C) (m : M A) →
           fmap (λ a → g (f a)) m ≈ fmap g (fmap f m)
  fmap-∘ f g m =
    ≈-sym (≈-trans (associativity m _ _)
                   (>>=-cong ≈-refl λ a → left-identity (f a) _))

  ----------------------------------------------------------------------
  -- ... and its Kleisli arrows form a category.

  infixr 1 _>=>_

  _>=>_ : ∀ {A B C : Set} → (A → M B) → (B → M C) → A → M C
  (f >=> g) a = f a >>= g

  kleisli-identityˡ : ∀ {A B} (f : A → M B) a → (return >=> f) a ≈ f a
  kleisli-identityˡ f a = left-identity a f

  kleisli-identityʳ : ∀ {A B} (f : A → M B) a → (f >=> return) a ≈ f a
  kleisli-identityʳ f a = right-identity (f a)

  kleisli-assoc : ∀ {A B C D} (f : A → M B) (g : B → M C) (h : C → M D) a →
                  ((f >=> g) >=> h) a ≈ (f >=> (g >=> h)) a
  kleisli-assoc f g h a = associativity (f a) g h

open Monad using (_≈_; return; _>>=_; >>=-cong)

------------------------------------------------------------------------
-- Instances whose equivalence is equality

module Propositional where
  -- Fill in the equivalence fields for monads compared with _≡_.
  record Laws (M : Set → Set) : Set₁ where
    field
      ret  : ∀ {A} → A → M A
      bind : ∀ {A B} → M A → (A → M B) → M B
      bind-cong : ∀ {A B} (m : M A) {f g : A → M B} →
                  (∀ a → f a ≡ g a) → bind m f ≡ bind m g
      lid   : ∀ {A B} (a : A) (f : A → M B) → bind (ret a) f ≡ f a
      rid   : ∀ {A} (m : M A) → bind m ret ≡ m
      assoc : ∀ {A B C} (m : M A) (f : A → M B) (g : B → M C) →
              bind (bind m f) g ≡ bind m (λ a → bind (f a) g)

  monad : ∀ {M} → Laws M → Monad M
  monad l = record
    { _≈_ = _≡_ ; ≈-refl = refl ; ≈-sym = sym ; ≈-trans = trans
    ; return = Laws.ret l ; _>>=_ = Laws.bind l
    ; >>=-cong = λ { {m = m} refl f≡g → Laws.bind-cong l m f≡g }
    ; left-identity = Laws.lid l ; right-identity = Laws.rid l
    ; associativity = Laws.assoc l
    }

-- Maybe: computations that may fail. Each law is a case analysis.
bindMaybe : ∀ {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
bindMaybe (just a) f = f a
bindMaybe nothing  f = nothing

maybe : Monad Maybe
maybe = Propositional.monad record
  { ret = just ; bind = bindMaybe
  ; bind-cong = λ { (just a) f≡g → f≡g a ; nothing f≡g → refl }
  ; lid = λ a f → refl
  ; rid = λ { (just a) → refl ; nothing → refl }
  ; assoc = λ { (just a) f g → refl ; nothing f g → refl }
  }

-- List: nondeterministic computations. The laws need two lemmas.
infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

++-identityʳ : ∀ {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-identityʳ []       = refl
++-identityʳ (x ∷ xs) = cong (x ∷_) (++-identityʳ xs)

++-assoc : ∀ {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

concatMap : ∀ {A B : Set} → List A → (A → List B) → List B
concatMap []       f = []
concatMap (x ∷ xs) f = f x ++ concatMap xs f

-- Binding distributes over appending.
concatMap-++ : ∀ {A B : Set} (xs ys : List A) (f : A → List B) →
               concatMap (xs ++ ys) f ≡ concatMap xs f ++ concatMap ys f
concatMap-++ []       ys f = refl
concatMap-++ (x ∷ xs) ys f =
  trans (cong (f x ++_) (concatMap-++ xs ys f))
        (sym (++-assoc (f x) (concatMap xs f) (concatMap ys f)))

list : Monad List
list = Propositional.monad record
  { ret = λ a → a ∷ [] ; bind = concatMap
  ; bind-cong = bind-cong
  ; lid = λ a f → ++-identityʳ (f a)
  ; rid = rid ; assoc = assoc
  }
  where
  bind-cong : ∀ {A B : Set} (m : List A) {f g : A → List B} →
              (∀ a → f a ≡ g a) → concatMap m f ≡ concatMap m g
  bind-cong []       f≡g = refl
  bind-cong (x ∷ xs) f≡g = cong₂ _++_ (f≡g x) (bind-cong xs f≡g)

  rid : ∀ {A : Set} (m : List A) → concatMap m (λ a → a ∷ []) ≡ m
  rid []       = refl
  rid (x ∷ xs) = cong (x ∷_) (rid xs)

  assoc : ∀ {A B C : Set} (m : List A) (f : A → List B) (g : B → List C) →
          concatMap (concatMap m f) g ≡ concatMap m (λ a → concatMap (f a) g)
  assoc []       f g = refl
  assoc (x ∷ xs) f g =
    trans (concatMap-++ (f x) (concatMap xs f) g)
          (cong (concatMap (f x) g ++_) (assoc xs f g))

-- Writer: a result with a log. The laws are the monoid laws of the log.
Writer : Set → Set → Set
Writer W A = A × List W

writer : ∀ {W} → Monad (Writer W)
writer {W} = Propositional.monad record
  { ret = λ a → a , []
  ; bind = λ m f → fst (f (fst m)) , snd m ++ snd (f (fst m))
  ; bind-cong = λ m f≡g → cong (λ r → fst r , snd m ++ snd r) (f≡g (fst m))
  ; lid = λ a f → refl
  ; rid = λ m → cong (fst m ,_) (++-identityʳ (snd m))
  ; assoc = λ m f g → cong (_ ,_) (++-assoc (snd m) _ _)
  }

tell : ∀ {W} → W → Writer W Nat
tell w = 0 , w ∷ []

------------------------------------------------------------------------
-- Instances compared pointwise

-- Reader: computations that consult an environment.
reader : ∀ {R} → Monad (λ A → R → A)
reader = record
  { _≈_ = λ m n → ∀ r → m r ≡ n r
  ; ≈-refl = λ r → refl ; ≈-sym = λ p r → sym (p r)
  ; ≈-trans = λ p q r → trans (p r) (q r)
  ; return = λ a r → a
  ; _>>=_ = λ m f r → f (m r) r
  ; >>=-cong = λ {_} {_} {m} {n} {f} {g} m≈n f≈g r →
      trans (cong (λ a → f a r) (m≈n r)) (f≈g (n r) r)
  ; left-identity = λ a f r → refl
  ; right-identity = λ m r → refl
  ; associativity = λ m f g r → refl
  }

-- State: functions that thread a state. Bind uses projections, so all three
-- laws hold definitionally, by eta for functions and pairs.
State : Set → Set → Set
State S A = S → A × S

state : ∀ {S} → Monad (State S)
state = record
  { _≈_ = λ m n → ∀ s → m s ≡ n s
  ; ≈-refl = λ s → refl ; ≈-sym = λ p s → sym (p s)
  ; ≈-trans = λ p q s → trans (p s) (q s)
  ; return = λ a s → a , s
  ; _>>=_ = λ m f s → f (fst (m s)) (snd (m s))
  ; >>=-cong = λ {_} {_} {m} {n} {f} {g} m≈n f≈g s →
      trans (cong (λ r → f (fst r) (snd r)) (m≈n s)) (f≈g _ _)
  ; left-identity = λ a f s → refl
  ; right-identity = λ m s → refl
  ; associativity = λ m f g s → refl
  }

------------------------------------------------------------------------
-- Monad transformers
--
-- A transformer adds an effect to any monad M. The laws of the result
-- follow from the laws of M, and `lift` is a monad morphism.

module StateT (S : Set) {M : Set → Set} (m : Monad M) where
  open Monad m using () renaming
    (_≈_ to _≈M_; ≈-refl to reflM; ≈-sym to symM; ≈-trans to transM;
     return to retM; _>>=_ to _>>=M_; >>=-cong to congM;
     left-identity to lidM; right-identity to ridM; associativity to assocM)

  T : Set → Set
  T A = S → M (A × S)

  monad : Monad T
  monad = record
    { _≈_ = λ p q → ∀ s → p s ≈M q s
    ; ≈-refl = λ s → reflM ; ≈-sym = λ p s → symM (p s)
    ; ≈-trans = λ p q s → transM (p s) (q s)
    ; return = λ a s → retM (a , s)
    ; _>>=_ = λ p f s → p s >>=M λ r → f (fst r) (snd r)
    ; >>=-cong = λ p≈q f≈g s → congM (p≈q s) (λ r → f≈g (fst r) (snd r))
    ; left-identity = λ a f s → lidM (a , s) _
    ; right-identity = λ p s → ridM (p s)
    ; associativity = λ p f g s → assocM (p s) _ _
    }

  lift : ∀ {A} → M A → T A
  lift p s = p >>=M λ a → retM (a , s)

  lift-return : ∀ {A} (a : A) → Monad._≈_ monad (lift (retM a)) (return monad a)
  lift-return a s = lidM a _

  lift-bind : ∀ {A B} (p : M A) (f : A → M B) →
              Monad._≈_ monad (lift (p >>=M f)) (_>>=_ monad (lift p) (λ a → lift (f a)))
  lift-bind p f s =
    transM (assocM p f _)
           (symM (transM (assocM p _ _)
                         (congM reflM λ a → lidM (a , s) _)))

  get : T S
  get s = retM (s , s)

  put : S → T S
  put s′ s = retM (s , s′)

module MaybeT {M : Set → Set} (m : Monad M) where
  open Monad m using () renaming
    (_≈_ to _≈M_; ≈-refl to reflM; ≈-sym to symM; ≈-trans to transM;
     return to retM; _>>=_ to _>>=M_; >>=-cong to congM;
     left-identity to lidM; right-identity to ridM; associativity to assocM)

  T : Set → Set
  T A = M (Maybe A)

  -- Continue with f after a success, and propagate a failure.
  next : ∀ {A B : Set} → (A → T B) → Maybe A → T B
  next f (just a) = f a
  next f nothing  = retM nothing

  monad : Monad T
  monad = record
    { _≈_ = _≈M_ ; ≈-refl = reflM ; ≈-sym = symM ; ≈-trans = transM
    ; return = λ a → retM (just a)
    ; _>>=_ = λ p f → p >>=M next f
    ; >>=-cong = λ p≈q f≈g →
        congM p≈q λ { (just a) → f≈g a ; nothing → reflM }
    ; left-identity = λ a f → lidM (just a) _
    ; right-identity = λ p →
        transM (congM reflM λ { (just a) → reflM ; nothing → reflM }) (ridM p)
    ; associativity = λ p f g →
        transM (assocM p _ _)
               (congM reflM λ { (just a) → reflM ; nothing → lidM nothing _ })
    }

  fail : ∀ {A} → T A
  fail = retM nothing

  -- Failure is a left zero: nothing after it runs.
  fail-zero : ∀ {A B} (f : A → T B) → Monad._≈_ monad (_>>=_ monad fail f) fail
  fail-zero f = lidM nothing _

------------------------------------------------------------------------
-- An interpreter written against the stack MaybeT (State Nat)
--
-- Division can fail, and every operation is counted in the state.

data Expr : Set where
  num       : Nat → Expr
  _⊕_ _⊘_   : Expr → Expr → Expr

infixl 6 _⊕_
infixl 7 _⊘_

module Interp where
  open MaybeT (state {Nat}) public

  _>>_ : ∀ {A B} → T A → (A → T B) → T B
  _>>_ = _>>=_ monad

  ok : ∀ {A} → A → T A
  ok = return monad

  tick : T Nat
  tick n = just n , suc n

  divide : Nat → Nat → T Nat
  divide a zero    = fail
  divide a (suc b) = ok (div-helper 0 b a b)

  eval : Expr → T Nat
  eval (num n) = ok n
  eval (a ⊕ b) = eval a >> λ x → eval b >> λ y → tick >> λ _ → ok (x + y)
  eval (a ⊘ b) = eval a >> λ x → eval b >> λ y → tick >> λ _ → divide x y

open Interp using (eval)

-- (7 + 5) / 4 = 3, after two operations.
evaluates : eval ((num 7 ⊕ num 5) ⊘ num 4) 0 ≡ (just 3 , 2)
evaluates = refl

-- Dividing by zero fails, but the steps taken so far are still counted.
fails : eval (num 1 ⊕ (num 6 ⊘ (num 2 ⊘ num 3))) 0 ≡ (nothing , 2)
fails = refl

-- The list monad enumerates choices.
pairs : _>>=_ list (1 ∷ 2 ∷ []) (λ a → _>>=_ list (10 ∷ 20 ∷ []) λ b → a + b ∷ [])
      ≡ 11 ∷ 21 ∷ 12 ∷ 22 ∷ []
pairs = refl

-- The writer monad records a log.
logged : _>>=_ writer (tell 1) (λ _ → _>>=_ writer (tell 2) λ _ → tell 3)
       ≡ (0 , 1 ∷ 2 ∷ 3 ∷ [])
logged = refl
