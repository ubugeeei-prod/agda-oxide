let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should preserve a hidden binder in a nested lambda operand" (fun () ->
      let source arguments =
        {|
Env : Set
Env = {index : ℕ} → index ≡ index → ℕ

extend : ℕ → ℕ → Env
extend x y {index} _ = y

apply : {A B : Set} (f : A → B) {a b : A} → a ≡ b → f a ≡ f b
apply f refl = refl

lift : {g h : Env → ℕ} → g ≡ h →
       (λ (x y : ℕ) → g (extend x y)) ≡ (λ x y → h (extend x y))
lift p = apply (λ f x y → f (extend |}
        ^ arguments ^ ")) p\n"
      in
      accepts (source "x y");
      accepts (source "x _");
      rejects (source "x zero") "!=<";
      rejects (source "_ y") "unsolved metavariable");
  it "should infer a wrapped function's domain before matching its argument"
    (fun () ->
      let source first second =
        Printf.sprintf
          {|
open import Agda.Builtin.Maybe using (Maybe; just)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool)
postulate
  _<$>_ : {A B : Set} → (A → B) → Maybe A → Maybe B
  _⊛_ : {A B : Set} → Maybe (A → B) → Maybe A → Maybe B
  case_of_ : {A B : Set} → A → (A → B) → B
infixl 4 _<$>_ _⊛_
test : (x y z : Bool) → Maybe (x ≡ y) → Maybe (y ≡ z) → Maybe (x ≡ z)
test x y z p q =
  (λ a b → case %s of λ { refl → case %s of λ { refl → refl } }) <$> p ⊛ q
|}
          first second
      in
      accepts ~bare:true (source "a" "b");
      accepts ~bare:true (source "b" "a");
      rejects ~bare:true (source "a" "a") "!=<");
  it "should expose a record field's arguments from the target parameter"
    (fun () ->
      let source body =
        Printf.sprintf
          {|{-# OPTIONS --without-K --safe #-}
module test where
open import Agda.Builtin.Bool using (Bool; true; false)

open import Agda.Builtin.Sigma using (Σ; _,_)

record Ops : Set₁ where
  field Arrow : Set → Set → Set
open Ops using (Arrow)
record Raw (C : Ops) : Set₁ where
  field f : {X : Set} → Arrow C X (Σ Bool (λ _ → X))
record Box (C : Ops) : Set₁ where
  field raw : Raw C
wrap : (C : Ops) → Raw C → Box C
wrap C r = record { raw = r }
rel : Ops
rel = record { Arrow = λ X Y → X → Y → Bool }

test : Box rel
test = wrap _ record { f = λ { %s } }
|}
          body
      in
      accepts ~bare:true (source "x (y , _) → y");
      rejects ~bare:true (source "x (y , _) → x") "!=< Bool";
      rejects ~bare:true
        (source "x (true , _) → true")
        "incomplete pattern matching");
  it "should use the inverse target before projecting a pattern binder"
    (fun () ->
      let source body =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Equality using (_≡_; refl)

record Inverse {A B : Set} (f : A → B) : Set where
  field
    from : B → A
    law : ∀ y → f (from y) ≡ y

pack : {A B : Set} {f : A → B} (g : B → A) →
  (∀ y → f (g y) ≡ y) → Inverse f
pack g p = record { from = g ; law = p }

swap : {A : Set} {P : A → Set} →
  Σ (Σ A (λ _ → A)) (λ z → P (fst z)) → Σ A (λ _ → Σ A P)
swap ((x , y) , p) = y , x , p

self : {A : Set} (x : A) → x ≡ x
self _ = refl

sample : {A : Set} {P : A → Set} → Inverse (swap {A} {P})
sample = pack (λ (y , x , p) → %s) self
|}
          body
      in
      accepts ~bare:true (source "(x , y) , p");
      accepts ~bare:true (source "(x , y) , _");
      rejects ~bare:true (source "(y , x) , p") "!=<";
      rejects ~bare:true (source "(x , x) , p") "!=<");
  it "should check inverse laws after the maps of a singleton record" (fun () ->
      let source ?(carrier = "⊤") ?(proof = "refl") projection =
        Printf.sprintf
          {|{-# OPTIONS --without-K --safe #-}
module test where
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; false; true)

record Iso (A B : Set) : Set where
  field
    to : A → B
    from : B → A
    section : ∀ y → to (from y) ≡ y
    retraction : ∀ x → from (to x) ≡ x

pack : {A B : Set} (f : A → B) (g : B → A) →
  (∀ y → f (g y) ≡ y) → (∀ x → g (f x) ≡ x) → Iso A B
pack f g p q = record { to = f ; from = g ; section = p ; retraction = q }

record Opaque : Set where
  no-eta-equality
  constructor box

sample : Iso (Σ %s (λ _ → %s)) %s
sample = pack %s (λ x → x , x) (λ _ → refl) (λ _ → %s)
|}
          carrier carrier carrier projection proof
      in
      accepts ~bare:true (source "fst");
      accepts ~bare:true (source "snd");
      rejects ~bare:true (source ~carrier:"Bool" "fst") "!=<";
      rejects ~bare:true (source ~carrier:"Opaque" "fst") "!=<";
      rejects ~bare:true (source ~proof:"_" "fst") "unsolved metavariable");
  it "should check both map domains before specializing a family over unit"
    (fun () ->
      let source goal =
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤; tt)

data Sum (A B : Set) : Set where
  left : A → Sum A B
  right : B → Sum A B

map : {A B X Y : Set} → (A → X) → (B → Y) → Sum A B → Sum X Y
map f g (left x) = left (f x)
map f g (right y) = right (g y)

id : {A : Set} → A → A
id x = x

get : {B : ⊤ → Set} (x : ⊤) → Σ ⊤ B → B x
get tt p = snd p

goal : (B : ⊤ → Set) → Sum Nat (Σ ⊤ B) → Set
goal B s = |}
        ^ goal ^ "\n"
      in
      accepts ~bare:true (source "left zero ≡ (map id (get tt)) (id s)");
      accepts ~bare:true (source "left zero ≡ map id (get tt) (id s)");
      rejects ~bare:true
        (source "left zero ≡ (map id (get zero)) (id s)")
        "Nat !=< ⊤";
      rejects ~bare:true (source "left tt ≡ (map id (get tt)) (id s)") "!=<";
      rejects ~bare:true (source "left zero ≡ (map id (get tt)) (id tt)") "!=<";
      rejects ~bare:true
        (source "left _ ≡ (map id (get tt)) (id s)")
        "unsolved metavariable");
  it "should learn a hidden lambda domain from the application result"
    (fun () ->
      let source ?(unit = "record Unit : Set where\n  constructor star")
          ?(domain = "Unit") proof =
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
%s
Emb : {A B : Set} → (A → B) → Set
Emb {A} f = (x y : A) → f x ≡ f y → x ≡ y
Inj : {A B : Set} → (A → B) → Set
Inj {A} f = {x y : A} → f x ≡ f y → x ≡ y
lift : {A B : Set} {f : A → B} → Inj f → Emb f
lift p x y = p
point : %s → Nat
point _ = zero
test : Emb point
test = lift (%s)
|}
          unit domain proof
      in
      let proof = "λ p → refl" in
      accepts ~bare:true
        (source proof
       ^ "reduction : test star star refl ≡ refl\nreduction = refl\n");
      accepts ~bare:true (source "λ {x y} p → refl");
      rejects ~bare:true (source ~domain:"Nat" proof) "!=<";
      rejects ~bare:true
        (source
           ~unit:
             "record Unit : Set where\n  no-eta-equality\n  constructor star"
           proof)
        "!=<";
      rejects ~bare:true (source "λ p → p") "!=<";
      rejects ~bare:true (source "λ p → _") "unsolved metavariable");
  it "should postpone an overloaded constructor with an instance argument"
    (fun () ->
      (* One candidate takes an instance argument. Inside the lambda the
         expected type is still unknown, and the goal decides it later. *)
      let source carrier body =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
data A : Set where
  c : A → A
  z : A
data Ok : Set where
  instance ok : Ok
data B : Set where
  c : ⦃ _ : Ok ⦄ → B → B
  z : B
cong : {X Y : Set} (f : X → Y) {x y : X} → x ≡ y → f x ≡ f y
cong f refl = refl
test : (x : %s) → c x ≡ c x
test x = cong (λ v → %s) refl
|}
          carrier body
      in
      accepts ~bare:true (source "A" "c v");
      accepts ~bare:true (source "B" "c v");
      rejects ~bare:true (source "A" "c (c v)") "!=< c x";
      rejects ~bare:true (source "B" "c (c v)") "!=< c ok x");
  it "should insert hidden arguments once a blocked result type unfolds"
    (fun () ->
      let source ?(use = "Sem fun") code =
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_)
data Ty : Set where
  nat fun : Ty
data Code : Ty → Set where
  cn : Code nat
  cf : Code fun
Sem : Ty → Set
Sem nat = Nat
Sem fun = ∀ {n : Nat} → n ≡ n → Nat
ev : ∀ {t} → Code t → Sem t
ev {nat} c = zero
ev {fun} c = λ _ → zero
use : %s → Nat
use f = zero
test : Code %s → Nat
test k = use (ev k)
|}
          use code
      in
      accepts ~bare:true (source "fun");
      rejects ~bare:true (source "nat") "Nat !=< n ≡ n → Nat";
      rejects ~bare:true (source ~use:"(Nat → Nat)" "fun") "!=< Nat → Nat");
  it "should check a recursive premise at the hidden index fixed by the result"
    (fun () ->
      let source tail head proof =
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

data Fin : Nat → Set where
  z : ∀ {n} → Fin (suc n)
  s : ∀ {n} → Fin n → Fin (suc n)
data T (n : Nat) : Set where
  var : Fin n → T n
  c : T n
data Ctx : Nat → Set where
  ε : Ctx zero
  ext : ∀ {n} → Ctx n → T n → Ctx (suc n)
Sub : Nat → Nat → Set
Sub m n = Fin n → T m
cons : ∀ {m n} → Sub m n → T m → Sub m (suc n)
cons σ t z = t
cons σ t (s i) = σ i
tail : ∀ {m n} → Sub m (suc n) → Sub m n
tail σ i = σ (s i)
head : ∀ {m n} → Sub m (suc n) → T m
head σ = σ z

data Well {m : Nat} (Δ : Ctx m) : ∀ {n} → Sub m n → Ctx n → Set where
  first : ∀ {σ} → Well Δ σ ε
  extend : ∀ {n} {Γ : Ctx n} {A : T n} {σ : Sub m (suc n)} →
    Well Δ (tail σ) Γ → head σ ≡ c → Well Δ σ (ext Γ A)

test : ∀ {n} {Γ : Ctx n} {u : T n} → Well Γ var Γ → Well Γ (cons %s %s) (ext Γ u)
test i = extend i %s
|}
          tail head proof
      in
      accepts ~bare:true (source "var" "c" "refl");
      rejects ~bare:true (source "(λ _ → c)" "c" "refl") "!=< Well";
      rejects ~bare:true (source "var" "u" "refl") "!=< u ≡ c";
      rejects ~bare:true (source "var" "c" "_") "unsolved metavariable");
  it "should map equality endpoints before checking the transitivity proof"
    (fun () ->
      let prefix =
        {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
data Wk : Set where
  id : Wk
  step : Wk → Wk
wkVar : Wk → Nat → Nat
wkVar id x = x
wkVar (step ρ) x = suc (wkVar ρ x)
data T : Set where
  var : Nat → T
  c : T
wk : Wk → T → T
wk ρ (var x) = var (wkVar ρ x)
wk ρ c = c
Sub : Set
Sub = Nat → T
subst : Sub → T → T
subst σ (var x) = σ x
subst σ c = c
cmp : Sub → Wk → Sub
cmp σ ρ x = σ (wkVar ρ x)
subwk : {σ : Sub} {ρ : Wk} (t : T) → subst σ (wk ρ t) ≡ subst (cmp σ ρ) t
subwk (var x) = refl
subwk c = refl
single : T → Sub
single u zero = u
single u (suc n) = var n
substId : (t : T) → subst var t ≡ t
substId (var n) = refl
substId c = refl
data Box : Set where
  box : T → Box
trans : {x y z : T} → x ≡ y → y ≡ z → x ≡ z
trans refl e = e
cong : {A B : Set} (f : A → B) {a b : A} → a ≡ b → f a ≡ f b
cong f refl = refl
|}
      in
      let source ?(result = "t") ?(proof = "substId t") f =
        prefix
        ^ Printf.sprintf
            {|
example : (u t : T) → box (subst (single u) (wk (step id) t)) ≡ box %s
example u t = cong %s (trans (subwk t) (%s))
|}
            result f proof
      in
      accepts ~bare:true (source "box");
      accepts ~bare:true (source "(λ x → box x)");
      accepts ~bare:true (source "(let g = box in g)");
      rejects ~bare:true (source ~result:"u" "box") "!=<";
      rejects ~bare:true (source ~proof:"substId u" "box") "!=<";
      rejects ~bare:true (source ~proof:"_" "box") "unsolved metavariable";
      rejects ~bare:true
        (prefix
       ^ {|
k : T → Box
k _ = box c
example : (u t : T) → box c ≡ box c
example u t = cong k (trans (subwk t) (substId t))
|}
        )
        "unsolved metavariable: this implicit argument cannot be inferred");
  it "should infer an indexed motive before checking the path operands"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source index level point =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data S : Set where
  base : S
data T : Set where
  base : T
data Susp (A : Set) : Set where
  north south : Susp A
  merid : A → north ≡ south
data Box (A : Set) (n : Nat) : Set where
  pack : A → Box A n
record U : Set where
  constructor unit
Tr : Nat → Set → Set
Tr zero A = U
Tr (suc n) A = Box A n
inc : {A : Set} {n : Nat} → A → Tr n A
inc {n = zero} x = unit
inc {n = suc n} x = pack x
refl : ∀ {A : Set} {x : A} → x ≡ x
refl {x = x} _ = x
cong : ∀ {A : Set} {B : A → Set} {x y : A} (f : (z : A) → B z)
       (p : x ≡ y) → PathP (λ i → B (p i)) (f x) (f y)
cong f p i = f (p i)
open import Agda.Primitive.Cubical
_∙_ : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
(p ∙ q) i = primHComp (λ j → λ { (i = i0) → p i0 ; (i = i1) → q j }) (p i)
_∗_ : S → S → S
base ∗ b = b
right : (x : S) → x ∗ base ≡ x
right base i = base
Sn : Nat → Set
Sn zero = S
Sn (suc n) = Susp (Sn n)
pt : (n : Nat) → Sn n
pt zero = base
pt (suc n) = north
module M
  (wedge : (n m : Nat) {A : Sn n → Sn m → Set}
         → (g : (y : Sn m) → A (pt n) y) → (f : (x : Sn n) → A x (pt m))
         → (g (pt m) ≡ f (pt n))
         → (x : Sn n) (y : Sn m) → A x y)
  (sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x)
  (lUnit : ∀ {A : Set} {x y : A} (p : x ≡ y) → p ≡ (refl ∙ p))
  (rUnit : ∀ {A : Set} {x y : A} (p : x ≡ y) → p ≡ (p ∙ refl))
  (rCancel : ∀ {A : Set} {x y : A} (p : x ≡ y) → (p ∙ sym p) ≡ refl)
  (l : {A : Set} {x : A} (p : x ≡ x) (P : refl ≡ p)
      → lUnit p ∙ cong (_∙ p) P ≡ refl ∙ (rUnit p ∙ cong (p ∙_) P)) where
  σ : S → _≡_ {A = Susp S} north north
  σ x = merid x ∙ sym (merid base)
  test : (x y : S) → _≡_ {A = _≡_ {A = Tr |}
        ^ level
        ^ {| (Susp S)} _ _}
         (cong inc (σ (x ∗ y))) (cong inc (σ x) ∙ cong inc (σ y))
  test = wedge |}
        ^ index
        ^ {| _ (λ y → lUnit _ ∙ cong (_∙ cong inc (σ y))
                        (cong (cong inc) (sym (rCancel (merid base)))))
       (λ x → (λ i → cong inc (σ (right x i))) ∙ (rUnit _ ∙ cong (cong inc (σ x) ∙_)
                        (cong (cong inc) (sym (rCancel (merid |}
        ^ point
        ^ {|))))))
       (l (cong inc (σ base)) (cong (cong inc) (sym (rCancel (merid base)))))
|}
      in
      accepts ~bare:true ~options (source "_" "4" "base");
      rejects ~bare:true ~options (source "1" "4" "base") "!=<";
      rejects ~bare:true ~options (source "_" "4" "T.base") "!=<";
      rejects ~bare:true ~options (source "_" "_" "base")
        "ambiguous constructor");
  it "should check a delayed operation before specializing it to one input"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source product assoc laws =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path
make : {X : Set} (e : X) (op : X → X → X) →
    ((x y z : X) → op x (op y z) ≡ op (op x y) z) →
    ((x : X) → op x e ≡ x) → ((x : X) → op e x ≡ x) → X
make e op a r l = e
record Laws (A : Set) : Set₁ where
  field
    e : A
    op : A → A → A
    assoc : (x y z : A) → op x (op y z) ≡ op (op x y) z
    right : (x : A) → op x e ≡ x
    left : (x : A) → op e x ≡ x
    S : A → Set
    unit : S e
    mul : {x y : A} → S x → S y → S (op x y)
    lift : {x y : Σ A S} → fst x ≡ fst y → x ≡ y
module M (A : Set) (L : Laws A) where
  open Laws L
  test : Σ A S
  test =
    let e' = e , unit
        f = λ where (m , p) (n , q) → |}
        ^ product ^ "\n        a = λ x y z → lift (" ^ assoc
        ^ {|)
        r = λ x → lift (right (fst x))
        l = λ x → lift (left (fst x))
    in make e' f a |}
        ^ laws ^ "\n"
      in
      let product = "op m n , mul p q" in
      let assoc = "assoc (fst x) (fst y) (fst z)" in
      accepts ~bare:true ~options (source product assoc "r l");
      accepts ~bare:true ~options
        (source "op n m , mul q p"
           "λ i → assoc (fst z) (fst y) (fst x) (primINeg i)" "l r");
      rejects ~bare:true ~options (source product assoc "r r") "!=<";
      rejects ~bare:true ~options
        (source product "assoc (fst y) (fst x) (fst z)" "r l")
        "!=<";
      rejects ~bare:true ~options (source "op m n , mul q p" assoc "r l") "!=<";
      rejects ~bare:true ~options
        (source "op m n , _" assoc "r l")
        "unsolved metavariable");
  it "should infer a record parameter before checking a copattern lambda"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source parameter proof =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
module M (C : Set) (G : C → Set) where
  record R (c hidden : C) : Set where
    field
      fun : G c
      coh : fun ≡ fun
  open R
  postulate
    P : Set → Set
    retract : {A : Set} (c : C) {B : Set}
              (f : A → B) (g : B → A) → ((x : A) → g (f x) ≡ x) → P B → P A
    hyp : (c : C) → P (Σ (G c) λ x → x ≡ x)
  test : (c : C) → P (R c |}
        ^ parameter
        ^ {|)
  test c = retract c {B = Σ (G c) λ x → x ≡ x}
      (λ x → λ where .fst → x .fun; .snd → x .|}
        ^ proof
        ^ {|)
      (λ s → λ where .fun → s .fst; .coh → s .snd)
      (λ x i → x) (hyp c)
|}
      in
      accepts ~bare:true ~options (source "c" "coh");
      rejects ~bare:true ~options (source "_" "coh") "unsolved metavariable";
      rejects ~bare:true ~options (source "c" "fun") "!=<");
  it "should learn a hidden binder's instance fields from the final map"
    (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let source test =
        {|open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data Tag : Set where
  fn other : Tag
instance
  selected : Tag
  selected = fn
El : Tag → Set
El fn = Nat → Nat
El other = Nat → Nat
pick : {{t : Tag}} → El t
pick {{fn}} = suc
pick {{other}} = suc
record Source : Set where
  field {{choice}} : Tag
wrap : {Z : Set} → ({z : Z} → Nat) → (k : Z → Nat) → (z : Z) → k z ≡ k z
wrap h k z = refl
|}
        ^ test
      in
      let test body =
        source ("test : (z : Nat) → z ≡ z\ntest = " ^ body ^ "\n")
      in
      accepts ~bare:true ~options (test "wrap (pick 2) (λ x → x)");
      rejects ~bare:true ~options (test "wrap (pick suc) (λ x → x)") "!=<";
      rejects ~bare:true ~options (test "wrap (pick 2) (λ x → suc x)") "!=<";
      rejects ~bare:true ~options
        (source "test : (z : Source) → 0 ≡ 0\ntest = wrap (pick 2) (λ x → 0)\n")
        "is not a function type");
  it "should infer the middle universe after hidden arguments in a chain"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let chain first middle final =
        {|open import Agda.Primitive
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
infixr 0 _⟨_⟩_
infix 4 _∼_
_∼_ : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
X ∼ Y = Σ (X → Y) (λ _ → Y → X)
_⟨_⟩_ : ∀ {a b c} (X : Set a) {Y : Set b} {Z : Set c} → X ∼ Y → Y ∼ Z → X ∼ Z
_ ⟨ (f , g) ⟩ (h , k) = (λ x → h (f x)) , (λ z → g (k z))
sym : ∀ {a} {X : Set a} {x y : X} → x ≡ y → y ≡ x
sym refl = refl
turn : ∀ {a} {X : Set a} {x y : X} → (x ≡ y) ∼ (y ≡ x)
turn = sym , sym
last : ∀ {a} {X Y : Set a} → (X ∼ Y) ∼ (Y ∼ X)
last = (λ p → snd p , fst p) , (λ p → snd p , fst p)
done : ∀ {a} (X : Set a) → X ∼ X
done _ = (λ x → x) , (λ x → x)
test : ∀ {a} (X P : Set a) → (X ≡ P) ∼ (X ∼ P) → (P ≡ X) ∼ (P ∼ X)
test X P next = (P ≡ X) ⟨ |}
        ^ first ^ " ⟩ (X ≡ P) ⟨ " ^ middle ^ " ⟩ (X ∼ P) ⟨ last ⟩ done ("
        ^ final ^ ")\n"
      in
      accepts ~bare:true ~options (chain "turn" "next" "P ∼ X");
      rejects ~bare:true ~options (chain "next" "next" "P ∼ X") "!=<";
      rejects ~bare:true ~options (chain "turn" "turn" "P ∼ X") "!=<";
      rejects ~bare:true ~options (chain "turn" "next" "X ∼ P") "!=<";
      rejects ~bare:true ~options
        (chain "turn" "_" "P ∼ X")
        "unsolved metavariable");
  it "should get a lambda's hidden input from a later equality proof" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let prefix =
        {|open import Agda.Builtin.Equality
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
ap : {X Y : Set} (h : X → Y) {x y : X} → x ≡ y → h x ≡ h y
ap h refl = refl
|}
      in
      let source body result =
        prefix
        ^ {|one : {X : Set} {A : X → Set} {f g : {x : X} → A x}
    → (λ {x} → f {x}) ≡ g → (x : X) → |}
        ^ result ^ "\none {X} {A} {f} {g} p x = ap (λ h → h " ^ body ^ ") p\n"
      in
      let forward body = source body "f {x} ≡ g {x}" in
      accepts ~bare:true ~options (forward "{x}");
      accepts ~bare:true ~options (forward "{x = x}");
      accepts ~bare:true ~options
        (prefix
       ^ {|one : {X : Set} {A : X → Set} {f g : {{x : X}} → A x}
    → (λ {{x}} → f {{x}}) ≡ g → (x : X) → f {{x}} ≡ g {{x}}
one {X} {A} {f} {g} p x = ap (λ h → h {{x}}) p
|}
        );
      rejects ~bare:true ~options (forward "{true}") "Bool !=< X";
      rejects ~bare:true ~options (forward "{bad = x}") "is not a function type";
      rejects ~bare:true ~options (source "{x}" "g {x} ≡ f {x}") "!=<";
      rejects ~bare:true ~options
        (prefix
       ^ {|wrong : {n m : Nat} → n ≡ m → n ≡ m
wrong p = ap (λ h → h {0}) p
|})
        "is not a function type")
