let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "heads" @@ fun it ->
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
        "is not a function type");
  it "should infer the motive before inserting a base case's hidden arguments"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source result =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
data One : Set where
  point : One
elim : {P : One → Set} → P point → (x : One) → P x
elim d point = d
base : {A : Set} {a b : A} → Nat → a ≡ b → a ≡ b
base n p = p
lemma : One → {a b : Nat} → Nat → a ≡ b → |}
        ^ result ^ "\nlemma = elim base\n"
      in
      accepts ~bare:true ~options (source "a ≡ b");
      rejects ~bare:true ~options (source "b ≡ a") "!=<");
  it "should infer nested motives before specializing a partially applied base"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source result step =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
data One : Set where
  point : One
J>_ : {P : One → Set} → P point → (x : One) → P x
(J> d) point = d
infix 10 J>_
base : Nat → {a b : Nat} → Nat → a ≡ b → a ≡ b
base m n p = p
lemma : One → One → {a b : Nat} → Nat → a ≡ b → |}
        ^ result ^ "\nlemma = J> (J> base " ^ step ^ ")\n"
      in
      accepts ~bare:true ~options (source "a ≡ b" "0");
      rejects ~bare:true ~options (source "b ≡ a" "0") "!=<";
      rejects ~bare:true ~options (source "a ≡ b" "point") "!=<");
  it "should preserve applied steps across a universe join" (fun () ->
      accepts ~bare:true ~options:"{-# OPTIONS --safe --without-K #-}\n"
        {|open import Agda.Primitive
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
infixr 0 _⟨_⟩_
infix 4 _∼_
_∼_ : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
X ∼ Y = Σ (X → Y) (λ _ → Y → X)
_⟨_⟩_ : ∀ {a b c} (X : Set a) {Y : Set b} {Z : Set c} → X ∼ Y → Y ∼ Z → X ∼ Z
_ ⟨ (f , g) ⟩ (h , k) = (λ x → h (f x)) , (λ z → g (k z))
record Lift (b : Level) {a} (X : Set a) : Set (a ⊔ b) where
  constructor up
  field down : X
done : ∀ {a} (X : Set a) → X ∼ X
done _ = (λ x → x) , (λ x → x)
turn : ∀ {a b} {X : Set a} {Y : Set b} → X ∼ Y → Y ∼ X
turn (f , g) = g , f
cast : ∀ {a} (X Y : Set a) → X ≡ Y → X ∼ Y
cast X .X refl = done X
test : ∀ {a b} (F : Level → Level) (A : ∀ {i} → Set i → Set (F i))
       (lift : ∀ {i j} (Z : Set i) → A Z ∼ A (Lift j Z))
       (X : Set a) (Y : Set b) → A (Lift b X) ≡ A (Lift a Y) → A X ∼ A Y
test {a} {b} F A lift X Y q =
  A X ⟨ lift X ⟩
  A (Lift b X) ⟨ cast (A (Lift b X)) (A (Lift a Y)) q ⟩
  A (Lift a Y) ⟨ turn (lift Y) ⟩ done (A Y)
|});
  it "should infer a nested lambda's argument from a later operand" (fun () ->
      let functions =
        {|
open import Agda.Builtin.Nat
data Box (A : Set) : Set where
  box : A → Box A
map : {A B : Set} → (A → B) → Box A → Box B
map f (box x) = box (f x)
apply : {A B : Set} → (A → B) → A → B
apply f x = f x
|}
      in
      let hidden body =
        functions
        ^ {|
open import Agda.Builtin.Equality
run : Box ({n : Nat} → n ≡ zero → Nat) → Box Nat
run q = apply (map (λ p → |}
        ^ body ^ ")) q\n"
      in
      accepts ~bare:true (hidden "p refl");
      rejects ~bare:true (hidden "p {suc zero} refl") "1 ≡ 1 !=< 1 ≡ 0";
      rejects ~bare:true (hidden "p _") "unsolved metavariable";
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let lift body =
        functions
        ^ {|
open import Agda.Builtin.Cubical.Path
lift : (x y : Nat) → Box (x ≡ y) → Box (suc x ≡ suc y)
lift x y q = apply (map (λ p i → |}
        ^ body ^ ")) q\n"
      in
      accepts ~bare:true ~options (lift "suc (p i)");
      rejects ~bare:true ~options (lift "suc y") "suc y != suc x";
      rejects ~bare:true ~options (lift "suc x") "suc x != suc y");
  it "should infer a copattern inside a pair from the outer constructor index"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let family body =
        {|
open import Agda.Builtin.Sigma
record R (A : Set) : Set where
  no-eta-equality
  field force : A
open R

data Witness : Bool → Set where
  witness : (x : Bool) → Witness x

data Family : (Bool → R Bool) → Set where
  pack : ∀ {f} → (Σ Bool λ _ → (b : Bool) → R (Witness (force (f b)))) → Family f

wrap : Bool → R Bool
wrap b .force = b

test : (g : Bool → Bool) → Family (λ b → wrap (g b))
test g = pack (true , λ where b .force → |}
        ^ body ^ ")\n"
      in
      accepts ~options
        (family "witness (g _)"
       ^ {|
view : ∀ {f} → Family f → (b : Bool) → Witness (force (f b))
view (pack (_ , p)) b = force (p b)

computes : (g : Bool → Bool) (b : Bool) → view (test g) b ≡ witness (g b)
computes g b = refl
|}
        );
      rejects ~options (family "witness (g true)") "!=<";
      rejects ~options
        (family "witness ((λ _ → g b) _)")
        "unsolved metavariable");
  it "should infer a dependent pair from the next type in a reasoning chain"
    (fun () ->
      let chain index result =
        {|
open import Agda.Builtin.Sigma

record Box : Set where
  field n : ℕ
        refln : n ≡ n
open Box

record Arrow (A B : Set) : Set where
  constructor arr
  field run : A → B
open Arrow

infixr 0 _⟨_⟩_
_⟨_⟩_ : {B C : Set} → (A : Set) → Arrow A B → Arrow B C → Arrow A C
_ ⟨ p ⟩ q = arr λ a → run q (run p a)

family : Σ ℕ (λ _ → ℕ) → Set
family (n , _) = Σ ℕ (λ m → m ≡ n)

test : Arrow Box ℕ
test = Box ⟨ arr (λ e → (|}
        ^ index
        ^ {| , n e) , n e , refln e) ⟩
       Σ (Σ ℕ (λ _ → ℕ)) family ⟨ arr (λ p → fst (fst p)) ⟩
       arr (λ n → |}
        ^ result ^ ")\n"
      in
      accepts
        (chain "n e" "n"
       ^ "works : (x : Box) → run test x ≡ n x\nworks x = refl\n");
      rejects (chain "suc (n e)" "n") "!=<";
      rejects (chain "n e" "refl") "!=<");
  it "should share enclosing parameters when a postfix field infers its record"
    (fun () ->
      let fields =
        {|
module _ (A : Set) (x : A) where
  record R (B : Set) : Set where
    field
      value : B
      proof : x ≡ x
  open R
|}
      in
      let read body =
        fields ^ "  read : ∀ r → r .value ≡ zero → ℕ\n  read r _ = " ^ body
        ^ "\n"
      in
      accepts (read "r .value");
      rejects (read "x") "A !=< Nat";
      rejects
        (fields ^ "  read : ∀ r → r .proof ≡ refl → ℕ\n  read r _ = zero\n")
        "unsolved metavariable");
  it "should allow erased variables and definitions only in compile-time mode"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      accepts ~options
        {|
@0 spec : ℕ → ℕ
spec n = n

keep : (@0 n : ℕ) → (@0 m : ℕ) → ℕ
keep n m = 0

pass : (@0 n : ℕ) → ℕ
pass n = keep n (spec n)

implicit : {@0 n : ℕ} → ℕ
implicit {n} = keep n 0

typed : (@0 n : ℕ) → n ≡ n → ℕ
typed n p = 0
|};
      rejects ~options "leak : (@0 n : ℕ) → ℕ\nleak n = n\n"
        "[VariableIsErased]";
      rejects ~options "@0 spec : ℕ\nspec = 0\n\nrun : ℕ\nrun = spec\n"
        "[DefinitionIsErased]";
      (* An inferred argument of a function that is not erased cannot use an
         erased variable either. *)
      rejects ~options
        "id : {A : Set} → A → A\nid x = x\n\nf : (@0 n : ℕ) → ℕ\nf n = id n\n"
        "[VariableIsErased]";
      rejects "f : @0 ℕ → ℕ\nf _ = 0\n" "[AttributeKindNotEnabled]");
  let vec =
    {|
data Vec (A : Set) : ℕ → Set where
  [] : Vec A zero
  _∷_ : {n : ℕ} → A → Vec A n → Vec A (suc n)
|}
  in

  let reflects =
    {|
if_then_else_ : {A : Set₁} → Bool → A → A → A
if true then a else b = a
if false then a else b = b
data Reflects {a : Level} (A : Set a) : Bool → Set a where
  ofʸ : A → Reflects A true
  ofⁿ : (A → ⊥) → Reflects A false
of : ∀ {A : Set} {b} → if b then A else (A → ⊥) → Reflects A b
of {b = false} ¬a = ofⁿ ¬a
of {b = true} a = ofʸ a
|}
  in
  it "should ensure that the innermost binding of a name wins" (fun () ->
      accepts
        {|
x : ℕ
x = 1
inner : ℕ → ℕ
inner x = x
a : inner 5 ≡ 5
a = refl
shadowed : (λ (x : Bool) → x) true ≡ true
shadowed = refl
nested : (λ (y : ℕ) → λ (y : Bool) → y) 0 false ≡ false
nested = refl
|};
      (* A let-bound definition shadows a variable … *)
      accepts "f : ℕ → ℕ\nf n = let n = 7 in n\na : f 0 ≡ 7\na = refl\n";
      (* … and so does a variable of a local function. *)
      accepts
        {|
f : ℕ → ℕ
f n = g 1
  where
  g : ℕ → ℕ
  g n = n
a : f 0 ≡ 1
a = refl
|});
  it "should ensure that constructors are resolved by the expected type"
    (fun () ->
      let overloaded =
        {|
data Colour : Set where
  red green : Colour
data Light : Set where
  red amber : Light
|}
      in
      accepts (overloaded ^ "c : Colour\nc = red\nl : Light\nl = red\n");
      accepts (overloaded ^ "c : List Colour\nc = red ∷ green ∷ []\n");
      rejects (overloaded ^ "bad = red\n") "ambiguous constructor";
      rejects (overloaded ^ "c : Colour\nc = amber\n") "!=<";
      rejects
        (overloaded ^ "c : ℕ\nc = red\n")
        "no constructor of this name builds");
  it "should resolve path constructors by their carrier and check both ends"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let prefix =
        {|
open import Agda.Builtin.Cubical.Path
data X (A : Set) : Set where
  left right : A → X A
  edge : (a : A) → left a ≡ right a
data Y (A : Set) : Set where
  first last : A → Y A
  edge : (a : A) → first a ≡ last a
data Box (A : Set) : Set where
  box : A → Box A
cong : {A B : Set} {x y : A} → (f : A → B) → x ≡ y → f x ≡ f y
cong f p i = f (p i)
|}
      in
      let through_box endpoint =
        prefix ^ "test : {A : Set} (a : A) → box (left a) ≡ box (" ^ endpoint
        ^ " a)\ntest a = cong box (edge a)\n"
      in
      accepts ~bare:true ~options (through_box "right");
      rejects ~bare:true ~options (through_box "left") "!=< PathP";
      accepts ~bare:true ~options
        (prefix ^ "test : {A : Set} (a : A) → left a ≡ right a\ntest = edge\n"));
  it "should infer a projected path from a congruence argument" (fun () ->
      let observe point =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma

cong : {A B : Set} {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
cong f p i = f (p i)

module _ {A : Set} (x : A) where
  Fibre = Σ A (λ y → x ≡ y)
  observe : (u v : Fibre) → u ≡ v → u .fst ≡ v .fst
  observe u v p = cong (λ t → t .snd |}
        ^ point ^ ") p\n"
      in
      accepts ~bare:true (observe "i1");
      rejects ~bare:true (observe "i0") "!=<");
  it "should wait for a later operand to determine an overloaded path"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let prefix =
        {|
open import Agda.Builtin.Cubical.Path
data X : Set where
  xl xr : X
  edge : xl ≡ xr
data Y : Set where
  yl yr : Y
  edge : yl ≡ yr
pick : {A : Set} {x y : A} → x ≡ y → A → Set₁
pick _ _ = Set
|}
      in
      let pick value =
        prefix ^ "test : Set₁\ntest = pick edge " ^ value ^ "\n"
      in
      accepts ~bare:true ~options (pick "xl");
      accepts ~bare:true ~options (pick "yr");
      rejects ~bare:true ~options (pick "_") "ambiguous constructor";
      rejects ~bare:true ~options
        (prefix ^ "test : xr ≡ xl\ntest = edge\n")
        "!=< PathP";
      rejects ~bare:true ~options
        (prefix ^ "data Z : Set where\n  z : Z\ntest : z ≡ z\ntest = edge\n")
        "no constructor of this name builds");
  it "should keep a path constructor when its last argument is a point"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source argument =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data D : Set where
  l r : Nat → D
  push : (n : Nat) → l n ≡ r n
data E (A B : Set) : Set where
  il : A → E A B
  ir : B → E A B
  push : ∀ x y → il x ≡ ir y
pack : ∀ {A : Set} {x y : A} → x ≡ y → A
pack {x = x} p = x
test : (n : Nat) → l n ≡ l n
test n i = pack (λ j → push |}
        ^ argument ^ " j)\n"
      in
      accepts ~bare:true ~options (source "n");
      rejects ~bare:true ~options (source "(suc n)") "!=<");
  it "should inspect the inner path of a square constructor" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      accepts ~bare:true ~options
        {|
open import Agda.Builtin.Cubical.Path
data X : Set where
  x : X
  square : _≡_ {A = x ≡ x} (λ _ → x) (λ _ → x)
data Y : Set where
  y : Y
  square : _≡_ {A = y ≡ y} (λ _ → y) (λ _ → y)
test : _≡_ {A = x ≡ x} (λ _ → x) (λ _ → x)
test = square
|});
  it "should infer an overloaded local constructor from later uses" (fun () ->
      let pairs =
        {|
infixr 4 _,_
record A : Set where
  constructor _,_
  field fst snd : ℕ
record B : Set where
  constructor _,_
  field fst snd : ℕ
use : A → ℕ
use = A.fst
useB : B → ℕ
useB = B.snd
|}
      in
      accepts
        (pairs
       ^ {|
first : ℕ → ℕ
first n = f
  where
  p = n , 1
  f = use p

second : ℕ → ℕ
second n = let p = 0 , n in useB p

both : ∀ n → first n ≡ second n
both n = refl
|}
        );
      rejects
        (pairs ^ "ok : ℕ\nok = 0\n  where\n  p = 0 , 1\n")
        "ambiguous constructor";
      rejects
        (pairs ^ "bad : ℕ\nbad = use p\n  where\n  p = 0 , true\n")
        "Bool !=< Nat";
      rejects
        (pairs ^ "bad : ℕ\nbad = use p + useB p\n  where\n  p = 0 , 1\n")
        "A !=< B");
  it "should use the result to infer hidden inputs of sections" (fun () ->
      let prefix =
        {|
data _⊎_ (A B : Set) : Set where
  left : A → A ⊎ B
  right : B → A ⊎ B

[_,_] : {A B : Set} {C : A ⊎ B → Set} →
        ((x : A) → C (left x)) → ((x : B) → C (right x)) →
        (x : A ⊎ B) → C x
[ f , g ] (left a) = f a
[ f , g ] (right b) = g b

infixr 9 _∘_
_∘_ : {A B C : Set} → (B → C) → (A → B) → A → C
(f ∘ g) x = f (g x)

module _ (P Q R : ℕ → Bool → Set) where
  lift : (∀ {x y} → P x y → Q x y) ⊎ (∀ {x y} → P x y → R x y) →
         ∀ {x y} → P x y → Q x y ⊎ R x y
  lift =
|}
      in
      let lift body = prefix ^ "    " ^ body ^ "\n" in
      accepts (lift "[ left ∘_ , right ∘_ ]");
      accepts (lift "[_,_] (left ∘_) (right ∘_)");
      accepts (lift "[ (λ f → left ∘ f) , (λ g → right ∘ g) ]");
      rejects (lift "[ right ∘_ , left ∘_ ]") "!=<";
      rejects (lift "[ _∘_ left , _∘_ right ]") "!=<");
  it "should check an overloaded constructor section after its result is known"
    (fun () ->
      let prefix =
        {|
data Numbers : Set where
  _∙_ : ℕ → ℕ → Numbers

data WithFlag : Set where
  _∙_ : Bool → ℕ → WithFlag

congruence : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
congruence f refl = refl
|}
      in
      accepts
        (prefix
       ^ {|
number-section : ∀ {x y : ℕ} → x ≡ y → _≡_ {A = Numbers} (3 ∙ x) (3 ∙ y)
number-section equality = congruence (3 ∙_) equality

compute : number-section {4} refl ≡ refl
compute = refl
|}
        );
      rejects
        (prefix
       ^ {|
invalid : ∀ {x y : ℕ} → x ≡ y → _≡_ {A = Numbers} (3 ∙ x) (3 ∙ y)
invalid equality = congruence (true ∙_) equality
|}
        )
        "Bool !=< Nat");
  it "should keep a partial congruence section in scope until it is checked"
    (fun () ->
      let congruence =
        {|
cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl
|}
      in
      accepts
        (congruence
       ^ {|
prepend : (f g : ℕ → ℕ) (x : ℕ) (ys : List ℕ) →
  f x ≡ g x → (f x ∷ ys) ≡ (g x ∷ ys)
prepend f g x ys = cong (_∷ _)

computed : prepend suc suc 1 (3 ∷ []) refl ≡ refl
computed = refl
|}
        );
      rejects
        (congruence
       ^ {|
prepend : (ys : List ℕ) → 1 ≡ 2 → (1 ∷ ys) ≡ (2 ∷ ys)
prepend ys = cong (_∷ _)
|}
        )
        "unsolved metavariable");
  it "should infer an overload from typed names in visible arguments" (fun () ->
      accepts
        {|
data Left : Set where
  wrap : ℕ → Left
data Right : Set where
  wrap : Bool → Right

known : ℕ
known = 3

inferred = wrap known

module Values where
  open import Agda.Builtin.Unit using (⊤)
  hidden : {unit : ⊤} → ℕ
  hidden = 4

qualified = wrap Values.hidden

module Local (n : ℕ) where
  same : wrap n ≡ wrap n
  same = refl

variable n : ℕ

generalized : wrap n ≡ wrap n
generalized = refl

data First : Set where
  pair : {k : ℕ} → ℕ → Bool → First
data Second : Set where
  pair : ℕ → ℕ → Second

flag : Bool
flag = true

with-hidden = pair {k = 0} known flag
|});
  it "should use later operands to resolve constructors inside a pair"
    (fun () ->
      accepts
        {|
open import Agda.Builtin.Sigma

data Fin : ℕ → Set where
  zero : {n : ℕ} → Fin (suc n)
  suc : {n : ℕ} → Fin n → Fin (suc n)

first : {A B : Set} → Σ A (λ _ → B) → A → A
first (a , _) _ = a

second : {A B : Set} → Σ A (λ _ → B) → A → B
second (_ , b) _ = b

one : Fin 1
one = zero

raise : Fin 1 → Fin 2
raise = suc

selected : Bool
selected = second (zero , true) one

constant : first (zero , true) one ≡ one
constant = refl

function : first (suc , true) raise one ≡ raise one
function = refl
|});
  it "should use the result after a named implicit before a pattern lambda"
    (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let source argument last =
        {|
choose : ∀ {ℓ} {A B : Set ℓ} → (A → B) → A → List B
choose f x = f x ∷ []
test : List (Bool → Bool)
test = choose {|}
        ^ argument ^ " = Bool} (λ { x false → x ; x true → " ^ last
        ^ " }) true\n"
      in
      accepts ~options (source "A" "false");
      rejects ~options (source "A" "[]") "!=< Bool";
      rejects ~options (source "X" "false") "unexpected hidden argument");
  it "should use the result after a named implicit before a nested application"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source name point =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
record Box : Set₁ where
  field
    A : Set
    H : A → A → Set
open Box
postulate
  P R : Nat → Box → Box → Set
  mk : {n : Nat} {B C : Box} → (f : A B → A C) →
       ({u v : A B} → H B u v → H C (f u) (f v)) → P n B C
  total : {j : Nat} {n : Nat} {B C : Box} → P n B C → R j B C
line : (f : I → Nat) → f i0 ≡ f i1
line f i = f i
x : Box
x .A = Nat
x .H u v = u ≡ v
test : R zero x x
test = total {|}
        ^ name ^ " = zero} (mk (λ a → a) λ {u} {v} p → line λ i → p " ^ point
        ^ ")\n"
      in
      accepts ~bare:true ~options (source "n" "i");
      rejects ~bare:true ~options (source "n" "i0") "!=< PathP";
      rejects ~bare:true ~options (source "n" "zero") "Nat !=< I";
      rejects ~bare:true ~options (source "z" "i") "unexpected hidden argument");
  it "should use the result family to type a later lambda" (fun () ->
      accepts
        {|
open import Agda.Builtin.Sigma

infixr 4 _×_
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

zip : ∀ {C : Set} {P Q : ℕ → Set} {R : C → Set} →
      (combine : ℕ → ℕ → C) →
      (∀ {x y} → P x → Q y → R (combine x y)) →
      Σ ℕ P → Σ ℕ Q → Σ C R
zip combine proof (a , p) (b , q) = combine a b , proof p q

witness : ∀ n → Σ ℕ (λ k → ∀ m → k ≡ m → k ≡ m)
witness n = n , λ m eq → eq

proof : Σ (ℕ × ℕ) (λ p → ∀ q →
          (fst p ≡ fst q → fst p ≡ fst q) ×
          (snd p ≡ snd q → snd p ≡ snd q))
proof = zip _,_ (λ fp fq q → fp (fst q) , fq (snd q)) (witness 2) (witness 3)

first-coordinate : fst (fst proof) ≡ 2
first-coordinate = refl
|});
  it "should infer a binary family from the producer in dependent composition"
    (fun () ->
      let declarations =
        {|
compose : ∀ {A : Set} {D : A → Set}
    {B : (x : A) → D x → Set}
    {C : {x : A} → {y : D x} → B x y → Set} →
    ({x : A} → {y : D x} → (z : B x y) → C z) →
    (g : (x : A) → (y : D x) → B x y) →
    ((x : A) → (y : D x) → C (g x y))
compose f g x y = f (g x y)

data R (m n : ℕ) : Set where
  pack : m ≡ n → R m n

wrap : ∀ {m n} → m ≡ n → R m n
wrap p = pack p

add : ∀ m n → (suc m) + n ≡ suc (m + n)
add m n = refl
|}
      in
      accepts
        (declarations
       ^ {|
test : ∀ m n → R ((suc m) + n) (suc (m + n))
test = compose wrap add

computes : test 2 3 ≡ pack refl
computes = refl
|}
        );
      rejects
        (declarations
       ^ {|
incompatible : ℕ → ℕ → ℕ
incompatible x y = x + y
bad : ∀ m n → R ((suc m) + n) (suc (m + n))
bad = compose wrap incompatible
|}
        )
        "!=<";
      rejects
        (declarations
       ^ "bad : ∀ m n → R ((suc m) + n) (m + n)\nbad = compose wrap add\n")
        "!=<");
  it "should compare a blocked record result before specializing a field"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source codomain argument =
        {|
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)

F : Bool → Set
F true = Nat
F false = Bool

Field : Set
Field = {b : Bool} → |}
        ^ codomain
        ^ {|

Choice : Bool → Set
Choice true = Σ Field (λ _ → ⊤)
Choice false = ⊤

consume : {b : Bool} → Choice b → ⊤
consume _ = tt

test : Field → ⊤
test f = consume |}
        ^ argument ^ "\n"
      in
      accepts ~bare:true ~options (source "F b → F b" "(f , tt)");
      accepts ~bare:true ~options (source "F b → F b" "{true} (f , tt)");
      rejects ~bare:true ~options
        (source "F b → F b" "((λ {b} → f {true}) , tt)")
        "!=<";
      rejects ~bare:true ~options (source "Bool" "(f , tt)")
        "unsolved metavariable");
  it "should infer a binary family before specializing a polymorphic consumer"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source output =
        {|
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

first : ℕ → ℕ → ℕ
first x y = x

test : ℕ → |}
        ^ output ^ "\ntest = wrap ∘₂ lift first\n"
      in
      let computes result =
        source "ℕ → Bool → ℕ" ^ "β : test 3 5 true ≡ " ^ result ^ "\nβ = refl\n"
      in
      accepts ~options (computes "3");
      rejects ~options (computes "5") "!=<";
      rejects ~options (source "Bool → Bool → ℕ") "!=<";
      rejects ~options (source "ℕ → Bool → Bool") "!=<");
  it "should type a pattern lambda inside a dependent composition" (fun () ->
      accepts
        {|
open import Agda.Builtin.Sigma

data Sum (A B : Set) : Set where
  left : A → Sum A B
  right : B → Sum A B

either : ∀ {A B : Set} {C : Sum A B → Set} →
         ((x : A) → C (left x)) → ((y : B) → C (right y)) →
         (s : Sum A B) → C s
either f g (left x) = f x
either f g (right y) = g y

map : ∀ {A B : Set} {P : A → Set} {Q : B → Set} →
      (f : A → B) → (∀ {x} → P x → Q (f x)) → Σ A P → Σ B Q
map f g (x , y) = f x , g y

infixr 9 _∘_
_∘_ : ∀ {A : Set} {B : A → Set} {C : {x : A} → B x → Set} →
      (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) →
      ((x : A) → C (g x))
f ∘ g = λ x → f (g x)

data Shape : Sum ℕ ℕ → Set where
  is-left : ∀ {n} → ℕ → Shape (left n)
  is-right : ∀ {n} → ℕ → Shape (right n)

Source : Set
Source = ℕ → Σ ℕ (λ _ → ℕ → ℕ)

lift : Source → Source → (y : Sum ℕ ℕ) →
       Σ (Sum ℕ ℕ) (λ s → Shape s → Shape y → ℕ)
lift f g = either
  (map left (λ { next (is-left n) _ → next n }) ∘ f)
  (map right (λ { next (is-right n) _ → next n }) ∘ g)

source : Source
source n = n , λ q → q

checked : snd (lift source source (left 7)) (is-left 2) (is-left 0) ≡ 2
checked = refl
|});
  it "should reject a deferred constructor that conflicts with a solved value"
    (fun () ->
      rejects
        {|
data Left : Set where
  red : Left
data Right : Set where
  red blue : Right

judge : {A : Set} (a : A) {b : A} → a ≡ b → Bool
judge a p = true

source : blue ≡ blue
source = refl

bad : Bool
bad = judge red source
|}
        "constructor conflicts with the expected result");
  it "should check written constructor operands once the result is known"
    (fun () ->
      let wrappers =
        {|
data Box (A : Set) : Set where
  pack : A → Box A

data Other (A : Set) : Set where
  pack : A → Other A

map : {A B : Set} → (A → B) → Box A → Box B
map f (pack x) = pack (f x)
|}
      in
      accepts
        (wrappers
       ^ {|
map-pack : ∀ {A B : Set} {f : A → B} {b a} →
           b ≡ pack a → map f b ≡ pack (f a)
map-pack refl = refl

law : map suc (pack 2) ≡ pack 3
law = map-pack {f = suc} {b = pack 2} {a = 2} refl
|}
        );
      rejects
        (wrappers
       ^ {|
bad : ∀ {f : ℕ → ℕ} {b} → b ≡ pack true → map f b ≡ pack 0
bad refl = refl
|}
        )
        "Bool";
      rejects
        (wrappers
       ^ {|
ignore : {A : Set} → A → Bool
ignore _ = true

bad : Bool
bad = ignore (pack 0)
|}
        )
        "ambiguous constructor");
  it "should settle constructors in the source of a generalizable variable"
    (fun () ->
      rejects
        {|
data Left : Set where
  red : Left
data Right : Set where
  red blue : Right

judge : {A : Set} (a : A) {b : A} → a ≡ b → Bool
judge a p = true

source : blue ≡ blue
source = refl

data Box : Bool → Set where
  item : Box true

variable x : Box (judge red source)

constant : x ≡ x
constant = refl
|}
        "constructor conflicts with the expected result");
  it "should reject a deferred constructor whose type stays unknown" (fun () ->
      rejects
        {|
data Left : Set where
  red : Left
data Right : Set where
  red : Right

ignore : {A : Set} → A → Bool
ignore _ = true

bad : Bool
bad = ignore red
|}
        "ambiguous constructor");
  it "should use a function's result datatype without leaking its binders"
    (fun () ->
      accepts
        {|
data Box (A : Set) : Set where
  pack : A → Box A
data Other : Set where
  pack : ℕ → Other

selected : ℕ → Box ℕ
selected = pack

get : Box ℕ → ℕ
get (pack n) = n

test : get (selected 3) ≡ 3
test = refl
|});
  it "should reject underdetermined and ill-typed constructor candidates"
    (fun () ->
      let prefix =
        {|
data Left : Set where
  wrap : ℕ → Left
known : ℕ
known = 3
|}
      in
      let different =
        prefix ^ "data Right : Set where\n  wrap : Bool → Right\n"
      in
      List.iter
        (fun expression ->
          rejects
            (different ^ "bad = " ^ expression ^ "\n")
            "ambiguous constructor")
        [ "wrap _"; "wrap 3" ];
      rejects
        (prefix
       ^ "data Right : Set where\n  wrap : ℕ → Right\nbad = wrap known\n")
        "ambiguous constructor";
      rejects
        (prefix
       ^ {|
data Poly : Set₁ where
  wrap : {A : Set} → A → Poly
bad = wrap known
|}
        )
        "ambiguous constructor";
      rejects (different ^ "bad : Right\nbad = wrap known\n") "!=<";
      rejects
        {|
data Left : Set where
  wrap : (n : ℕ) → n ≡ 0 → Left
data Right : Set where
  wrap : (b : Bool) → b ≡ false → Right

one : ℕ
one = 1

equality : 0 ≡ 0
equality = refl

bad = wrap one equality
|}
        "!=<");
  it "should use a dependent result to resolve a constructor operand" (fun () ->
      let definitions =
        {|
module Other where
  data Index : ℕ → Set where
    suc : ∀ {n} → Index n → Index (Agda.Builtin.Nat.suc n)
open Other using (suc)

cong : {A B : Set} {x y : A} → (f : A → B) → x ≡ y → f x ≡ f y
cong f refl = refl

infixr 9 _∘_
_∘_ : {A B C : Set} → (B → C) → (A → B) → A → C
(f ∘ g) x = f (g x)
|}
      in
      accepts
        (definitions
       ^ {|
bump : ℕ → ℕ
bump = Agda.Builtin.Nat.suc

example : {n m : ℕ} → (bump n ≡ bump m → ℕ) → n ≡ m → ℕ
example f = f ∘ cong (suc)
|}
        );
      rejects
        (definitions
       ^ {|
bump : ℕ → ℕ
bump n = Agda.Builtin.Nat.suc (Agda.Builtin.Nat.suc n)

bad : {n m : ℕ} → n ≡ m → bump n ≡ bump m
bad = cong suc
|}
        )
        "constructor conflicts with the expected result");
  it
    "should ensure that constructor parameters come from the type, not the term"
    (fun () ->
      accepts
        {|
data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A
a : Maybe ℕ
a = just 1
b : Maybe (Maybe Bool)
b = just nothing
c : just 1 ≡ just (0 + 1)
c = refl
wrap : ℕ → Maybe ℕ
wrap = just
|});
  it "should ensure that a constructor takes its parameters as hidden arguments"
    (fun () ->
      (* Before its own hidden arguments, by position or by name. *)
      accepts
        (vec
       ^ {|
a : Vec ℕ 1
a = _∷_ {ℕ} {0} 1 []
b : Vec ℕ 1
b = _∷_ {n = 0} 1 []
c : Vec ℕ 1
c = _∷_ {A = ℕ} 1 []
d : a ≡ b
d = refl
data Box (A : Set) : Set where
  box : A → Box A
e = box {ℕ} 1
f : e ≡ box 1
f = refl
|}
        );
      (* So the first hidden argument is the parameter, not the length. *)
      rejects (vec ^ "a : Vec ℕ 1\na = _∷_ {0} 1 []\n") "Nat !=< Set";
      (* A parameter that is written must be the one the type asks for. *)
      rejects (vec ^ "a : Vec ℕ 1\na = _∷_ {Bool} 1 []\n") "Bool !=< Nat");
  it "should use the expected carrier after checking a dependent relation"
    (fun () ->
      let definitions =
        {|
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)

Rel : Set → Set₁
Rel A = A → A → Set

data Less : Rel Nat where

less-empty : ∀ {x y} → Less x y → Nat
less-empty ()

data Closure {A : Set} (R : Rel A) (x : A) : A → Set where
  same : Closure R x x

carry : ∀ {A : Set} {R : Rel A} (E : Rel A) →
  (∀ {x y} → R x y → Nat) →
  ∀ {x y} → Closure R x y → E x y → E x y
carry E code closure equality = equality

less-char : Rel Char
less-char c d = Less (primCharToNat c) (primCharToNat d)

at-char : ∀ {c d} → Closure less-char c d → c ≡ d → c ≡ d
|}
      in
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      accepts ~options ~bare:true
        (definitions
       ^ {|
at-char = carry _≡_ less-empty

reduces : at-char {c = 'a'} same refl ≡ refl
reduces = refl
|}
        );
      rejects ~options ~bare:true
        (definitions ^ "at-char = carry {A = Nat} _≡_ less-empty\n")
        "!=<");
  it
    "should ensure that the result of an application is compared before its \
     arguments" (fun () ->
      (* The type of the argument is known only once the result has said which
     boolean it is; the level of the result is a solved metavariable applied
     to the argument, which is no dependency. *)
      accepts
        ("open import Agda.Primitive using (Level)\n" ^ reflects
       ^ {|
r₁ : Reflects ⊥ false
r₁ = of λ ()
r₂ : Reflects ℕ true
r₂ = of 3
r₃ : Reflects ⊥ false
r₃ = of (λ x → x)
|}
        );
      rejects
        ("open import Agda.Primitive using (Level)\n" ^ reflects
       ^ "r : Reflects ℕ false\nr = of 3\n")
        "Nat !=< Nat → ⊥";
      (* A result that does not fit is reported for the application. *)
      rejects
        {|
const : {A B : Set} → A → B → A
const x _ = x
b : Bool → ℕ → Bool
b = const (λ x → x) 5
|}
        "!=<";
      (* A result that is still a metavariable is not compared first: the pair
     decides what its component is, hidden arguments and all. *)
      accepts
        {|
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
Both : Set₁
Both = Σ ({A : Set} → A → A) (λ _ → {A : Set} → A → A → A)
first : Both → {A : Set} → A → A
first p = fst p
second : Both → ℕ → ℕ → ℕ
second p = snd p
|};
      (* A function written out waits for the other arguments when they are to
     say what its argument is: [v] below takes a hidden argument first,
     which only the pair tells. *)
      accepts
        {|
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
map₂ : ∀ {A : Set} {B C : A → Set} → (∀ {x} → B x → C x) → Σ A B → Σ A C
map₂ f (x , y) = (x , f y)
P : ℕ → Set
P n = ∀ {z : ℕ} → z ≡ n → n ≡ z
Q : ℕ → Set
Q n = n ≡ n
t : Σ ℕ P → Σ ℕ Q
t p = map₂ (λ v → v refl) p
|};
      (* An argument that the result depends on is checked first, as before. *)
      accepts
        {|
data Vec (A : Set) : ℕ → Set where
  nil : Vec A zero
replicate : {A : Set} (n : ℕ) → A → Vec A zero → Vec A n → Vec A n
replicate n x e v = v
a : Vec ℕ zero
a = replicate zero 1 nil nil
|});
  it "should rebuild applications in source order after checking eager operands"
    (fun () ->
      accepts
        {|
select : {A B : Set} → (A → A) → A → (B → B) → B → (B → ℕ) → ℕ
select f a g b use = use (g b)

value : ℕ
value = select (λ x → x) false (λ n → suc n) 4 (λ n → n)

value-proof : value ≡ 5
value-proof = refl
|});
  it "should let a later outer argument determine absurdity" (fun () ->
      let example input output =
        {|
postulate
  At : ℕ → Set
  choose : {i j : ℕ} → (i ≡ j → ⊥) → At i → At j
  test : {i j : ℕ} → (ℕ → At i → At j) → At i → At j
  at0 : |}
        ^ input ^ "\nanswer : At " ^ output
        ^ "\nanswer = test (λ n → choose (λ ())) at0\n"
      in
      accepts (example "At 0" "1");
      rejects (example "At 0" "0") "not absurd";
      rejects (example "{i : ℕ} → At i" "1") "cannot decide whether");
  it "should check an absurd function after the result solves its domain"
    (fun () ->
      let mk =
        {|
record NonZero (n : ℕ) : Set where
  field nonZero : (n ≡ zero) → ⊥
data C (n : ℕ) : Set where
  c : C n
mk : ∀ {n} d → .{{NonZero d}} → (d ≡ n → ⊥) → C n
mk d _ = c
instance
  one : NonZero 1
  one = record { nonZero = λ () }
|}
      in
      (* [n] is known only from the expected [C 2]. *)
      accepts (mk ^ "ex : C 2\nex = mk 1 (λ ())\n");
      rejects (mk ^ "ex : C 1\nex = mk 1 (λ ())\n") "not absurd";
      (* A constructor's operand learns its domain from the result too. *)
      let fresh =
        {|
data _∈_ {A : Set} (a : A) : List A → Set where
  here : ∀ {as} → a ∈ (a ∷ as)
data Fresh {A : Set} : List A → Set where
  none : Fresh []
  cons : ∀ {x xs} → (x ∈ xs → ⊥) → Fresh xs → Fresh (x ∷ xs)
|}
      in
      accepts
        (fresh ^ "one : (x : ℕ) → Fresh (x ∷ [])\none x = cons (λ ()) none\n");
      rejects
        (fresh
       ^ "two : (x : ℕ) → Fresh (x ∷ x ∷ [])\n\
          two x = cons (λ ()) (cons (λ ()) none)\n")
        "not absurd";
      (* So does a pattern lambda: pinned Agda 2.8.0 accepts [ok] and
         reports the missing case [here] in [bad]. *)
      let apart =
        {|
data _∈′_ (a : ℕ) : List ℕ → Set where
  here : ∀ {as} → a ∈′ (a ∷ as)
  there : ∀ {b as} → a ∈′ as → a ∈′ (b ∷ as)
data Apart : List ℕ → Set where
  nil : Apart []
  _∷_ : ∀ {a as} → (a ∈′ as → ⊥) → Apart as → Apart (a ∷ as)
|}
      in
      accepts
        (apart
       ^ "ok : Apart (0 ∷ 1 ∷ [])\nok = (λ { (there ()) }) ∷ ((λ ()) ∷ nil)\n");
      rejects
        (apart
       ^ "bad : Apart (0 ∷ 0 ∷ [])\nbad = (λ { (there ()) }) ∷ ((λ ()) ∷ nil)\n"
        )
        "incomplete pattern matching");
  it "should infer both endpoints before checking a pointwise record field"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      let source ?(left = "_") agreement path =
        {|
open import Agda.Builtin.Cubical.Path using (_≡_)

data S : Set where
  b c : S
  l : b ≡ c

record Point (A : Set) : Set where
  constructor pt
  field
    key : A → S
    extra : S

open Point using (key; extra)

a d : Point S
a = pt (λ _ → b) b
d = pt (λ _ → b) c

other : a ≡ d
other i = pt (λ _ → b) (l i)

value : {A : Set} → Point A → A → S
value x = key x

record Witness (A : Set) (x y : Point A) : Set where
  field
    agree : (z : A) → value x z ≡ value y z
    path : x ≡ y

finish : (A : Set) (x y : Point A) → Witness A x y → x ≡ y
finish A x y w = Witness.path w

refl : ∀ {A : Set} {x : A} → x ≡ x
refl {x = x} i = x

test : a ≡ d
test = finish _ |}
        ^ left ^ " _ (record { agree = λ _ → " ^ agreement ^ " ; path = " ^ path
        ^ " })\n"
      in
      accepts ~bare:true ~options (source "refl" "other");
      accepts ~bare:true ~options (source ~left:"a" "refl" "other");
      rejects ~bare:true ~options (source "l" "other") "!=<";
      rejects ~bare:true ~options (source "refl" "refl") "!=<");
  it "should infer the target relation before checking a pointwise law"
    (fun () ->
      let source proof =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Bool using (Bool; true)
record Rel : Set₁ where
  field
    A : Set
    R : A → A → Set
open Rel using (A; R)

record Hom (P Q : Rel) : Set where
  field
    map : A P → A Q
    mono : {x y : A P} → R P x y → R Q (map x) (map y)

pack : (P Q : Rel) (f : A P → A Q) →
  ({x y : A P} → R P x y → R Q (f x) (f y)) → Hom P Q
pack P Q f h = record { map = f ; mono = h }

pointwise : Rel → Rel
pointwise Q = record { A = Bool → A Q ; R = λ f g → {i : Bool} → R Q (f i) (g i) }

lift : (P Q : Rel) (f : A P → Bool → A Q) →
  ({x y : A P} → R P x y → {j : Bool} → R Q (f x j) (f y j)) →
  Hom P (pointwise Q)
lift P Q f h = pack _ _ f (%s)
|}
          proof
      in
      accepts ~bare:true (source "λ p → h p");
      accepts ~bare:true (source "λ p {i} → h p {i}");
      rejects ~bare:true (source "λ p → h p {true}") "!=<";
      rejects ~bare:true (source "λ p → h p {true} true") "is not a function";
      rejects ~bare:true (source "λ p → _") "unsolved metavariable");
  it "should infer a missing map before checking a wrapped pattern lambda"
    (fun () ->
      let source map pattern body =
        {|
open import Agda.Builtin.Bool
data Box : Set where
  box : Bool → Box
data P {Y : Set} (z : Y) : Set where
  mark : P z
m : {b : Bool} → P (box b)
m = mark
data Tag {X Y : Set} (f : X → Y) : Set where
  tag : Tag f
combine : ∀ {X Y} (f : X → Y) → X → Y → ((x : X) → P (f x)) → Tag f
combine f x y p = tag
pass : {T : Set} → T → T
pass x = x
test : Tag {Box} {Box} |}
        ^ map ^ "\ntest = combine _ (box true) (box true) (pass λ { (box "
        ^ pattern ^ ") → " ^ body ^ " })\n"
      in
      let identity = "(λ x → x)" in
      accepts ~bare:true (source identity "x" "m");
      rejects ~bare:true (source identity "x" "m {true}") "!=<";
      rejects ~bare:true
        (source identity "true" "m")
        "incomplete pattern matching";
      rejects ~bare:true (source "_" "x" "m") "unsolved metavariable");
  it "should check a pattern lambda after a later operand solves its domain"
    (fun () ->
      let tree =
        {|
open import Agda.Primitive
record Value : Set₁ where
  field family : Set
record K& (V : Value) : Set where
  constructor wrap
  field value : Value.family V
postulate
  Tree : Value → Set
  Any : ∀ {p} {V : Value} → (K& V → Set p) → Tree V → Set
  V : Value
  t : Tree V
|}
      in
      (* [V] of [Any] is known only from [t], after the lambda. *)
      accepts (tree ^ "body : Set\nbody = Any (λ{ (wrap x) → x ≡ x }) t\n");
      accepts (tree ^ "postulate signature : Any (λ{ (wrap x) → x ≡ x }) t\n");
      rejects
        (tree ^ "postulate bad : (u : Tree _) → Any (λ{ (wrap x) → x ≡ x }) u\n")
        "unsolved");
  it "should infer a later pattern domain through an omitted instance"
    (fun () ->
      let source =
        {|
data Option (A : Set) : Set where
  none : Option A
  some : A → Option A
record Walk (T : Set → Set) : Set₁ where
  field run : {A : Set} → (A → ℕ) → T A → ℕ
record Class (T : Set → Set) : Set where
  field value : ℕ
|}
      in
      let evidence =
        "instance\n  c : Class Option\n  c = record { value = 0 }\n"
      in
      let build binder =
        "build : {T : Set → Set} → " ^ binder
        ^ " → ({A : Set} → (A → ℕ) → T A → ℕ) → Walk T\n\
           build walk = record { run = walk }\n"
      in
      let example =
        {|
example : Walk Option
example = build λ where
  f none → 0
  f (some x) → f x
proof : Walk.run example suc (some 1) ≡ 2
proof = refl
|}
      in
      let options = "{-# OPTIONS --erasure #-}\n" in
      List.iter
        (fun binder ->
          accepts ~options (source ^ evidence ^ build binder ^ example);
          rejects ~options
            (source ^ build binder ^ example)
            "No instance of type Class Option")
        [ "⦃ Class T ⦄"; ".⦃ Class T ⦄"; "⦃ @0 d : Class T ⦄" ];
      let prefix = source ^ evidence ^ build "⦃ Class T ⦄" in
      rejects
        (prefix ^ "bad : Walk Option\nbad = build λ where\n  f none → 0\n")
        "incomplete pattern matching";
      rejects
        (prefix ^ "instance\n  d : Class Option\n  d = record { value = 1 }\n"
       ^ example)
        "Resolve instance argument of type Class Option");
  it "should postpone a pattern lambda until its argument type is known"
    (fun () ->
      let any =
        {|
infixr 9 _∘_
_∘_ : ∀ {A B C : Set} → (B → C) → (A → B) → A → C
(f ∘ g) x = f (g x)
postulate
  _≤_ : ℕ → ℕ → Set
  refl′ : ∀ {x} → x ≤ x
data Any (P : ℕ → Set) : List ℕ → Set where
  here : ∀ {x xs} → P x → Any P (x ∷ xs)
map : ∀ {P Q : ℕ → Set} → (∀ {x} → P x → Q x) → ∀ {xs} → Any P xs → Any Q xs
map g (here p) = here (g p)
postulate
  xs : List ℕ
  k : Any (_≡ 3) xs
|}
      in
      (* [map]'s [P] is known only from [k], after the composition. *)
      accepts
        (any
       ^ "test : Any (_≤ 3) xs\n\
          test = (map (λ { refl → refl′ }) ∘ (λ a → a)) k\n");
      (* Nothing determines the argument type: the lambda is checked as
         it stands and cannot match. *)
      rejects
        "postulate\n\
        \  use : ∀ {P : ℕ → Set} → (∀ {x} → P x → ℕ) → ℕ\n\
         test : ℕ\n\
         test = use (λ { refl → 0 })\n"
        "cannot match");
  it "should ensure that sorts are names until they are shadowed" (fun () ->
      accepts "a : Set₁\na = Set\n";
      accepts
        {|
open import Agda.Primitive using (Level; lzero; lsuc; Setω)
u : (ℓ : Level) → Set (lsuc ℓ)
u ℓ = Set ℓ
v : u lzero
v = ℕ
every : Setω
every = (ℓ : Level) → Set ℓ
|};
      (* Setω is a name of Agda.Primitive, and Prop needs an unsupported option. *)
      rejects "every : Setω\nevery = (A : Set) → A\n" "not in scope: Setω";
      rejects "a : Set₁\na = Prop\n" "not in scope: Prop";
      rejects "a : Set₂\na = Prop₁\n" "not in scope: Prop₁";
      rejects "a : Set\na = Set ℕ ℕ\n" "at most one explicit level");
  it "should ensure that definitions in a module take its parameters" (fun () ->
      accepts
        {|
module M (A : Set) (a : A) where
  it : A
  it = a
  twice : (A → A) → A
  twice f = f (f it)
inside : M.it ℕ 3 ≡ 3
inside = refl
applied : M.twice ℕ 3 suc ≡ 5
applied = refl
|});
  it "should ensure that misused names are reported" (fun () ->
      rejects {|
variable
  A : Set
f : ℕ
f = A
|} "generalizable variable";
      rejects "f : .ℕ → ℕ\nf n = n\n" "n is irrelevant");
  it "should check the supplied operand of a deferred section" (fun () ->
      rejects
        {|
open import Agda.Builtin.Sigma using (Σ; _,_; snd)

record Maps (A B : Set) : Set where
  field
    to : A → B
    back : B → A

maps : {A B : Set} → (to : A → B) (back : B → A) →
       ((x : A) → back (to x) ≡ x) → Maps A B
maps to back _ = record { to = to ; back = back }

bad : Maps (Σ ℕ (λ _ → ℕ)) ℕ
bad = maps snd (true ,_) (λ _ → refl)
|}
        "!=< Nat");
  it "should reject a constructor whose datatype nothing determines" (fun () ->
      rejects
        {|
data A : Set where
  c : ℕ → A
data B : Set where
  c : ℕ → B
f : ℕ
f = (λ y → 0) (c 1)
|}
        "ambiguous constructor: the expected type is not yet known");
  it "should require a record type for a record expression" (fun () ->
      rejects "f : ℕ → ℕ\nf = record { }\n" "is not a record type");
  it "should let a later argument determine a bare field's record" (fun () ->
      let records =
        {|
record S : Set where
  field f : Bool
record T : Set where
  field f : Bool
open S
open T
apply : ∀ {A B : Set} → (A → B) → A → B
apply g x = g x
cong : ∀ {A B : Set} (g : A → B) {x y} → x ≡ y → g x ≡ g y
cong g refl = refl
|}
      in
      accepts
        (records
       ^ {|
first : S → Bool
first s = apply f s
second : T → Bool
second t = apply (f) t
dependent : ∀ {s t : S} → s ≡ t → S.f s ≡ S.f t
dependent p = cong f p
shadow : (Bool → Bool) → Bool
shadow f = apply f true
|}
        );
      rejects
        (records ^ "bad : Bool → Bool\nbad s = apply f s\n")
        "not a record type";
      rejects (records ^ "bad : Bool\nbad = apply f _\n") "not yet known";
      rejects (records ^ "bad : S → Bool\nbad s = apply T.f s\n") "S !=< T";
      rejects
        (records
       ^ "bad : ∀ {s t : S} → s ≡ t → true ≡ false\nbad p = cong f p\n")
        "!=< true");
  it "should infer a first projection without evaluating an entire path"
    (fun () ->
      let project ty operand =
        {|{-# OPTIONS --cubical --safe #-}
module Demo where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
P = Σ Bool (λ b → b ≡ b)
p : P
p = true , (λ _ → true)
walk : Nat → p ≡ p
walk zero i = p
walk (suc n) i = walk n i
read : I → |}
        ^ ty ^ "\nread i = walk " ^ operand ^ "\n"
      in
      (* Evaluating the principal at a fresh coordinate unfolds every
         recursive call. The type of fst does not need that value. *)
      let source = Source.of_string (project "Bool" "10000 i .fst") in
      ignore (Result.get_ok (Check.run ~max_steps:10_000 source));
      Test.assert_eq ~expected:Check.Resource
        (Result.get_error (Check.run ~max_steps:100 source)).kind;
      accepts ~bare:true
        (project "Bool" "1 i .fst"
       ^ "check : (i : I) → read i ≡ true\ncheck i j = true\n");
      rejects ~bare:true (project "Bool" "true i .fst") "Bool !=< Nat";
      accepts ~bare:true (project "true ≡ true" "1 i .snd");
      rejects ~bare:true (project "false ≡ false" "1 i .snd") "!=<");
  it "should resolve an overloaded projection by its principal argument"
    (fun () ->
      let records =
        {|
record S : Set where
  field f : ℕ
record T (A : Set) : Set where
  field f : A
open S
open T
|}
      in
      accepts
        (records
       ^ {|
s : S
f s = 1
t : T ℕ
f t = 2
sum : ℕ
sum = f s + f {ℕ} t + t .f
by-type : T ℕ → ℕ
by-type = f
module M = T {ℕ}
open M
copied : f t ≡ 2
copied = refl
|}
        );
      (* An unapplied projection at a function type takes the hidden
         arguments before the principal one, and the type of that argument
         chooses the record, as in pinned Agda 2.8.0. *)
      accepts
        (records
       ^ "after : {_ : ℕ} → S → ℕ\n\
          after = f\n\
          pass : (S → ℕ) → ℕ\n\
          pass _ = 0\n\
          passed : ℕ\n\
          passed = pass f\n");
      rejects (records ^ "bad : ℕ → ℕ\nbad = f\n") "not a record type";
      rejects (records ^ "bad : S → Bool\nbad = f\n") "S → Nat !=< S → Bool";
      rejects (records ^ "bad : ℕ → ℕ\nbad n = f n\n") "not a record type";
      rejects (records ^ "bad : ℕ\nbad = f\n") "not applied to a visible";
      (* Without a signature nothing chooses either record; Agda 2.8.0
         leaves the projection unsolved. *)
      rejects (records ^ "bad = f\n") "not applied to a visible";
      rejects (records ^ "bad : _ → ℕ\nbad = λ x → f x\n") "not yet known";
      rejects
        {|
record T : Set where
  field f : ℕ
record S : Set where
  field f : T → ℕ
open T
postulate s : S
open S s
bad : T → ℕ
bad t = f t
|}
        "several matching candidates";
      accepts
        {|
record T : Set where
  field f : ℕ
record S : Set where
  field f : T → ℕ
open T
module _ (s : S) where
  open S s
  inside : T → ℕ
  inside t = f t
|};
      (* A record that reexports the fields of another one projects them
         as functions of its own value, like Agda's projection-like copies.
         A field can share the overloaded name. *)
      accepts
        {|
record Apex (n : ℕ) : Set where
  field
    ψ : ℕ
    same : ψ ≡ ψ
record Cone : Set where
  field
    N : ℕ
    apex : Apex N
  open Apex apex public
open Apex
open Cone
record Arrow (c : Cone) : Set where
  field
    same : ψ c ≡ ψ c
|};
      (* Copies of one projection, made by applying a module whose own
         copies still wait for the record value, are one candidate. *)
      accepts
        {|
module Base (X : Set) where
  record Box (A : Set) : Set where
    field from : A
module Wrapped (X : Set) where
  open Base X
  carrier : Set
  carrier = X
  module Fields where
    open Box public
module _ (X : Set) where
  open Wrapped X using (module Fields)
  open Base X
  open Fields
  open Box
  get : Box ℕ → ℕ
  get b = from b
|};
      (* A copy from a record value that takes the record's parameters
         first is projection-like, unless the module that made it turned
         that off: its parameters then come before the principal argument. *)
      let copied =
        {|
record Box (A : Set) : Set where
  field from : A
record Other : Set where
  field from : ℕ
module M {A : Set} (b : Box A) (n : ℕ) where
  open Box b public
open M
open Other
get : Box ℕ → ℕ
get b = from b 0
|}
      in
      accepts copied;
      accepts ~options:"{-# OPTIONS --projection-like #-}\n" copied;
      rejects ~options:"{-# OPTIONS --no-projection-like #-}\n" copied
        "no matching candidate found";
      (* The options of the module that makes the copy decide, not those of
         the module that uses it. *)
      let boxes options =
        options
        ^ {|module Boxes where
open import Agda.Builtin.Nat renaming (Nat to ℕ)
record Box (A : Set) : Set where
  field from : A
module M {A : Set} (b : Box A) (n : ℕ) where
  open Box b public
|}
      in
      let use =
        {|open import Boxes
record Other : Set where
  field from : ℕ
open M
open Other
get : Box ℕ → ℕ
get b = from b 0
|}
      in
      accepts ~options:"{-# OPTIONS --no-projection-like #-}\n"
        ~modules:[ ("Boxes", boxes "") ]
        use;
      rejects
        ~modules:[ ("Boxes", boxes "{-# OPTIONS --no-projection-like #-}\n") ]
        use "no matching candidate found";
      (* A copy given a variable and the projection it copies are one
         candidate. *)
      accepts
        {|
record Box (A : Set) : Set where
  field from : A
module M {A : Set} (b : Box A) where
  open Box b public
open M
open Box
get : Box ℕ → ℕ
get b = from b
|};
      (* A qualified name looks in every module of its first name. A
         definition of a record's module takes the record's value, and a
         copy from a given value takes the parameters around it first. *)
      let relations section =
        {|
record Rel (A : Set) : Set where
  field sym : A → A
record Cat : Set₁ where
  field
    Obj : Set
    rel : Rel Obj
  module Equiv = Rel rel
module _ |}
        ^ section
        ^ {| where
  open Cat C
  open Cat using (module Equiv)
  flip : Cat.Obj C → Cat.Obj C
  flip x = Equiv.sym C x
|}
      in
      accepts (relations "{X : Set} (C : Cat)");
      rejects (relations "(C : Cat)") "several matching candidates";
      (* Applying a module keeps a copy taking the record's value. *)
      accepts
        {|
record Trans (A : Set) : Set where
  field α : A → A
module Wedges (A : Set) where
  record Wedge : Set where
    field dinatural : Trans A
    module dinatural = Trans dinatural
module Ends (A : Set) where
  open Wedges A
  record End : Set where
    field wedge : Wedge
    module wedge = Wedge wedge
    open wedge public
    open Wedge
    field
      universal : (W : Wedge) (a : A) → dinatural.α W a ≡ wedge.dinatural.α a
|};
      (* Among the fields, a copy from a field is a function of the fields
         before it, so its first argument can have the record type. *)
      rejects
        {|
record Inner (A : Set) : Set where
  field get : A
record Outer : Set₁ where
  field
    Carrier : Set
    inner : Inner Carrier
  module inner = Inner inner
record Use : Set₁ where
  field outer : Outer
  module outer = Outer outer
  open outer public
  open Outer
  field
    same : (o : Outer) → inner.get o ≡ inner.get o
|}
        "several matching candidates");
  it "should reject quoting a let variable in its body or a sibling" (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let names = "open import Agda.Builtin.Reflection using (Name)\n" in
      let check body variable =
        rejects ~options (names ^ body) ("quote: " ^ variable ^ " is a variable")
      in
      List.iter
        (fun rhs -> check ("test : Name\ntest = " ^ rhs ^ "\n") "x")
        [
          "let x = 1 in quote x";
          "let x = 1; y = quote x in y";
          "let x : ℕ; x = 1; y : Name; y = quote x in y";
          "let x = 1 in let y = x in quote (x)";
        ];
      check "x = 1\ntest : Name\ntest = let x = 2 in quote x\n" "x";
      check "x = 1\ntest : Name\ntest = let y = x in quote y\n" "y";
      let pair =
        {|
record Pair : Set where
  constructor _,_
  field fst snd : ℕ
|}
      in
      check
        (pair
       ^ "test : Pair → Name\ntest p = let x , y = p; key = quote y in key\n")
        "y";
      check
        (pair
       ^ "test : Name\ntest = let f : Pair → ℕ; f (x , y) = x in quote f\n")
        "f");
  it "should keep where and module names quotable across let scopes" (fun () ->
      accepts ~options:"{-# OPTIONS --safe #-}\n"
        {|
open import Agda.Builtin.Reflection using (Name)
module Lib (n : ℕ) where
  value = n
from-open : Name
from-open = let open Lib 4 in quote value
from-where : Name
from-where = let x = 1 in quote helper where
  helper = 3
outer = 1
from-rhs : Name
from-rhs = let outer : Name; outer = quote outer in outer
same : from-rhs ≡ quote outer
same = refl
|});
  it "should quote a defined name as a literal of the QNAME builtin" (fun () ->
      let reflection = "open import Agda.Builtin.Reflection\n" in
      let string = "open import Agda.Builtin.String\n" in
      accepts
        (reflection ^ string
       ^ {|
data D : Name → Set where
  d : D (quote ℕ)
isNat : Name → Bool
isNat (quote ℕ) = true
isNat _ = false
yes : isNat (quote ℕ) ≡ true
yes = refl
no : isNat (quote Bool) ≡ false
no = refl
same : primQNameEquality (quote suc) (quote suc) ≡ true
same = refl
other : primQNameEquality (quote suc) (quote zero) ≡ false
other = refl
ordered : primQNameLess (quote zero) (quote suc) ≡ true
ordered = refl
unordered : primQNameLess (quote suc) (quote zero) ≡ false
unordered = refl
shownConstructor : primShowQName (quote zero) ≡ "Agda.Builtin.Nat.Nat.zero"
shownConstructor = refl
shownDefinition : primShowQName (quote isNat) ≡ "test.isNat"
shownDefinition = refl
record R : Set where
  constructor mk
  field f : ℕ
recordConstructor : primShowQName (quote mk) ≡ "test.mk"
recordConstructor = refl
fieldName : primShowQName (quote R.f) ≡ "test.R.f"
fieldName = refl
parenthesized : primShowQName (quote (_+_)) ≡ "Agda.Builtin.Nat._+_"
parenthesized = refl
matched : D (quote ℕ) → Bool
matched d = true
impossible : D (quote Bool) → ⊥
impossible ()
withName : (b : Bool) → D (quote ℕ) → Bool
withName b x with b
... | true = true
... | false = false
qualified : primShowQName (quote Agda.Builtin.Nat.suc) ≡ "Agda.Builtin.Nat.Nat.suc"
qualified = refl
partial : Name → Bool
partial = primQNameEquality (quote zero)
applied : partial (quote zero) ≡ true
applied = refl
|}
        );
      rejects
        (reflection ^ "x : primQNameEquality _ (quote zero) ≡ true\nx = refl\n")
        "unsolved";
      (* A name variable blocks each operation, on either side. *)
      List.iter
        (fun goal ->
          rejects
            (reflection ^ string ^ "f : (n : Name) → " ^ goal ^ "\nf n = refl\n")
            "!=")
        [
          "primQNameEquality n n ≡ true";
          "primQNameEquality (quote zero) n ≡ true";
          "primQNameLess n (quote zero) ≡ false";
          "primShowQName n ≡ \"\"";
        ];
      rejects (reflection ^ "x : quote ℕ ≡ quote Bool\nx = refl\n") "quote Bool";
      rejects
        (reflection ^ "f : ℕ → Name\nf n = quote n\n")
        "quote: n is a variable";
      rejects
        (reflection ^ "x : Name\nx = quote nowhere\n")
        "not in scope: nowhere";
      rejects
        (reflection ^ "x : Name\nx = quote (suc zero)\n")
        "quote needs a defined name";
      accepts
        (reflection ^ string
       ^ {|
open import Agda.Primitive renaming (Set to Universe)
alias : quote Universe ≡ quote Set
alias = refl
shown : primShowQName (quote Agda.Primitive.Set) ≡ "Agda.Primitive.Set"
shown = refl
|}
        );
      rejects
        (reflection
       ^ "data A : Set where\n\
         \  c : A\n\
          data B : Set where\n\
         \  c : B\n\
          x : Name\n\
          x = quote c\n")
        "quote: ambiguous name c";
      rejects
        ~modules:
          [
            ("M1", "module M1 where\nx : Set₁\nx = Set\n");
            ("M2", "module M2 where\nx : Set₁\nx = Set\n");
          ]
        (reflection ^ "open import M1\nopen import M2\ny : Name\ny = quote x\n")
        "ambiguous name";
      rejects "postulate N : Set\nx : N\nx = quote ℕ\n"
        "quote needs the QNAME builtin");
  it "should scope check an ignored right-hand side without typing it"
    (fun () ->
      (* Pinned Agda 2.8.0 accepts each [accepts] case with the warning
         AbsurdPatternRequiresAbsentRHS and rejects the others with
         NotInScope, NoParseForApplication, or AmbiguousName. *)
      let absurd body =
        {|
module M where
  postulate p : ℕ
module A where
  postulate amb : ℕ
module B where
  postulate amb : ℕ
open A
open B
h : List ℕ → {k : ℕ} → ⊥ → ℕ
h |}
        ^ body ^ "\n"
      in
      accepts (absurd "(x ∷ ys@(y ∷ _)) {k = j} () = x + y + j + 1 + M.p");
      accepts (absurd "(x ∷ ys@(y ∷ _)) {k = j} () = ys");
      rejects (absurd "(x ∷ ys@(y ∷ _)) () = k") "not in scope: k";
      rejects (absurd "_ () = N.p") "not in scope: N.p";
      rejects (absurd "_ () = M.q") "not in scope: q";
      rejects (absurd "_ () = 1 + + 2") "could not parse";
      accepts (absurd "_ () = Set₁ → Set");
      accepts (absurd "_ () = (λ (z : ℕ) → z) 1");
      accepts (absurd "_ () = ∀ {z : ℕ} → z ≡ z");
      accepts (absurd "_ () = (x : ℕ) → (y : x ≡ x) → ℕ");
      rejects (absurd "_ () = ∀ {z : ℕ} → w ≡ z") "not in scope: w";
      accepts (absurd "_ () = 1.5");
      accepts (absurd "_ () = λ ()");
      accepts (absurd "_ () = suc {_} ?");
      accepts (absurd "_ () = record { fst = _ } { x = 1 }");
      accepts (absurd "_ () = record M.p { fst = ⦃ 1 ⦄ }");
      rejects (absurd "_ () = Setω") "not in scope: Setω";
      (* agx refuses what it does not follow: a name that two openings
         bring, which Agda rejects as well, and forms that bind or define,
         which Agda accepts. *)
      List.iter
        (fun body ->
          rejects (absurd body)
            "unsupported: the right-hand side of an absurd clause")
        [
          "_ () = amb";
          "_ () = let z = 1 in z";
          "_ () = λ where zero → zero";
          "_ () = λ (zero , y) → y";
          "_ () = ∀ {@(tactic M.p) z : ℕ} → ℕ";
        ];
      rejects (absurd "_ () = Set\n  where x = 1") "auxiliary declarations");
  it "should keep the strict hierarchy separate without cumulativity" (fun () ->
      let options = "{-# OPTIONS --two-level #-}\n" in
      accepts ~options
        {|
open import Agda.Primitive
Small : SSet₁
Small = SSet
Large : SSetω₁
Large = SSetω
Family : SSetω
Family = (ℓ : Level) → SSet ℓ
|};
      rejects ~options "bad : Set → SSet\nbad A = A\n" "Set !=< SSet";
      rejects ~options
        "bad : ℕ → SSet → ℕ\nbad zero _ = zero\nbad (suc n) _ = n\n"
        "Cannot eliminate fibrant type";
      rejects ~bare:true
        ~options:"{-# OPTIONS --two-level --no-universe-polymorphism #-}\n"
        "module test where\nopen import Agda.Primitive\nX = SSet lzero\n"
        "Universe polymorphism is disabled");
  it "should compare omega indices under the importing module's options"
    (fun () ->
      let omega = "{-# OPTIONS --omega-in-omega #-}\n" in
      let import = "open import Agda.Primitive\n" in
      let big = "Big : Setω\nBig = Setω₁\n" in
      let small = "Small : Set\nSmall = Set\n" in
      let enabled = ("Enabled", omega ^ "module Enabled where\n" ^ import ^ big)
      and ordinary = ("Ordinary", "module Ordinary where\n" ^ import) in
      accepts ~bare:true ~options:omega ~modules:[ ordinary ]
        (import ^ "import Ordinary\n" ^ big);
      rejects ~bare:true ~modules:[ enabled ]
        (import ^ "import Enabled\n" ^ big)
        "!=<";
      rejects ~bare:true ~options:omega (import ^ small) "!=<";
      rejects ~bare:true ~options:"{-# OPTIONS --omega-in-omega --prop #-}\n"
        (import ^ "NotAProp : Propω\nNotAProp = Setω\n")
        "!=<";
      rejects ~bare:true ~options:"{-# OPTIONS --omega-in-omega --safe #-}\n"
        (import ^ big) "SafeFlagPragma";
      accepts ~bare:true
        ~options:
          "{-# OPTIONS --omega-in-omega --two-level --prop --cumulativity #-}\n"
        (import ^ big ^ "Strict : SSetω\nStrict = SSetω₁\n"
       ^ "Proofs : Setω\nProofs = Propω₁\n" ^ "up : Setω₁ → SSetω\nup A = A\n"));
  it "should refuse sorts and record values that the scope withholds" (fun () ->
      (* Pinned Agda 2.8.0 rejects both modules. *)
      rejects "open import Agda.Primitive\nX : SSet₁\nX = SSet\n"
        "Universe SSet is disabled (use option --two-level to enable SSet)";
      (* Inferred without a signature too, and a special sort takes no
         argument. *)
      rejects "open import Agda.Primitive\nX = SSet\n"
        "Universe SSet is disabled (use option --two-level to enable SSet)";
      rejects ~options:"{-# OPTIONS --level-universe #-}\n"
        "open import Agda.Primitive\nX = LevelUniv Set\n"
        "LevelUniv takes no arguments";
      rejects
        {|
abstract
  record R : Set where
    field a : ℕ

r : R
r = record { a = 1 }
|}
        "Constructor of R is abstract, thus, not in scope here")

(* Generated uses of erased variables and definitions compared with pinned
   Agda 2.8.0. *)
let () =
  describe "erasure differential" @@ fun it ->
  (* A linear congruential generator, so the cases do not depend on the
     standard library's [Random]. *)
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let choose state list = List.nth list (pick state (List.length list)) in
  (* A record and a data type with an erased field, then one to four
     functions over ℕ whose parameters are erased at random. A function is
     sometimes erased itself. Each body uses variables, erased or not, in
     positions that are erased or not: arguments of the earlier functions,
     the fields of [W] and [R], the index of an equation, and the type of a
     lambda's binder. *)
  let generate state =
    let functions = 1 + pick state 4 in
    let arity = Array.init functions (fun _ -> 1 + pick state 3) in
    let erased_parameter =
      Array.init functions (fun f ->
          Array.init arity.(f) (fun _ -> pick state 3 = 0))
    in
    let erased_definition = Array.init functions (fun _ -> pick state 6 = 0) in
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    add
      "data W : Set where\n\
      \  w : @0 ℕ → ℕ → W\n\
       record R : Set where\n\
      \  constructor r\n\
      \  field\n\
      \    @0 hidden : ℕ\n\
      \    shown : ℕ\n\
       open R\n";
    (* [g] reads one field of [w]: the erased one only sometimes. *)
    add
      (Printf.sprintf "g : W → ℕ\ng (w a b) = %s\n"
         (choose state
            [ "b"; "b"; "b"; "suc b"; "b + b"; "zero"; "a"; "a + b" ]));
    (* The functions are sometimes inside a module with an erased parameter
       [p] and a kept parameter [q]. *)
    let inside = pick state 2 = 0 in
    let indent = if inside then "  " else "" in
    if inside then add "module M (@0 p : ℕ) (q : ℕ) where\n";
    for f = 0 to functions - 1 do
      let variables = List.init arity.(f) (Printf.sprintf "x%d") in
      let all = if inside then variables @ [ "p"; "q" ] else variables in
      let scope = ref all in
      (* In an erased position anything in scope may be used. *)
      let rec expression ~erased depth =
        let atom () =
          match pick state 5 with
          | 0 -> "zero"
          | _ when !scope = [] -> "zero"
          | _ -> choose state !scope
        in
        if depth = 0 then atom ()
        else
          let sub () = expression ~erased (depth - 1) in
          match pick state 11 with
          | 0 | 1 -> atom ()
          | 2 -> "(suc " ^ sub () ^ ")"
          | 3 -> "(" ^ sub () ^ " + " ^ sub () ^ ")"
          | 4 ->
              "(g (w "
              ^ expression ~erased:true (depth - 1)
              ^ " " ^ sub () ^ "))"
          | 5 -> (
              let record =
                "(r " ^ expression ~erased:true (depth - 1) ^ " " ^ sub () ^ ")"
              in
              match pick state 3 with
              | 0 -> "(hidden " ^ record ^ ")"
              | _ -> "(shown " ^ record ^ ")")
          | 6 ->
              (* The binder is erased, so the body may only mention it in
                 erased positions. *)
              let body = choose state [ "z"; "zero"; "(suc zero)" ] in
              "((λ (@0 z : ℕ) → " ^ body ^ ") " ^ sub () ^ ")"
          | 7 ->
              "(proof "
              ^ expression ~erased:true (depth - 1)
              ^ " refl " ^ sub () ^ ")"
          | _ when f = 0 -> atom ()
          | _ ->
              let callee = pick state f in
              let arguments =
                List.init arity.(callee) (fun k ->
                    expression
                      ~erased:(erased || erased_parameter.(callee).(k))
                      (depth - 1))
              in
              "(f" ^ string_of_int callee ^ " "
              ^ String.concat " " arguments
              ^ ")"
      in
      let binders =
        List.mapi
          (fun k name ->
            if erased_parameter.(f).(k) then "(@0 " ^ name ^ " : ℕ) → "
            else "(" ^ name ^ " : ℕ) → ")
          variables
      in
      add
        (Printf.sprintf "%s%sf%d : %sℕ\n" indent
           (if erased_definition.(f) then "@0 " else "")
           f (String.concat "" binders));
      let clause patterns =
        add
          (Printf.sprintf "%sf%d %s = %s\n" indent f
             (String.concat " " patterns)
             (expression ~erased:erased_definition.(f) (1 + pick state 3)))
      in
      (* Splitting on the first parameter is refused when it is erased. *)
      if pick state 4 = 0 then (
        let rest = List.tl variables in
        scope := List.tl all;
        clause ("zero" :: rest);
        scope := all;
        clause ("(suc x0)" :: rest))
      else clause variables
    done;
    (if inside then
       let f = functions - 1 in
       add
         (Printf.sprintf "top : ℕ\ntop = M.f%d zero (suc zero)%s\n" f
            (String.concat "" (List.init arity.(f) (fun _ -> " zero")))));
    Buffer.contents buffer
  in
  let source name body =
    "{-# OPTIONS --erasure #-}\nmodule " ^ name ^ " where\n"
    ^ Source_cases.prelude
    ^ "proof : (@0 n : ℕ) → n ≡ n → ℕ → ℕ\nproof n _ m = m\n" ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "E%d" i, generate state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 2, in order:
     [A]ccepted or [R]ejected. Every rejection is VariableIsErased or
     DefinitionIsErased, and agx agrees on every case. *)
  let agda =
    "ARRRRARRRRRRRRRRRRRRARARARRRRRRRRRRRARRRRRRRARRRRRRRRRRRARRARRRRRRRRRRAARARRRARRARARARRARRRRRARARRRRRRRRRARARRRAAARRARRRAARRRARRRRARRRRRAARARRRARRRRRRRARRRARRRRRRAARRRARARARRARRRRARRRRRAARRAARRRRAARRRRRRRRRRRRRARAARRARRRRRRRRAARRARARARRRARARARAARRRARRRRRARRAARRARRRRRRRRRRRRRRRARRRARRRRARRRRRARRRRRRRRRRRARRRRRARRRRRARRRRRRRRRRARRRRRRARRARARRRARRRRRRRRRRRRRARRRRRRRRARRRARRRRRRRRRRAARRARRAARRRARRRARRRARARRRRRRRAAAARARRRRRARRRRRRRRRRRARRRRRARRRARRRRRRRRRRRRRRRRAARRRRARRRRRRRRRRRRRRAARRRARRRARARRRRARRRRARRRRRARRRRRRRAARRRRARRRRRRRRRRAARRRRARRRRARRRRRARRRRRAARRRARRAARARRRRRARRRRARRAARAARRRRRRRRRRRRRRRRRRARAARRRRARRRRRRRRRAAARRRARRRRRARRAARARRRARRRRRRRARRRRRRRARRRARRRARRRRAARRRRAARARRRRRRARRRRAARRARRAARRRARRRRRARAARRRRRARRAARRRRRARRRARRRRARRRRRRRRRRRRRRRRRRRARAARARRRRRRRRRRRRARRRRRRRRRRRRRAARRRRRARRRAARRRRRRARRRRRRRRARARRRRARRRARARARARRRRRRAAARRRRRRARRRRRRRRRRRRRRAARRRRRRRRARRRARARARRRRRARRRRARRRRRRRAAARARRARRRRRRRRAARRRRARRARARRRRARRRRRRRARRARRARRRRRRRARRRRRRRARARRARRRRRRRRRRRARRRRRRARARARRRRRRRRRRRRARRRARRARRRRARRRRRARRRRRRRRRRRRARRARAARRRRRRRRRRRRRRRRRRRAARARAARAARRRRRRAARRAARRAARRRRRARRRARARRRRAARAARRAARRRRRRRRRRRRARARRRRRARAARRRRRARRRRRARARRRRRRARRRRRARRRRRRRRRRRRRRRRRRRRARAARARRRRRRARRRRRRRRARRRARRRRAARRRRAARRRARRRRRRRRRRARRRRARRRRRRARRARRRRRAARRRRRRRRARARRAARRRRRRRRRRARRRRRRRRRRRRRRARRARRARRRRRARRRRRRARRRRRARRRRRARRRRRRRRRRRRRRRRAARRRARRRRRRRRRRRRARRARRRRRRRRRRRRRRRRRRARRARRARRRRRARAAARARRRRARARRRRRRRAARRRRRRRRRRRARRRRRRRRRRAAARRRRRRRARRRRRRRRRRRRRRRRRRRRRAAARAARRRRRRRRRRRRRRRRRRRRRRRRRRARRARRARRARAAARRRRRARAARRRRARRARARRRRARRARARRRAARRRRRRRRRRRRRRRARRARARRRRRRARRRRARRRRRRARARRARRRRAARRRRRRRRRRRARRRRARARRAARARRARRRARRRRARARRRRRRARRARARARARRRRRRRRRRRARRRARRRRRARRRRRARARRRARRRRRRRRARRARRRAARRRRARRRRRRRRRRRRRRRRRRARARRRRRRRRRRRRRRRRARRRRRAARRRRRARRARRRRRRRRRAARRARARARRRRARRRRRRRARRRRRAARRRRRRRRRRARRRRRRRRRRRRRARRRRARRRRRARRRRRRRARRRRAAARRRARRARAAARRRRARRRARRRRRARRRRRRRARRRRRRRRRRRRARRRRRRRARRRARRRRRRRRRRRRRRRRRRRAARRRARRARRAARRRRRRRRRRRRARRRRRRARRAARRRRRARRRRRRRRRARRRRARARRRRRRRAARARRRRRRRRRRARRRRARRARRRARRRRARRRRRRRARRRARRRRRRARRRRRARRRRARRARRRRRRRRARRARRRRARRRRRRRRRRRRRARRRRAARRRRRRARARRRRRAAARRRRRRRRARRRRRARAARRRRRARRRRRRRRRRRAARARAARRRRRRRARRRRRRRAARRARRRARARARRRRAARRARRARRAARRARARAAARRRRAARRARRRRRRRRAARAARRRRRRARARRRARRARRARRRRRRRRRRRRRRRRRRRRRRRRRARARRRRRARRARARARRAARRARRRRRRRRRARRRAAARRARARRARARRARARRRARRRRRARRRARARRRRRRRARRRRARRARAARRRRRARARRRRARRRRRRRRRRARRRRRARRRRAARARRRRRARRRRARRRRRRRRRRRRRARARRRAARARRRRAARARRRRRRRRARRRRRRRRRRRRRRRARARAARRRRRRRARRRRRRARRRRRRRRARRRRRRRAARRRRRRARRRAARRRRARRRRRRAARARRRARRRARRAARARARARRRRRRARRRRARRRRRRARRRRRRRRRRARARRRRRARRRRARRRARRRRRRRRRRRRARRRRRRRRRRRRRRRRARRRRRRRRARRRRRRRRARRRRARRARRRRARARRRRRRARRRRRRRRAAARRRRAARRRRRRARRRRRRRRRRRRARARRRRRRRRRRRRRRRRRARRRARRRARRRARRRRARRRRRRARRRRRRRRARRRRRARRRRRRRRRRRARRRRRARRRRRRRARRRAAAAAARAARRRRRRARARRRRARRRRRRRARRRRRRRARRRRRRRRRRARRRRRRRRRARRRRARRRARRRRRRRRRRRARRRARRRRRARRRRRARRRRARRRARRARRARRARRRRRRRRRRRRRRRRRRRRRRRARRRRRRRRAARRRRRRRRRAARAARRRRRRRRRRRRRRRAARRRRRRARARR"
  in
  it "should decide generated erasure uses as pinned Agda does" (fun () ->
      let cases = cases 2 3000 in
      Test.equal_string ~expected:"4b48be0d2baef65915fd2c13d61d9ac3"
        (Digest.to_hex
           (Digest.string (String.concat "\000" (List.map snd cases))));
      let disagree = ref [] in
      List.iteri
        (fun i (name, body) ->
          let actual = verdict name body in
          if actual <> agda.[i] then
            disagree :=
              Printf.sprintf "E%d: agx %c, Agda %c\n%s" i actual agda.[i] body
              :: !disagree)
        cases;
      match List.rev !disagree with
      | [] -> ()
      | first :: _ as all ->
          Test.failf "%d cases disagree; the first:\n%s" (List.length all) first);
  match Sys.getenv_opt "AGX_ERASURE_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_ERASURE_SEED") in
          let count = int_of_string (Sys.getenv "AGX_ERASURE_COUNT") in
          List.iter
            (fun (name, body) ->
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel (source name body);
              close_out channel;
              Printf.printf "%s %c\n" name (verdict name body))
            (cases seed count))
  | None -> ()

(* Generated uses of irrelevant variables and of Prop, compared with pinned
   Agda 2.8.0. *)
let () =
  describe "irrelevance differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let choose state list = List.nth list (pick state (List.length list)) in
  (* Parameter kinds: a relevant or irrelevant number or Boolean, a proof of
     the Prop [P], a squashed number, or a proof of the empty Prop [Q]. *)
  let binder kind name =
    match kind with
    | `N -> "(" ^ name ^ " : ℕ)"
    | `IN -> ".(" ^ name ^ " : ℕ)"
    | `B -> "(" ^ name ^ " : Bool)"
    | `IB -> ".(" ^ name ^ " : Bool)"
    | `P -> "(" ^ name ^ " : P)"
    | `S -> "(" ^ name ^ " : Sq ℕ)"
    | `Q -> "(" ^ name ^ " : Q)"
  in
  (* Functions whose parameters have random kinds, with bodies that use the
     parameters in relevant and irrelevant positions, sometimes wrongly; a
     quarter split on their first parameter. Then a few fixed equations,
     some of which hold only by irrelevance. *)
  let generate state =
    let functions = 1 + pick state 3 in
    let kinds =
      Array.init functions (fun _ ->
          Array.init
            (1 + pick state 3)
            (fun _ -> choose state [ `N; `N; `IN; `IN; `B; `IB; `P; `S; `Q ]))
    in
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    for f = 0 to functions - 1 do
      let ks = kinds.(f) in
      let arity = Array.length ks in
      let names = Array.init arity (fun i -> Printf.sprintf "x%d" i) in
      let split = pick state 4 = 0 in
      (* Variables in scope by kind; a split may bind a number. *)
      let vars = ref [] in
      for i = 0 to arity - 1 do
        vars := (ks.(i), names.(i)) :: !vars
      done;
      let of_kind wanted =
        List.filter (fun (k, _) -> List.mem k wanted) !vars
      in
      let var wanted fallback =
        match of_kind wanted with
        | [] -> fallback
        | some -> snd (choose state some)
      in
      let mistake () = pick state 8 = 0 in
      let rec number depth =
        match pick state (if depth = 0 then 2 else 5) with
        | 0 -> "zero"
        | 1 -> if mistake () then var [ `IN ] "zero" else var [ `N ] "zero"
        | 2 -> "(suc " ^ number (depth - 1) ^ ")"
        | 3 -> "(k " ^ var [ `N; `IN ] "zero" ^ " " ^ number (depth - 1) ^ ")"
        | _ when f > 0 ->
            let g = pick state f in
            (* A closed proof of the empty Q does not exist. *)
            if Array.mem `Q kinds.(g) && of_kind [ `Q ] = [] then "zero"
            else
              "(f" ^ string_of_int g ^ " "
              ^ String.concat " "
                  (Array.to_list
                     (Array.map
                        (function
                          | `N -> number (depth - 1)
                          | `IN -> var [ `N; `IN ] "zero"
                          | `B ->
                              if mistake () then var [ `IB ] "true"
                              else var [ `B ] "true"
                          | `IB -> var [ `B; `IB ] "false"
                          | `P -> var [ `P ] "p"
                          | `S -> var [ `S ] "(sq zero)"
                          | `Q -> var [ `Q ] "q")
                        kinds.(g)))
              ^ ")"
        | _ -> var [ `N ] "zero"
      in
      add
        (Printf.sprintf "f%d : %s → ℕ\n" f
           (String.concat " → "
              (Array.to_list (Array.mapi (fun i k -> binder k names.(i)) ks))));
      let rest = String.concat " " (List.tl (Array.to_list names)) in
      let clause first =
        add (Printf.sprintf "f%d %s %s = %s\n" f first rest (number 2))
      in
      if split then (
        let first = names.(0) in
        vars := List.filter (fun (_, name) -> name <> first) !vars;
        match ks.(0) with
        | `B | `IB ->
            clause "true";
            clause "false"
        | `N | `IN ->
            clause "zero";
            vars := (`N, "m") :: !vars;
            clause "(suc m)"
        | `P -> clause "p"
        | `S ->
            vars := (`N, "m") :: !vars;
            clause "(sq m)"
        | `Q -> add (Printf.sprintf "f%d () %s\n" f rest))
      else clause names.(0)
    done;
    for e = 0 to pick state 3 - 1 do
      add
        (choose state
           [
             Printf.sprintf "e%d : (g : .ℕ → ℕ) → g 0 ≡ g 1\ne%d g = refl\n" e e;
             Printf.sprintf "e%d : (g : ℕ → ℕ) → g 0 ≡ g 1\ne%d g = refl\n" e e;
             Printf.sprintf "e%d : d 0 1 ≡ d 1 1\ne%d = refl\n" e e;
             Printf.sprintf "e%d : d 0 0 ≡ d 0 1\ne%d = refl\n" e e;
             Printf.sprintf
               "e%d : (F : P → Set) (x y : P) → F x → F y\ne%d F x y z = z\n" e
               e;
             Printf.sprintf
               "e%d : (F : Sq ℕ → Set) → F (sq 0) → F (sq 1)\ne%d F z = z\n" e e;
             Printf.sprintf
               "e%d : (F : Sq ℕ → Set) (x : ℕ) → F (sq x) → F (sq 1)\n\
                e%d F x z = z\n"
               e e;
             Printf.sprintf "e%d : .(n : ℕ) → n ≡ n → ℕ\ne%d n _ = 0\n" e e;
             Printf.sprintf "e%d : Sq ℕ → Set\ne%d (sq _) = ℕ\n" e e;
             Printf.sprintf "e%d : Q → ℕ\ne%d ()\n" e e;
             Printf.sprintf "e%d : .Q → ℕ\ne%d ()\n" e e;
             Printf.sprintf "e%d : .(b : Bool) → ℕ\ne%d b = k b 0\n" e e;
             Printf.sprintf "e%d : (x : P) → Sq ℕ\ne%d p = sq 0\n" e e;
             Printf.sprintf
               "e%d : (h : .ℕ → ℕ) .(n : ℕ) → h n ≡ h 0\ne%d h n = refl\n" e e;
           ])
    done;
    Buffer.contents buffer
  in
  let source name body =
    "{-# OPTIONS --prop #-}\nmodule " ^ name ^ " where\n" ^ Source_cases.prelude
    ^ "data P : Prop where\n\
      \  p : P\n\
       data Q : Prop where\n\
       data Sq (A : Set) : Prop where\n\
      \  sq : A → Sq A\n\
       data D : Set where\n\
      \  d : .ℕ → ℕ → D\n\
       k : .ℕ → ℕ → ℕ\n\
       k _ m = m\n" ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "I%d" i, generate state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 2, in order:
     [A]ccepted or [R]ejected. The rejections are SplitInProp,
     SplitOnIrrelevant, UnequalTerms, and VariableIsIrrelevant, and agx
     agrees on every case. *)
  let agda =
    "RRRRAAAAARAARAAARRARARRAAAARAAARRAARRAARAAARRARARRRRARRAAARARRRAAARAARARARRRAARARARAARRRAARAARRRARRRARRARAARRRARRRRRAAAARRRRAARARRRRRARAAAARARAARRRARARRRARRRAARARRAAAARAAAARRRRRAARRRAARARAAARARARRAAARRRRRAAAAARAAAAAAAARARARAARRRRRAAAAARRAAARARRARRAAARARAARARAAAARRARAAAAAAARRARRRARAAAAARARARAAARARRARRAARRAARRARRRARRARRRARRARRARAAAAARRRAARRRAARRAAARARAARRRAARRAARRARARRRRARRAARAARRRRRRARAAAAARARRAAAARRRRRARRARAAARAAAARAAARRARRAAARRRRARAARAAARRRAARARARARAARAAAAAAAAARAARAAARAAARRRARARAAARAAAARAARARRARARARAARAARRAAAAARRRRARRRRAARRAAAARRRRAAARARARRRAAAAARAAAARRRRRRARAAARRRRRARRRAARARRAAARARRRAAAAARARRAAAARARARRRRRRAARARRRRAAARARRRRRARRARAAARRAAAAAAAARRARAAARRAAARRARRARAARAAARARRARRRRRARRRAAARRARAARAARAAARARRARARRRAARRRRARRARAAARRARRARARRRAARARRRRRRAARRAAAAARRAAAAAAARRAARARAARRRRRRARRRRRRRRRRAARRAAAAAARRAAAARARARAARAARARARRARAARARRAARARRARARRARRRRRRRRAARAARAARARRRAAARRARRRRAARAARARRRAAAAAARARAARARRRAAARRRAARRARAARRRARRARARRAAAAARAAAAARRARARRRAARRRAAAAARRARAAARRRRAAARRAAAARRRAARRRRRAAAARRAAARAARARRARAARARRAARRRAAARRRRRAAAARAARARARAARARARARARARRRRRRRRARAAAARRAAARRAARRRAAAARAAARARRARRRAAAARARAAAARARARAAAARAARAAAARRRRAARRARRRRRRRAAAARRRAARARARARARAARAAAARARARAAAAARARRARRARRRAAAAARRARAAARRRRRAARRRARARAAAARARRRRRRAARAARRRRRARAARARARRRARARRAARARARRARAARRRARARAARARARARRRRARRRRAARRARRARAARRRRRAAARAAARRRAARARRRRARAARRRAAAARRRAARRRAARAAARRAAAAARARARRRAARAARRRAARRRAAARARRARRRRAARRRARRARRRRRARARARARRARRRARRRAAAARAAARAAARARRARARRRAARRRAARRRRRRRRRARRARRAAAAAARARRARRAAARARAARRRAARAAARRARRAARAAARAAAARRARAAAAARAARRAAAAAARRAAAARAARAARRRRRARAARRRARRARAAARRRRRRRARRARRARRRRARRARRRRARAAARARRAARARAARARAARAARAAAAAAARRRRAAAARRAAAARARRRRARARARAAARARAAAAAAARARARRAARARAARARRRRAAARARAARAARAAAARARAARAARAAAAAARRARAARAAARARRARRAARAAAARAAAAARARRARRRAAARARARAAARAARAAARAAAARRRAARRAARARRRRRARRRRRARRRAAAAARRARRRARRRARARARRRARARARARARAAAARRRAAARRRARARARAARAARRRRRRAARARRRRAAAAAARARRAAAAARAAAAAAARARRRAARRAARAAAARRAAAAARAAAAARRAAAARARARRRRRARAARRARAAARAARRARRRARRRRRAARAAAAAARAAAAAARRARRARRARARARAAAARARARRRARRRARRARRARAAAAARAARARAAARARARARRRRAARARRRRRRAAARRARRAAAAAARRARRRAAARARARRRRRAARRRRRAAARAAAAAARAAARARRARARARRRAAAARRAARRAARAARAARARRRARRAAAAARAAARRRRAAARRARARRRRARRRRARARRRRAAARRRRRRAARARAAAARARRAAAARRRRRAARAARARARRRAARARAAAAAARRARAARAAAAAARRRRARAARRRRAARAARRAARAAARARRRARAAARARRRAARRARRARRRRAAAAAARRRAAAARAAAARRAAARRARRAAARAARAAARARRARARRAARRARRARAAAAARARAARARRAARRRRRAARRRARARRRRARRRRRRRRARARRAAAARRARRARARAAAAARARRRRRRRARARARRRARRARRARRAARRARAARAARAARARARRAAAAARRARRRRRRRAAAARRRRAAAARRRRAAAARARRRRARARAARRAAARAAARRARAAAAARAAAARAAAARRAARRAAAAARRARAAARRAARRRAARRRRAARRAAARRAAAAARAAARRAARAAAAARARRARRARARRAAAAAARARRAAAAARAARRRAARRARAAARRARRRRARRAAARAAARRRRRARAARARAARRARARRRARAARARAAARRAARRRARRAARRRRRRARRARRRARRAAAAARAARAARAAARARARRAAAAARRRRRARRRRAAARRRAARAARRRAARAARRRARRRRRARRAAAARAAAARRARARAAAAARRARARAARAARAAAAARAAARRARARARRARAARAARRARAARARRRRARRRRARRRARRRAAAARAARARAAAARRAARARRAARRAAAARRARAAAAAARRARAARAARARAARARRRAAAARRAARRRRARARRAAARARRRRARRARARAARRARRARRRAAAAARRRRAAAAAARARRARRRRRAARRRARRAAARARAARAA"
  in
  it "should decide generated irrelevant uses as pinned Agda does" (fun () ->
      let cases = cases 2 3000 in
      Test.equal_string ~expected:"b659d4a096ad1f4e614a708ef8ee5144"
        (Digest.to_hex
           (Digest.string (String.concat "\000" (List.map snd cases))));
      let disagree = ref [] in
      List.iteri
        (fun i (name, body) ->
          let actual = verdict name body in
          if actual <> agda.[i] then
            disagree :=
              Printf.sprintf "I%d: agx %c, Agda %c\n%s" i actual agda.[i] body
              :: !disagree)
        cases;
      match List.rev !disagree with
      | [] -> ()
      | first :: _ as all ->
          Test.failf "%d cases disagree; the first:\n%s" (List.length all) first);
  match Sys.getenv_opt "AGX_IRRELEVANCE_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_IRRELEVANCE_SEED") in
          let count = int_of_string (Sys.getenv "AGX_IRRELEVANCE_COUNT") in
          List.iter
            (fun (name, body) ->
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel (source name body);
              close_out channel;
              Printf.printf "%s %c\n" name (verdict name body))
            (cases seed count))
  | None -> ()
