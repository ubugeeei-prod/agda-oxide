let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head order" @@ fun it ->
  Equality_motives_test.register it;
  it "should use both equality endpoints before checking an independent input"
    (fun () ->
      let source target argument =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

data Empty : Set where
Input : Bool → Set
Input true = Empty → Nat
Input false = Nat
keep : Bool → Bool
keep b = b
law : {b : Bool} → Input b → keep b ≡ b
law _ = refl
sample : %s
sample = law %s|}
          target argument
      in
      accepts ~bare:true (source "true ≡ true" "(λ ())");
      accepts ~bare:true (source "false ≡ false" "zero");
      let reject target argument =
        rejects ~bare:true (source target argument)
      in
      reject "true ≡ false" "(λ ())" "!=<";
      reject "false ≡ false" "(λ ())" "remaining type is Nat";
      reject "true ≡ true" "_" "unsolved metavariable");
  it "should infer the hidden input of a callback in a local pair map"
    (fun () ->
      let source mapper operand pair value =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)
infixr 0 _$_
_$_ : {A B : Set} → (A → B) → A → B
f $ x = f x
id : {A : Set} → A → A
id x = x
map : {A B : Set} {C : A → Set} {D : B → Set} → (f : A → B) → (∀ {x} → C x → D (f x)) → Σ A C → Σ B D
map f g (x , y) = f x , g y
data P : Nat → Set where
  p : (n : Nat) → P n
F = {n : Nat} → P n → Nat
h : F
h {n} _ = n
pair : Σ Nat (λ _ → F)
pair = zero , h
sample : Nat
sample = let b , c = map %s (λ hyp → hyp %s) $ %s in c
proof : sample ≡ %s
proof = refl|}
          mapper operand pair value
      in
      let check operand value =
        accepts ~bare:true (source "id" operand "pair" value)
      in
      check "(p zero)" "zero";
      check "(p (suc zero))" "suc zero";
      let reject arg value msg =
        rejects ~bare:true (source "id" arg value "zero") msg
      in
      reject "zero" "pair" "Nat !=< P";
      reject "_" "pair" "unsolved metavariable";
      reject "(p zero)" "_" "unsolved metavariable";
      rejects ~bare:true
        (source "(λ _ → _)" "(p zero)" "pair" "zero")
        "unsolved metavariable");
  it "should let the target determine a projection before a local split"
    (fun () ->
      let source fields target projection =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
data N : Set where z f : N
pick : N → N
pick z = z
pick f = f
data Step : N → N → Set where rr : {x : N} → Step x x
data P (v : N) : Set where mk : P v
record Pair (X Y : Set) : Set where
  constructor _,_
  field left : X
        right : Y
open Pair using (right)
record Config : Set where
  field
    %s : N
module Inner (r : Config) where
  open Config r
  data Related (v : N) : Set where
    level : (s ≡ z → Step v z) → Related v
  opaque
    expose : {v : N} → Pair N (Related v → P v)
    expose = f , λ _ → mk
    check : P (pick %s)
    check = %s (level (λ { refl → rr }))
|}
          fields target projection
      in
      List.iter
        (fun fields ->
          List.iter
            (fun projection ->
              accepts ~bare:true (source fields "s" projection);
              rejects ~bare:true (source fields "f" projection) "!=<")
            [ "expose .right"; "right expose" ])
        [ "k s"; "k s tail" ]);
  it "should determine an omitted index before resolving a projection"
    (fun () ->
      let source index =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Empty : Set where
absurd : {A : Set} → Empty → A
absurd ()
record R : Set where
  field lower : Empty
record S : Set where
  field lower : Nat
open R using (lower)
open S using (lower)

Fam : Nat → Set
Fam zero = R
Fam (suc _) = S

test : (P : Nat → Set) → ((n : Nat) → ((y : Nat) → Fam n → P y) → P n) → P %s
test P ih = ih _ λ y lt → absurd (lower lt)
|}
          index
      in
      accepts ~bare:true (source "zero");
      rejects ~bare:true (source "(suc zero)") "Nat !=< Empty");
  it "should check the producer before splitting a composed relation" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source branch =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (zero)
record Box (P Q : Bool → Bool → Set) : Set₁ where
  field step : (x y : Bool) → P x y → Q x y
make : {P Q : Bool → Bool → Set} → ((x y : Bool) → P x y → Q x y) → (p : Box P Q) → Box P Q
make f _ .Box.step = f
_∘_ : {A : Set₁} {B : A → Set₁} {C : (a : A) → B a → Set₁}
      → ({a : A} (b : B a) → C a b) → (f : (a : A) → B a) → (a : A) → C a (f a)
(f ∘ g) x = f (g x)
id : {A : Set₁} → A → A
id x = x
test : Box (λ _ _ → Bool) (λ _ _ → Bool) → Box (λ _ _ → Bool) (λ _ _ → Bool)
test = make (λ { true x b → %s ; false x b → b }) ∘ id
|}
          branch
      in
      accepts ~options ~bare:true (source "b");
      rejects ~options ~bare:true (source "zero") "Nat !=< Bool");
  it "should infer the result of a pair section after a dependent map"
    (fun () ->
      let source first =
        Printf.sprintf
          {|
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Primitive using (_⊔_)

infixr 4 _×_
_×_ : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
A × B = Σ A λ _ → B

_∘_ : ∀ {a b c} {A : Set a} {B : A → Set b} {C : {x : A} → B x → Set c} →
      (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) →
      ((x : A) → C (g x))
f ∘ g = λ x → f (g x)

proj₁ : ∀ {a b} {A : Set a} {B : A → Set b} → Σ A B → A
proj₁ = Σ.fst

map : ∀ {a b p q} {A : Set a} {B : Set b} {P : A → Set p} {Q : B → Set q} →
      (f : A → B) → (∀ {x} → P x → Q (f x)) →
      Σ A P → Σ B Q
map f g (x , y) = (f x , g y)

id : ∀ {a} {A : Set a} → A → A
id x = x

example : Nat × Nat × Nat → %s × Nat × Nat
example = (_ ,_) ∘ map id proj₁
|}
          first
      in
      accepts ~bare:true (source "⊤");
      rejects ~bare:true (source "Nat") "unsolved metavariable");
  it "should recover the source family before checking a dependent map"
    (fun () ->
      let source proof =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

map : {A B : Set} {C : A → Set} (D : B → Set) →
      (f : A → B) → ((x : A) → C x → D (f x)) → Σ A C → Σ B D
map D f g (x , y) = f x , g x y

Fn = Nat → Nat
Good : Fn → Set
Good f = {x y : Nat} → f x ≡ f y

Input = Σ Fn Good
Target = Σ Fn (λ _ → Nat)

pre : Fn → Target
fst (pre f) = f
snd (pre f) = zero

pres : (h : Input) → Good (fst h)
pres h = snd h

mapped : Input → Σ Target (λ h → Good (fst h))
mapped = map (λ h → Good (fst h)) pre (%s)
|}
          proof
      in
      let check f = accepts ~bare:true (source f) in
      check "λ f μ → pres (f , μ)";
      check "λ f → λ μ → pres (f , μ)";
      check "λ f μ → pres (f , λ {x} {y} → μ {x} {y})";
      rejects ~bare:true (source "λ f μ → pres (f , zero)") "Nat !=<";
      rejects ~bare:true (source "λ f μ → pres (f , _)") "unsolved metavariable");
  it "should infer the source endpoints before checking uncurried clauses"
    (fun () ->
      let options = "{-# OPTIONS --cubical --lossy-unification #-}\n" in
      let source edge =
        {|module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool
data Susp : Set where
  north south : Susp
  merid : Bool → north ≡ south
open import Agda.Builtin.Sigma
open import Agda.Primitive.Cubical
uncurry : {A : Set} {B : A → Set} {C : (x : A) → B x → Set} →
          ((a : A) (b : B a) → C a b) → (x : Σ A B) → C (fst x) (snd x)
uncurry f (a , b) = f a b
lhs rhs : Σ Susp (λ _ → Bool) → Susp
lhs x = fst x
rhs x = fst x
funExt : {A : Set} {B : A → I → Set}
  {f : (x : A) → B x i0} {g : (x : A) → B x i1}
  → ((x : A) → PathP (B x) (f x) (g x))
  → PathP (λ i → (x : A) → B x i) f g
funExt p i x = p x i
cong : {A : Set} {B : A → Set} {x y : A} (f : (a : A) → B a) (p : x ≡ y) → PathP (λ i → B (p i)) (f x) (f y)
cong f p i = f (p i)
refl : {x : Susp} → x ≡ x
refl {x} _ = x
data Wrap (A : Set) : Set where
  wrap : A → Wrap A
test : wrap lhs ≡ wrap rhs
test = cong wrap (funExt (uncurry (λ { north y → refl ; south y → refl ; (merid a i) y j → merid |}
        ^ edge ^ {| i })))
|}
      in
      accepts ~options ~bare:true (source "a");
      rejects ~options ~bare:true (source "y") "at the endpoint i0");
  it "should infer a path-valued input before checking an induction motive"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source body base =
        Printf.sprintf
          {|module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical using (i1)
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
postulate
  J : {A : Set} {x : A} (P : (y : A) → x ≡ y → Set) → P x refl
    → {y : A} (p : x ≡ y) → P y p
test : {A : Set} {x y : A} → x ≡ y → x ≡ y
test p = p

example : {A : Set} (x z : A) (q : x ≡ x) → refl ≡ q → refl {x = x} ≡ refl
example x z q = J (λ q r → test {x = q i1} {y = q i1} (λ i → %s) ≡ refl) %s
|}
          body base
      in
      accepts ~bare:true ~options (source "x" "refl");
      rejects ~bare:true ~options (source "z" "refl") "z != x";
      rejects ~bare:true ~options (source "x" "_") "unsolved metavariable");
  it
    "should use the missing pair in a dependent section before running a proof \
     macro" (fun () ->
      let source carrier =
        Printf.sprintf
          {|{-# OPTIONS --cubical #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
unpair : {A : Set} {B : A → Set} {C : (x : A) → B x → Set}
       → ((x : A) → (y : B x) → C x y) → (p : Σ A B) → C (p .fst) (p .snd)
unpair f (x , y) = f x y
_$_ = unpair
Pred : Set → Set
Pred X = X → X
g : {A : Set} → Pred A → A → A → A
g p x y = p y
step : Pred %s
step n = n
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote Pred ∷ []) (bindTC (inferType h) λ t →
    bindTC (reduce t) λ _ → unify h (def (quote step) []))
result : Σ Nat (λ _ → Nat) → Nat
result = g solve $_
|}
          carrier
      in
      accepts ~bare:true (source "Nat");
      rejects ~bare:true (source "Bool") "Bool → Bool !=< Nat → Nat");
  it "should infer projected endpoints before checking their common image"
    (fun () ->
      let source field codomain =
        Printf.sprintf
          {|
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
record E (A B : Set) : Set where
  field to : A → B
forward : {A B : Set} → E A B → A → B
forward = E.to
open E
postulate
  eqE : {A B : Set} (e : E A B) {x y : A} → E (to e x ≡ to e y) (x ≡ y)
r : {A : Set} (x : A) → x ≡ x
r x = refl
law : E Bool %s → true ≡ false
law e = %s (eqE e) (r _)
|}
          codomain field
      in
      List.iter
        (fun field ->
          accepts (source field "⊤");
          rejects (source field "Bool") "!=<")
        [ "to"; "forward" ]);
  it
    "should infer hidden function parameters from the equality before \
     substitution" (fun () ->
      let source argument =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_)
postulate
  subst : {A : Set₁} (P : A → Set) {x y : A} → x ≡ y → P x → P y
  R : Nat → Nat → Set
  F : Nat → {x y : Nat} → Nat → Nat → R x y → Set
  law : ∀ i j → (λ {x y} → F i {x} {y}) ≡ F j
test : ∀ i j a (r : R a a) → F i a a r → F j a a r
test i j a r p = subst (λ f → f _ _ r) (law i j) |}
        ^ argument ^ "\n"
      in
      accepts ~bare:true (source "p");
      rejects ~bare:true (source "r") "!=<");
  it "should use the proof's hidden domain before checking a congruence map"
    (fun () ->
      let source endpoint =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Unit using (⊤; tt)

postulate
  W : Set
  C : W → Set
  f g : {w : W} → ⊤ → C w
  law : ⊤ → (λ {w} → f {w}) ≡ g
  cong : ∀ {A B : Set} (h : A → B) {x y} → x ≡ y → h x ≡ h y

test : (w : W) → f {w} tt ≡ %s {w} tt
test w = cong (λ h → h tt) (law tt)
|}
          endpoint
      in
      accepts ~bare:true (source "g");
      rejects ~bare:true (source "f") "!=<");
  it "should infer an applied fold's accumulator from its lambda seed"
    (fun () ->
      let source body =
        {|open import Agda.Builtin.List using (List; []; _∷_)
fold : {A B : Set} → (A → B → B) → B → List A → B
fold f b [] = b
fold f b (x ∷ xs) = f x (fold f b xs)
count : List ℕ → ℕ → ℕ
count xs k = fold (λ where
  x f n → |}
        ^ body ^ ") (λ n → n) xs k\n"
      in
      accepts
        (source "f (suc n)"
       ^ "test : count (zero ∷ zero ∷ []) 3 ≡ 5\ntest = refl\n");
      rejects (source "f true") "!=<";
      rejects (source "f n" ^ "bad : count [] 1 ≡ 2\nbad = refl\n") "!=";
      rejects (source "f _") "unsolved");
  it "should use the path carrier for both sides of an overloaded section"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source section =
        {|module Demo where
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
data A : Set where
  _·_ : A → A → A
  e : A
  edge : e ≡ e
data B : Set where
  _·_ : B → B → B
  e : B

cong : {X : Set} {Y : X → Set} {x y : X} (f : (a : X) → Y a) (p : x ≡ y)
     → PathP (λ i → Y (p i)) (f x) (f y)
cong f p i = f (p i)

test : (e · e) ≡ (e · e)
test = cong |}
        ^ section ^ " edge\n"
      in
      accepts ~bare:true ~options (source "(_· e)");
      accepts ~bare:true ~options (source "(e ·_)");
      accepts ~bare:true ~options (source "(λ a → a · e)");
      rejects ~bare:true ~options (source "(_· B.e)") "!=<";
      rejects ~bare:true ~options (source "(_· _)") "unsolved metavariable");
  it "should infer the path carrier after checking a dependent index" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source carrier index proof =
        Printf.sprintf
          {|module Demo where
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Sigma using (Σ; _,_)
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} _ = x
is : Nat → Set → Set
is 0 A = Σ A (λ p → (q : A) → p ≡ q)
is _ A = A
record H (n : Nat) (A : Set) : Set where
  no-eta-equality
  field get : A
wrap : {A : Set} → (n : Nat) → is n A → {k : Nat} → H (n + k) A
wrap 0 (p , _) .H.get = p
wrap (Agda.Builtin.Nat.suc _) p .H.get = p
f : {x y : %s} → H 0 (x ≡ y)
f = wrap %d (refl , λ _ → %s)
|}
          carrier index proof
      in
      accepts ~bare:true ~options (source "⊤" 0 "refl");
      rejects ~bare:true ~options (source "Nat" 0 "refl") "!=<";
      rejects ~bare:true ~options (source "⊤" 1 "refl") "!=<";
      rejects ~bare:true ~options (source "⊤" 0 "tt") "!=<";
      rejects ~bare:true ~options (source "⊤" 0 "_") "unsolved metavariable");
  it "should let the result select a path after a dependent index" (fun () ->
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      let source carrier index body =
        Printf.sprintf
          {|module Demo where
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (I; i0)

P : Nat → Set
P zero = Nat
P (suc n) = I → Nat
wrap : {A : Set} → (n : Nat) → ((x : A) → P n) → (x : A) → P n
wrap n k x = k x

test : (%s) → Nat
test = wrap %s λ p → %s
|}
          carrier index body
      in
      let path = "zero ≡ zero" in
      accepts ~bare:true ~options (source path "zero" "p i0");
      accepts ~bare:true ~options (source "Nat → Nat" "zero" "p zero");
      rejects ~bare:true ~options (source path "zero" "p zero") "Nat !=< I";
      rejects ~bare:true ~options (source path "(suc zero)" "p i0") "!=<";
      rejects ~bare:true ~options (source path "zero" "_")
        "unsolved metavariable");
  it "should use the result of composition to select the constructor" (fun () ->
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Nat using (Nat)

data L : Set where
  pack : Nat → L

data R : Set where
  pack : Bool → R

compose : {A B C : Set} → (B → C) → (A → B) → A → C
compose f g x = f (g x)

make : (Nat → Nat) → Nat → %s
make g = compose pack g
|}
          result
      in
      accepts ~bare:true (source "L");
      rejects ~bare:true (source "R") "!=<");
  it "should recover an earlier projection but leave a repeated slot ambiguous"
    (fun () ->
      let source =
        {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
data N : Set where z f : N
module T where
  data Term (k : N) : Set where
    unit : Term k
    prod : Term k → Term k → Term k
  data Value {k : N} : Term k → Set where
    unit : Value unit
    prod : ∀ {t u} → Value (prod t u)
data Box (n : N) : Set where
  bb : Box n
record Config : Set where
  field
    {k} : N
    {ctx} : T.Term k
    s : N
    last : N
module Inner (config : Config) where
  open Config config using (k; s)
  elim : (p : N) → (P : N → Set) → P p → P p
  elim p P g = g
  opaque
|}
      in
      accepts ~bare:true
        (source
       ^ {|    check : s ≡ z → (p : N) → (t u : T.Term k) → T.Value (T.prod t u)
    check refl p t u = elim p _ T.prod
|}
        );
      rejects ~bare:true
        (source
       ^ {|    check : s ≡ z → (p : N) → Box p
    check refl p = elim p _ bb
|}
        )
        "unsolved metavariable")
