let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should wait for the code of a pattern domain before splitting" (fun () ->
      let source code proof =
        Printf.sprintf
          {|open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤)
data Code : Set where pair one : Code
El : Code → Set
El pair = Σ ⊤ (λ _ → ⊤)
El one = ⊤
record Extension (c : Code) : Set₁ where
  field P : El c → Set
postulate
  add : (c : Code) → Extension c → Code
  mk : ∀ {c} → (P : El c → Set) → (⊤ → (x : El c) → P x) → Extension c
law : Code
law = add %s (mk (λ { (_ , y) → y ≡ y }) (%s))
|}
          code proof
      in
      accepts ~bare:true (source "pair" "λ _ _ → refl");
      accepts ~bare:true (source "pair" "λ { a (_ , y) → refl }");
      rejects ~bare:true
        (source "one" "λ _ _ → refl")
        "incomplete pattern matching");
  it "should replay a section with the anonymous instance from its let"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source instance =
        {|
open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path
record Ring (A : Set) : Set where
  field
    unit : A
    _·_ : A → A → A
    idL : ∀ x → (unit · x) ≡ x
Pack = Σ Set Ring

cong : {A : Set} {B : A → Set} {x y : A}
     → (f : (a : A) → B a) (p : x ≡ y) → PathP (λ i → B (p i)) (f x) (f y)
cong f p i = f (p i)
postulate
  _∙_ : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z

test : (A : Pack) (u : fst A) → u ≡ Ring.unit (snd A)
     → (x : fst A) → Ring._·_ (snd A) u x ≡ x
test A u p =
    let open Ring ⦃ ... ⦄
|}
        ^ instance ^ {|    in λ x → cong (_· x) p ∙ Ring.idL (snd A) x
|}
      in
      accepts ~bare:true ~options
        (source "        instance\n          _ = snd A\n");
      rejects ~bare:true ~options (source "") "No instance of type Ring");
  it "should infer the endpoint of transport before a proof macro" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source endpoint =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Reflection
postulate
  _∈_ : Nat → Nat → Set
  subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
  a b : Nat
  proof : a ≡ b
inspect : Term → Term → TC ⊤
inspect (def _ (_ ∷ _ ∷ _ ∷ arg _ (def (quote b) []) ∷ [])) h = unify h (def (quote proof) [])
inspect _ h = typeError (strErr "wrong endpoint" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = bindTC (inferType h) λ goal → inspect goal h
test : (n : Nat) → a ∈ n → |}
        ^ endpoint ^ {| ∈ n
test n p = subst (_∈ n) solve p
|}
      in
      accepts ~options ~bare:true (source "b");
      rejects ~options ~bare:true (source "a") "wrong endpoint");
  it "should wait for a relation before choosing an action on an instance field"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source target action =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Unit
open import Agda.Builtin.Cubical.Path
record Pick (A : Set) : Set where
  field top : A
open Pick ⦃ ... ⦄
record Action (D : Set) (B : Bool → D → Set) : Set where
  field _#_ : (f : Bool) (x : D) → B f x
open Action ⦃ ... ⦄
record Chain (A : Set) (R : A → A → Set) : Set where
  field join : {x y : A} → R x y → R x y
open Chain ⦃ ... ⦄
instance
  onBool : Action Bool (λ _ _ → Bool)
  onBool ._#_ _ x = x
  onUnit : Action ⊤ (λ _ _ → ⊤)
  onUnit ._#_ _ x = x
  t : Pick Bool
  t .top = true
  u : Pick ⊤
  u .top = tt
  other : ∀ {X} → Chain ⊤ (λ _ _ → X)
  other .join p = p
  {-# INCOHERENT other #-}
  paths : Chain Bool _≡_
  paths .join p = p
_then_ : {A : Set} {R : A → A → Set} ⦃ c : Chain A R ⦄ (x : A) {y : A} → R x y → R x y
x then p = join p
step : {A : Set} {R : A → A → Set} ⦃ c : Chain A R ⦄ (x : A) {y : A} → R x y → R x y
step x p = join p
infixr 1 _then_
example : (f : Bool) → |}
        ^ target ^ "\nexample f = " ^ action ^ " (λ i → true)\n"
      in
      let mixfix = "f # top then" and prefix = "step (f # top)" in
      accepts ~bare:true ~options (source "true ≡ true" mixfix);
      accepts ~bare:true ~options (source "true ≡ true" prefix);
      rejects ~bare:true ~options (source "false ≡ true" prefix) "!=<";
      rejects ~bare:true ~options (source "true ≡ false" mixfix) "!=<");
  it "should constrain a recursive instance from a typed cubical lambda"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source endpoint =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path

record Choose (A : Set) : Set where
  field decide : A → Bool
open Choose ⦃ ... ⦄
instance
  base : ∀ {A : Set} → Choose A
  base .decide _ = true
  {-# OVERLAPPABLE base #-}
  lift : ∀ {A : Set} ⦃ _ : Choose A ⦄ → Choose (Bool → A)
  lift .decide f = false
  {-# OVERLAPPING lift #-}

test : decide (λ (b : Bool) → b) ≡ |}
        ^ endpoint ^ {|
test i = false
|}
      in
      accepts ~bare:true ~options (source "false");
      rejects ~bare:true ~options (source "true") "false != true");
  it "should wait for the fields of a constructor in an erased index" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Agda.Builtin.List
data All : @0 List Nat → Set where
  nil : All []
  cons : {x : Nat} {@0 xs : List Nat} → Nat → All xs → All (x ∷ xs)
use : {x : Nat} {@0 xs : List Nat} →
      (All (x ∷ xs) → Nat) → All (x ∷ xs) → Nat
use f a = f a
pick : {x : Nat} {@0 xs : List Nat} → All (x ∷ xs) → Nat
pick a = (use (λ where (cons n _) → %s)) a
|}
          result
      in
      accepts ~options ~bare:true (source "n");
      rejects ~options ~bare:true (source "Set") "Set₁ !=< Nat");
  it "should wait for a later operand to determine a constructor index"
    (fun () ->
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)

data At : Nat → Nat → Set where
  here : {n : Nat} → At (suc n) zero
  there : {m n : Nat} → At m n → At (suc m) (suc n)

Rel : Nat → Set
Rel m = ∀ {n} → At m n → Nat
postulate
  Family : Nat → Set
  use : {m : Nat} → Rel m → Family m → Nat

test : ∀ {k} → Family (suc k) → Nat
test xs = (use (λ { {._} here → %s ; {n} (there p) → n })) xs
|}
          result
      in
      accepts ~bare:true (source "zero");
      rejects ~bare:true (source "Set") "Set₁ !=< Nat");
  it "should infer a pattern lambda's path field from the final argument"
    (fun () ->
      let source endpoint term =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Cubical.Path using (_≡_)

record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

data Box (A : Set) : Set where
  box : A → Box A

rec : {A P : Set} → P → (A → P) → Box A → P
rec d f (box x) = f x

p0 : zero ≡ zero
p0 i = zero

goal : Box (Pair Nat (zero ≡ %s)) → Box (zero ≡ zero)
goal x = %s
|}
          endpoint term
      in
      let grouped = "(rec (box p0) λ (a , p) → box (λ i → p i)) (x)" in
      let flat = "rec (box p0) (λ (a , p) → box (λ i → p i)) (x)" in
      let bare = "(rec (box p0) λ (a , p) → box (λ i → p i)) x" in
      accepts ~bare:true (source "zero" flat);
      accepts ~bare:true (source "zero" bare);
      accepts ~bare:true (source "zero" grouped);
      rejects ~bare:true (source "1" grouped) "1 != 0");
  it
    "should wait for the type of a local pattern lambda with variable arguments"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source clause result =
        Printf.sprintf
          {|open import Agda.Builtin.Nat using (Nat; zero)
use : (Nat → Nat → Nat) → Nat
use f = f zero zero
test : Nat
test = let p = λ { %s } in %s
|}
          clause result
      in
      let valid = "i j → i" in
      accepts ~bare:true ~options (source valid "use p");
      rejects ~bare:true ~options
        (source "i j → λ x → x" "use p")
        "a lambda cannot have the type Nat";
      rejects ~bare:true ~options
        (source "i j k → i" "use p")
        "too many arguments";
      rejects ~bare:true ~options (source valid "zero") "unsolved constraint");
  it "should let the body determine an equality endpoint before splitting"
    (fun () ->
      let source equality proof =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

postulate
  R : Nat → Nat → Set
  P : Nat → Set
  build : {x : Nat} → (∀ {n} → %s → P n) → Σ Nat (R x)
  use : {x k : Nat} → R x k → P x

test : (x : Nat) → (∀ {n} → %s → P n) → P x
test x h =
  let _ , value = build λ { refl → %s }
  in use value
|}
          equality equality proof
      in
      accepts ~bare:true (source "x ≡ suc n" "h refl");
      accepts ~bare:true (source "suc n ≡ x" "h refl");
      rejects ~bare:true (source "x ≡ suc n" "_") "unsolved metavariable";
      rejects ~bare:true (source "x ≡ suc n" "h (refl {x = 0})") "!=<");
  it "should distinguish projected instances from rigid index applications"
    (fun () ->
      let source declaration result =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)

data Choice (A B : Set) : Set where
  left : A → Choice A B
  right : B → Choice A B

record I : Set where
  field index : Nat
open I using (index)

data A : Set where
  pack : I → A
%s
postulate
  split : ⦃ i : A ⦄ → (n : Nat) → Choice (n ≡ zero) (n ≡ index (f i))
  R : Nat → Set
  base : R zero
  step : (i : A) → R (index (f i))

apply : ∀ {A B : Set} → A → (A → B) → B
apply x f = f x

test : ⦃ i : A ⦄ → (n : Nat) → R n
test ⦃ i ⦄ n = apply (split n) λ where
  (left refl) → base
  (right refl) → %s
|}
          declaration result
      in
      let split = "f : A → I\nf (pack i) = i" in
      accepts ~bare:true (source split "step i");
      rejects ~bare:true (source split "base") "!=<";
      rejects ~bare:true
        (source "postulate f : A → I" "step i")
        "cannot decide whether the constructor refl applies");
  it "should infer pattern lambda holes from a later record field" (fun () ->
      let source result branch =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool; true; false)
record R : Set₁ where
  field
    F : Bool → Set
    f : {b : Bool} → F b → Bool

r : R
r = record
  { F = λ where
      true → %s
      false → Bool
  ; f = λ { {true} x → %s }
  }
|}
          result branch
      in
      let both value = source value "x ; {false} x → x" in
      accepts ~bare:true (both "_");
      rejects ~bare:true
        (source "_" "false ; {false} x → x")
        "unsolved metavariable";
      rejects ~bare:true (both "Set") "Set₁ !=< Set";
      rejects ~bare:true (source "_" "x") "incomplete pattern matching");
  it "should desugar a do block whose bind is a constructor" (fun () ->
      let source body =
        {|module test where
open import Agda.Builtin.Nat using (Nat; zero)
data M (A : Set) : Set₁ where
  ret : A → M A
  _>>=_ : ∀ {B : Set} → M B → (B → M A) → M A
|}
        ^ body
      in
      let twice block =
        source ("twice : ∀ {A : Set} → A → M A\ntwice x = do\n" ^ block)
      in
      accepts ~bare:true (twice "  y ← ret x\n  ret y\n");
      (* Inferred, as the value of an unannotated let. *)
      accepts ~bare:true
        (source
           "use : M Nat\n\
            use = let t = do y ← ret zero\n\
           \                 ret y\n\
           \      in t\n");
      rejects ~bare:true (twice "  y ← ret x\n  y\n") "A !=< M A";
      rejects ~bare:true
        (twice "  ret x\n  ret x\n")
        "not in scope for do notation: _>>_");
  it "should name variables in diagnostics as pinned Agda does" (fun () ->
      let source body =
        {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
data List (A : Set) : Set where
  []  : List A
  _∷_ : (x : A) (xs : List A) → List A
_•_ : {A : Set} → List A → List A → List A
xs • [] = xs
xs • (y ∷ ys) = y ∷ (xs • ys)
data P {A : Set} (a : A) : Set where
|}
        ^ body
      in
      (* Two different [A]s: the inserted binder is [A₁]. *)
      let shadow body =
        source ("f : {A : Set} → A → ({A : Set} → A → A)\nf x = " ^ body ^ "\n")
      in
      accepts ~bare:true (shadow "λ y → y");
      rejects ~bare:true (shadow "λ y → x") "A !=< A₁";
      (* A field shows the pattern variable written for it, not the
         constructor's binder name. *)
      let fields body =
        source
          ("g : (l : List Nat) → Nat → l ≡ l\ng [] n = refl\ng (a ∷ b) n = "
         ^ body ^ "\n")
      in
      accepts ~bare:true (fields "refl");
      rejects ~bare:true (fields "n") "(a ∷ b) ≡ (a ∷ b)";
      (* A section binds [section], and a partial application of an
         operator does not show its hidden argument as an operand. *)
      let section term = source ("q : P " ^ term ^ " → Nat\nq p = p\n") in
      rejects ~bare:true
        (section "(_• (zero ∷ []))")
        "(λ section → 0 ∷ section) !=< Nat";
      rejects ~bare:true (section "(_•_ {Nat} [])") "(_•_ []) !=< Nat");
  it "should expose a completed point for a dependent argument of a path clause"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source ?(result = "A") ?(field = "Nat") ?(point = "point X") body =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Cubical.Path using (_≡_)

data D : Set₁ where
  point : Set → D
  other : D
  loop : (X : Set) → point X ≡ point X

select : {A : Set} → (A → Nat) → Set
select {A} _ = %s

F : D → Set
F (point X) = Σ X (λ _ → %s)
F other = Nat
F (loop X i) = select {A = F (%s)} (λ { (x , y) → %s })
|}
          result field point body
      in
      let reject source = rejects ~bare:true ~options source in
      accepts ~bare:true ~options (source "y");
      reject (source "x") "!=< Nat";
      reject (source ~field:"Nat → Nat" "y") "Nat → Nat !=< Nat";
      reject (source "_") "unsolved metavariable";
      reject (source ~point:"other" "y") "no clause covers";
      reject (source ~result:"Nat" "y") "at the endpoint i0");
  it "should learn a pointwise equality endpoint before splitting its input"
    (fun () ->
      let source clauses =
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; false; true)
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
subwk : {σ : Sub} {ρ : Wk} (t : T) → subst σ (wk ρ t) ≡ subst (λ x → σ (wkVar ρ x)) t
subwk (var x) = refl
subwk c = refl
data Box : Set where
  box : (Bool → T) → Box
trans : {x y z : Box} → x ≡ y → y ≡ z → x ≡ z
trans refl e = e
branch : T → Bool → T
branch t true = c
branch t false = t
sym : {x y : T} → x ≡ y → y ≡ x
sym refl = refl
proof : (mapEq : {f g : Bool → T} → ((x : Bool) → f x ≡ g x) → box f ≡ box g)
  (σ : Sub) (t : T) (z : Box) → box (branch (subst σ (wk (step id) t))) ≡ z →
  box (branch (subst (λ x → σ (suc x)) t)) ≡ z
proof mapEq σ t z eq = trans (mapEq (λ { %s })) eq
|}
          clauses
      in
      let reject clauses = rejects ~bare:true (source clauses) in
      accepts ~bare:true (source "false → sym (subwk t) ; true → refl");
      reject "false → subwk t ; true → refl" "!=<";
      reject "false → _ ; true → refl" "unsolved metavariable";
      reject "false → sym (subwk t)" "no clause covers (true)");
  it "should wait for the index of an absurd pattern after a constructor"
    (fun () ->
      let source image =
        Printf.sprintf
          {|
import Agda.Builtin.Equality as E
data Flag : Set where z w : Flag
ident : Flag → Flag
ident p = %s
postulate
  Tag : (Flag → Flag) → Set
  step : {tr : Flag → Flag} → ((p : Flag) → tr p E.≡ z → p E.≡ z) → Tag tr → Tag tr
  token : Tag ident
_$_ : {A B : Set} → (A → B) → A → B
f $ a = f a
test = step (λ where z _ → E.refl; w ()) $ token
|}
          image
      in
      accepts ~bare:true (source "p");
      rejects ~bare:true (source "z") "this pattern is not absurd";
      rejects ~bare:true (source "_") "unsolved metavariable");
  it "should defer a nested pair binder until a later operand fixes its carrier"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source carrier hidden body =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
Pair : Set
Pair = Σ Nat (λ _ → Nat)
Box : Set₁
Box = Σ Set (λ _ → Nat)
data Head : Box → Set₁ where
  at : Head (%s , 0)
use : %s(b : Box) → (Nat → Σ (fst b) (λ _ → Nat) → Nat) → Head b → Nat
use b f h = 0
data Other : Set where
  _,_ : Nat → Nat → Other
works : Nat
works = use _ (%s) at
|}
          carrier hidden body
      in
      let grouped = "λ x ((y , z) , t) → y" in
      accepts ~bare:true ~options (source "Pair" "" grouped);
      accepts ~bare:true ~options (source "Pair" "" "λ x → λ ((y , z) , t) → y");
      rejects ~bare:true ~options (source "Nat" "" grouped)
        "a pattern binder needs the constructor of a record with eta";
      rejects ~bare:true ~options
        (source "Pair" "" "λ x ((y , z) , t) → Pair")
        "Set !=< Nat";
      rejects ~bare:true ~options
        (source "Pair" "{u : Nat} → " grouped)
        "unsolved metavariable");
  it "should check a grouped path constructor against its result datatype"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source body =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
data A (T : Set) : Set where
  left right : T → A T
  push : (x : T) → left x ≡ right x
data B (T : Set) : Set where
  left right : T → B T
  push : (x y : T) → left x ≡ right y
|}
        ^ body
      in
      let point body =
        source ("test : (x : Nat) (i : I) → A Nat\ntest x i = " ^ body ^ "\n")
      in
      accepts ~bare:true ~options (point "(push x) i");
      accepts ~bare:true ~options (point "((push x)) (primINeg i)");
      accepts ~bare:true ~options (point "(push (suc x)) i");
      rejects ~bare:true ~options (point "(push x) x") "Nat !=< I";
      rejects ~bare:true ~options (point "(push i) i") "I !=< Nat";
      rejects ~bare:true ~options (point "(push _) i") "unsolved metavariable";
      rejects ~bare:true ~options
        (source
           {|test : (x : Nat) → _≡_ {A = A Nat} (left x) (left x)
test x i = (push x) i
|})
        "endpoint i1";
      let shadow result =
        source
          ("test : (push : Nat → I → " ^ result
         ^ ") (x : Nat) (i : I) → A Nat\ntest = λ push x i → (push x) i\n")
      in
      accepts ~bare:true ~options (shadow "A Nat");
      rejects ~bare:true ~options (shadow "Nat") "Nat !=< A Nat");
  it "should learn hidden pattern domains from trailing arguments" (fun () ->
      let source clauses =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data Fin : Nat → Set where
  zero : {n : Nat} → Fin (suc n)
  suc : {n : Nat} → Fin n → Fin (suc n)
apply : {A : Set} → ({x y : A} → x ≡ x) → (x y : A) → x ≡ x
apply f n m = f {n} {m}
use : (n : Nat) (j k : Fin (suc n)) → j ≡ j
use n j k = apply (λ { |}
        ^ clauses ^ " }) j k\n"
      in
      let first =
        "{zero} {zero} → refl ; {zero} {suc b} → refl ; {suc a} {zero} → refl"
      in
      accepts (source (first ^ " ; {suc a} {suc b} → refl"));
      accepts (source "{_} {zero} → refl ; {_} {suc b} → refl");
      rejects (source first) "incomplete pattern matching";
      rejects
        (source "{_} {zero} → suc zero ; {_} {suc b} → refl")
        "no constructor of this name builds");
  it "should check a local hidden application once its domain is known"
    (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let source argument result =
        {|
open import Agda.Builtin.Nat
module M (A : Set) (B : A → Set) (C : (x : A) → B x → Set)
         (f : {x : A} → B x) where
  Domain : {X : Set} → (X → Set) → Set
  Domain {X} D = X
  test : Domain (λ g → (x : A) → C x (g |}
        ^ argument ^ "))\n  test = " ^ result ^ "\n"
      in
      let value = "λ {x} → f {x}" in
      accepts ~bare:true ~options (source "{x}" value);
      let reject argument result =
        rejects ~bare:true ~options (source argument result)
      in
      reject "{x}" "λ x → f {x}" "!=<";
      reject "{zero}" value "!=<";
      reject "{x}" "λ {x} → x" "!=<";
      reject "{z = x}" value "is not a function type";
      reject "{{x}}" value "is not a function type");
  it "should not solve a function type from a hidden application alone"
    (fun () ->
      rejects ~bare:true ~options:"{-# OPTIONS --safe #-}\n"
        {|
module M (A : Set) (B : A → Set) (C : (x : A) → B x → Set) where
  Domain : {X : Set} → (X → Set) → Set
  Domain {X} D = X
  test : Set
  test = Domain (λ g → (x : A) → C x (g {x}))
|}
        "unsolved metavariable");
  it "should infer a pair of maps that change the visibility of a binder"
    (fun () ->
      accepts ~bare:true ~options:"{-# OPTIONS --safe #-}\n"
        {|
open import Agda.Builtin.Sigma
module M (A : Set) (B : A → Set) where
  P : Set → Set
  P X = X → X
  helper : {X Y : Set} → Σ (X → Y) (λ _ → Y → X) → P Y → P X
  helper (to , from) h x = from (h (to x))
  test : P ({x : A} → B x)
  test = helper ((λ f x → f {x}) , (λ g {x} → g x)) (λ h → h)
|})
