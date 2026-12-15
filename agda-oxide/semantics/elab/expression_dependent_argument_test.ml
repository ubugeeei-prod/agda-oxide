let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should retain the hidden binder of a named proof over an empty domain"
    (fun () ->
      let source operand =
        {|
{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Unit using (⊤; tt)
data Empty : Set where
Family : Empty → Set
Family ()
evidence : {x : Empty} → Family x
evidence {()}
consume : ({x : Empty} → Family x) → ⊤
consume _ = tt
test : ⊤
test = consume |}
        ^ operand ^ "\n"
      in
      accepts ~bare:true (source "evidence");
      accepts ~bare:true (source "((evidence))"));
  it "should require a known environment argument for an empty-domain proof"
    (fun () ->
      let source suffix application =
        {|
{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Unit using (⊤; tt)
data Empty : Set where
data D : Set where
  a b : D
empty other : Empty → D
empty ()
other ()
Rel : D → D → Set
Rel a a = ⊤
Rel a b = ⊤
Rel b a = ⊤
Rel b b = ⊤
Evidence : (Empty → D) → (Empty → D) → Set
Evidence f g = {x : Empty} → Rel (f x) (g x)
evidence : Evidence empty empty
evidence {()}
consume : {f g : Empty → D} → Evidence f g → |}
        ^ suffix ^ "\ntest : ⊤\ntest = consume " ^ application ^ "\n"
      in
      let direct = source "⊤\nconsume _ = tt" in
      accepts ~bare:true (direct "{g = empty} evidence");
      accepts ~bare:true (direct "{g = empty} (evidence)");
      rejects ~bare:true (direct "evidence") "unsolved metavariable";
      rejects ~bare:true
        (direct "{f = other} {g = empty} evidence")
        "unsolved metavariable";
      rejects ~bare:true
        (source "D → ⊤\nconsume _ _ = tt" "evidence a")
        "unsolved metavariable");
  it "should finish an empty hidden argument after later indices are known"
    (fun () ->
      let source index =
        {|
{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Unit using (⊤; tt)
data Context : Set where
  nil ext : Context
data Var : Context → Set where
  vz : Var ext
data D : Set where
  a b : D
Env : Context → Set
Env c = Var c → D
empty : Env nil
empty ()
Rel : D → D → Set
Rel a a = ⊤
Rel a b = ⊤
Rel b a = ⊤
Rel b b = ⊤
Evidence : {c : Context} → Env c → Env c → Set
Evidence {c} f g = {x : Var c} → Rel (f x) (g x)
evidence : Evidence empty empty
evidence {()}
data Trace {c : Context} (f g : Env c) : Set where
  done : Trace f g
fixed : Trace empty empty
fixed = done
consume : {c : Context} {f g : Env c} → Evidence f g → Trace f g → ⊤
consume _ _ = tt
test : ⊤
test with consume (evidence) |}
        ^ index ^ "\n... | tt = tt\n"
      in
      accepts ~bare:true (source "fixed");
      rejects ~bare:true (source "done") "unsolved metavariable");
  it "should recheck a local relation computed by the pending type family"
    (fun () ->
      let source relation depth application =
        Printf.sprintf
          {|
import Agda.Builtin.Sigma as S
G : ℕ → Set → Set₁
G zero A = %s
G (suc n) A = S.Σ (G zero A) (λ E → (x y : A) → G %s (%s))
|}
          relation depth application
      in
      let binary = "A → A → Set" in
      accepts (source binary "n" "E x y");
      accepts (source binary "n" "E y y");
      rejects (source binary "_" "E x y") "unsolved metavariable";
      List.iter
        (fun relation -> rejects (source relation "n" "E x y") "!=<")
        [ "A → ℕ → Set"; "Set"; "{x : A} → A → Set" ];
      rejects (source binary "(suc n)" "E x y") "termination checking failed");
  it "should compare constructor arguments at the domain of a local family"
    (fun () ->
      let source ?(directive = "") target =
        Printf.sprintf
          {|
record Unit : Set where
  %s
  constructor star
data Sum : Set where
  left right : Unit → Sum
test : (A B : Sum → Set) (i : Unit) → A (right i) → (j : Unit) → %s
test A B i x j = x
|}
          directive target
      in
      accepts ~bare:true (source "A (right j)");
      rejects ~bare:true
        (source ~directive:"no-eta-equality" "A (right j)")
        "!=<";
      rejects ~bare:true (source "A (left j)") "!=<";
      rejects ~bare:true (source "B (right j)") "!=<");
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
