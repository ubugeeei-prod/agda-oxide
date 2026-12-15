let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "expression" @@ fun it ->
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
|});
  it "should infer a hidden path beneath a later binder" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source endpoint target body =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Sigma
module M (A : Set) (x y : A) (s : Σ A (λ _ → A)) (P : (I → Set) → Set) where
  D : A → Set
  D a = (z : A) → z ≡ a
  projected : ({p : snd s ≡ snd s} → P (λ i → D (p i))) → P (λ i → D (snd s))
  projected use = use
  test : ({p : x ≡ |}
        ^ endpoint ^ "} → P (λ i → D (p i))) → " ^ target ^ "\n  test " ^ body
        ^ " = use\n"
      in
      let line = "(q : x ≡ y) → P (λ i → D (q i))" in
      let applied codomain =
        source "y"
          ("(q : (λ (_ : A) → x) ≡ (λ _ → y)) → P (λ i → " ^ codomain ^ ")")
          "use q"
      in
      accepts ~bare:true ~options (source "y" line "use q");
      accepts ~bare:true ~options (applied "D (q i x)");
      accepts ~bare:true ~options (source "x" "P (λ i → D x)" "use");
      let reject src =
        rejects ~bare:true ~options src "unsolved metavariable"
      in
      reject (source "x" line "use q");
      reject (applied "(z : A) → z ≡ q i z");
      reject
        (source "y" "(q : A → x ≡ y) → P (λ i → (z : A) → z ≡ q z i)" "use q"));
  it "should infer a mapped path beneath a later binder" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source ?(domain = "(z : A) → z") endpoints target =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Sigma
record R (A : Set) (x y : A) : Set where
  field
    map : A → A → A
    line : (λ (_ : A) → x) ≡ (λ _ → y)
module M (A : Set) (x y : A) (r : R A x y) (s : Σ A (λ _ → A)) (P : (I → Set) → Set) where
  open R r renaming (map to g ; line to q)
  D : A → Set
  D a = |}
        ^ domain ^ {| ≡ a
  test : ({p : |} ^ endpoints
        ^ "} → P (λ i → D (p i))) → P (λ i → " ^ target
        ^ ")\n  test use = use\n"
      in
      let endpoints = "g x x ≡ g x y" and target = "D (g x (q i x))" in
      accepts ~bare:true ~options (source endpoints target);
      accepts ~bare:true ~options (source endpoints "D (g x (q i (fst s)))");
      let reject boundary family =
        rejects ~bare:true ~options (source boundary family)
          "unsolved metavariable"
      in
      reject "g x x ≡ g x x" target;
      reject "g x y ≡ g x y" target;
      reject endpoints "(z : A) → z ≡ g z (q i x)";
      reject endpoints "(z : A) → z ≡ g x (q i z)";
      let domain = "(w : Σ A (λ _ → A)) → fst w" in
      rejects ~bare:true ~options
        (source ~domain endpoints (domain ^ " ≡ g x (q i (fst w))"))
        "unsolved metavariable");
  it "should wait for both remaining dimensions of a cube" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source body =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
postulate
  use : {A : I → Set} {x : A i0} {y z : A i1} → PathP A x y → y ≡ z → PathP A x z
  ind : {P : (y : Nat) → zero ≡ y → Set} → P zero (λ _ → zero) → (y : Nat) (q : zero ≡ y) → P y q
p : zero ≡ zero
p i = zero
s : p ≡ p
s i = p
t : (y : Nat) (q : zero ≡ y) → s ≡ s
t = ind (use (λ i j k → |}
        ^ body ^ {|) (λ k i j → zero))
|}
      in
      accepts ~bare:true ~options (source "zero");
      rejects ~bare:true ~options (source "suc zero") "1 != 0");
  it "should wait for a later type before applying a square to both coordinates"
    (fun () ->
      let source domain result value =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
module _ (A : Set) (a b : A) where
  S : A → Set
  S x = _≡_ {A = x ≡ x} (λ _ → x) (λ _ → x)
  data Tag (x : A) : S x → Set where
    wrap : (s : S x) → Tag x s
  data Family : (I → I → Set) → Set₁ where
    box : (F : I → I → Set) → Family F
  data Fn : (I → I → A) → Set where
    fn : (f : I → I → A) → Fn f
  use : ∀ h → %s → %s h
  use h _ = %s h
|}
          domain result value
      in
      let square domain = source domain "Tag a" "wrap" in
      let ordinary domain = source domain "Fn" "fn" in
      accepts ~bare:true (square "Tag a (λ i j → h j i)");
      accepts ~bare:true (square "Family (λ i j → h i j ≡ a)");
      accepts ~bare:true (square "Family (λ i j → a ≡ (h i j))");
      accepts ~bare:true (ordinary "Fn (λ i j → h j i)");
      rejects ~bare:true (square "Tag b (λ i j → h j i)") "a != b of type A";
      rejects ~bare:true (ordinary "Tag a (λ i j → h j i)") "h i0 i != a";
      rejects ~bare:true (square "Family (λ i j → h i j ≡ i)") "I !=< A");
  it "should split on a path constructor returned by a function" (fun () ->
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      let source target =
        {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data S : Set where
  base : S
  edge : Nat → base ≡ base
step : S → S
step base = base
step (edge n i) = edge n i
alias : Nat → base ≡ base
alias n = edge n
go : base ≡ base → I → S
go p i = step (p i)
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} _ = x
goal : (n : Nat) (i : I) → go (alias n) i ≡ |}
        ^ target ^ "\ngoal n i = refl\n"
      in
      accepts ~bare:true ~options (source "edge n i");
      let reject target =
        rejects ~bare:true ~options (source target) "!=< PathP"
      in
      reject "edge (suc n) i";
      reject "base";
      reject "edge n (primINeg i)");
  it "should wait for the domain of a grouped path lambda" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source ?(arg = "q") domain body =
        {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
id : Nat → Nat
id x = x
choose : {A : Set} → (f : A → zero ≡ zero) → (f ≡ f) → A → zero ≡ zero
choose f _ = f
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} _ = x
test : (|}
        ^ domain ^ ") → zero ≡ zero\ntest q = choose (λ p " ^ body ^ ") refl "
        ^ arg ^ "\n"
      in
      let path = source "zero ≡ zero" in
      let grouped = "i → id (p i)" in
      let check = accepts ~bare:true ~options in
      check (path grouped);
      check (path "→ λ i → id (p i)");
      check (path "i → p i");
      let reject = rejects ~bare:true ~options in
      reject (path "i → suc (p i)") "1 != 0";
      reject (source "zero ≡ suc zero" grouped) "1 != 0";
      reject (source "I → Nat" grouped) "p i0 != 0";
      reject (source ~arg:"_" "zero ≡ zero" grouped) "p i0 != 0";
      reject (path "(i : I) → id (p i)") "typed binder");
  it "should wait for the type of a local path used inside a path lambda"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source fn =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data E {A B : Set} (f : A → B) : Set where
  ok : E f
value : {A B : Set} (f : A → B) → E f
value f = ok
cong : {x y : Nat} (p : x ≡ y) → suc x ≡ suc y
cong p i = suc (p i)
loop : {x y : Nat} → x ≡ y → x ≡ y
loop p = p
step : Nat → Nat
step n = suc (suc n)
test : (x : Nat) → E (cong {x} {x})
test x = value (λ q → loop (λ i → |}
        ^ fn ^ " (q i)))\n"
      in
      accepts ~bare:true ~options (source "suc");
      rejects ~bare:true ~options (source "step")
        "suc (suc x) != suc x of type Nat");
  it "should let a later argument distinguish a path from a function after a Pi"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source carrier binder body =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
use : {A : Set} (f : Nat → A) (a : A) → f zero ≡ f zero
use f a i = f zero
test : (x y : Nat) (p : |}
        ^ carrier ^ {|) → p ≡ p
test x y p = use (λ _ |} ^ binder ^ " → " ^ body
        ^ ") p\n"
      in
      let path = source "x ≡ y" in
      accepts ~bare:true ~options (path "i" "p i");
      accepts ~bare:true ~options (source "Nat → Nat" "i" "p i");
      rejects ~bare:true ~options (path "i" "p i0") "x != y of type Nat";
      rejects ~bare:true ~options (path "i" "p i1") "y != x of type Nat";
      rejects ~bare:true ~options (path "(i : I)" "p i") "!=< I → Nat";
      rejects ~bare:true ~options (path "{i}" "p i") "!=< Nat";
      rejects ~bare:true ~options (path "i" "_") "unsolved metavariable");
  it "should let a later argument determine a binder inside a path lambda"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source carrier result =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
use : {A : Set} (H : (a : A) → a ≡ a) (a : A) → H a ≡ H a
use H a i = H a
asPath : zero ≡ zero → zero ≡ zero
asPath q = q
test : (p : |}
        ^ carrier
        ^ {|) → PathP (λ _ → p ≡ p) (λ _ → p) (λ _ → p)
test p = use (λ q i j → |}
        ^ result ^ ") p\n"
      in
      let path = source "zero ≡ zero" in
      accepts ~bare:true ~options (path "asPath q j");
      accepts ~bare:true ~options (source "Nat → Nat" "q j");
      rejects ~bare:true ~options (path "suc (asPath q j)") "1 != 0";
      rejects ~bare:true ~options (path "asPath q i0") "!=<");
  it "should check a delayed motive before applying its result to an interval"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source endpoint point =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
data One : Set where
  one : One
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
elim : {A : Set} (P : A → Set) → (x : A) → P x → P x
elim P x p = p
law : zero ≡ |}
        ^ endpoint ^ "\nlaw i = elim (λ { one → zero ≡ zero }) one refl "
        ^ point ^ "\n"
      in
      accepts ~bare:true ~options (source "zero" "i");
      rejects ~bare:true ~options (source "zero" "zero") "Nat !=< I";
      rejects ~bare:true ~options (source "suc zero" "i") "0 != 1");
  it "should infer a shared type argument without expanding its solution"
    (fun () ->
      let source =
        Source.of_string
          {|{-# OPTIONS --cubical #-}
module family where

open import Agda.Builtin.Cubical.Equiv
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

data Pair (A B : Set) : Set where
  both : A → B → Pair A B

tower : Nat → Set → Set
tower zero A = A
tower (suc n) A = tower n (Pair A A)

data Wrap (A : Set) : Set where
  wrap : Wrap A

postulate
  input : (A : Set) → Wrap A
  examine : {A : Set} → Wrap A → Bool

run : Bool
run = examine (input (tower 18 Bool))
|}
      in
      let before = Gc.allocated_bytes () in
      ignore (Result.get_ok (Check.run ~max_steps:100_000 source));
      Test.require
        (Gc.allocated_bytes () -. before < 24_000_000.)
        "expanded the implicit type argument during readback or evaluation");
  it
    "should check an equivalence over a shared carrier without expanding its \
     tree" (fun () ->
      let source =
        Source.of_string
          {|{-# OPTIONS --cubical --safe #-}
module shared_carrier where

open import Agda.Builtin.Cubical.Equiv
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

data Pair (A B : Set) : Set where
  both : A → B → Pair A B

tower : Nat → Set → Set
tower zero A = A
tower (suc n) A = tower n (Pair A A)

data Tag (A : Set) : Set where
  tag : Tag A

run : ((A : Set) → Tag A ≃ Tag Bool) → Tag Bool
run f = equivFun (f (tower 24 Bool)) tag
|}
      in
      let check max_steps = Check.run ~max_steps source in
      ignore (Result.get_ok (check 100_000));
      Test.assert_eq ~expected:Check.Resource
        (Result.get_error (check 100)).kind);
  it "should use both declared carriers of a checked equivalence" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let family =
        {|
open import Agda.Builtin.Cubical.Equiv
left : ℕ → Set
left m = m ≡ m
right : ℕ → Set
right n = suc n ≡ suc n
module _ (f : (m n : ℕ) → left m ≃ right n) where
  use : (m n : ℕ) → left m → right n
  use m n a = equivFun (f m n) a
|}
      in
      accepts ~options family;
      let global =
        {|
open import Agda.Builtin.Cubical.Equiv
pass : {n : ℕ} → (A : Set) → A ≃ (n ≡ n) → A ≃ (n ≡ n)
pass A e = e
run : (i : ℕ) (e : Bool ≃ (i ≡ i)) → i ≡ i
run i e = equivFun (pass Bool e) |}
      in
      accepts ~options (global ^ "true\n");
      rejects ~options (global ^ "zero\n") "!=<";
      rejects ~options (global ^ "_\n") "unsolved metavariable");
  it "should keep local equivalence captures in their original scope" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let local input =
        {|
open import Agda.Builtin.Cubical.Equiv
use : (P : ℕ → Set) (n : ℕ) → ((k : ℕ) → P k ≃ P n)
    → (m : ℕ) → P m → P n
use P n f m x = equivFun (f |}
        ^ input ^ ") x\n"
      in
      accepts ~options (local "m");
      rejects ~options (local "n") "!=<";
      accepts ~options
        {|
open import Agda.Builtin.Cubical.Equiv
use : (e : ℕ ≃ ℕ) (x : ℕ) → ℕ
use e x = equivFun {A = ℕ} {B = ℕ} e x
|});
  it
    "should recover the middle object from the second projection of a checked \
     pair" (fun () ->
      let declarations =
        {|{-# OPTIONS --cubical #-}
module composition where
open import Agda.Builtin.Cubical.Equiv
open import Agda.Builtin.Sigma
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

data Pair (A B : Set) : Set where
  both : A → B → Pair A B

tower : Nat → Set → Set
tower zero A = A
tower (suc n) A = tower n (Pair A A)

data R (X Y : Set) : Set where
  rel : R X Y

D : Set → Set → Set
D X Y = Σ Bool (λ b → R Y X)

compose : {X Y Z : Set} → R X Y → R Y Z → R X Z
compose rel rel = rel

postulate
  convert : (X Z : Set) → R X Z ≃ Bool
  backward : ∀ {a} {A : Set a} {b} {B : Set b} → A ≃ B → B → A
|}
      in
      let source =
        Source.of_string
          (declarations
         ^ {|
run : ((C : Set) → D C Bool ≃ D C Nat) → Bool
run ex = equivFun (convert Nat Bool)
           (compose (equivFun (ex (tower 18 Bool)) (true , rel) .snd) rel)
|}
          )
      in
      let before = Gc.allocated_bytes () in
      ignore (Result.get_ok (Check.run ~max_steps:100_000 source));
      Test.require
        (Gc.allocated_bytes () -. before < 40_000_000.)
        "rebuilt the expanded middle object";
      let call ?(compose = "compose") ?(apply = "equivFun") x y z proof =
        declarations
        ^ {|
run : ((C : Set) → D C Bool ≃ D C Nat) → R Bool Bool → Bool
run ex p = equivFun (convert |}
        ^ x ^ " " ^ z ^ ") (" ^ compose ^ " (" ^ apply ^ " (ex " ^ y
        ^ ") (true , rel) .snd) " ^ proof ^ ")\n"
      in
      accepts ~bare:true (call "Nat" "Bool" "Bool" "p");
      accepts ~bare:true (call ~apply:"backward" "Bool" "Bool" "Bool" "p");
      rejects ~bare:true (call ~apply:"backward" "Nat" "Bool" "Bool" "p") "!=<";
      rejects ~bare:true (call "Bool" "Bool" "Bool" "p") "!=<";
      rejects ~bare:true (call "Nat" "Nat" "Bool" "p") "!=<";
      rejects ~bare:true (call "Nat" "Bool" "Nat" "p") "!=<";
      rejects ~bare:true
        (call ~compose:"compose {Y = Nat}" "Nat" "Bool" "Bool" "p")
        "!=<";
      rejects ~bare:true (call "Nat" "_" "Bool" "rel") "unsolved metavariable";
      rejects ~bare:true (call "Nat" "Bool" "Bool" "_") "unsolved metavariable");
  it "should restrict the interval bound by a path constructor" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source endpoint =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
data D : Set where
  pt : D
  loop : pt ≡ pt
f : D → Nat
f pt = 0
f (loop i) = primHComp (λ _ → λ { (i = i0) → 0 ; (i = i1) → |}
        ^ endpoint ^ " }) 0\n"
      in
      accepts ~bare:true ~options (source "0");
      rejects ~bare:true ~options (source "1") "0 != 1 of type Nat";
      let overlap endpoint =
        source "0"
        ^ {|
g : D → I → Nat
g pt j = 0
g (loop i) j = primHComp (λ _ → λ { (i = i0) → 0 ; (i = i1) → 0 ; (j = i1) → |}
        ^ endpoint ^ " }) 0\n"
      in
      accepts ~bare:true ~options (overlap "0");
      rejects ~bare:true ~options (overlap "1") "0 != 1");
  it "should infer a chain index through an eta record pattern" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source argument =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
Container : Set₁
Container = Σ Set (λ A → A → Set)
pair : (A : Set) (B : A → Set) → Set
pair = Σ
P : Container → Set → Set
P (A , B) X = pair A (λ a → B a → X)
W : Container → Nat → Set
W S zero = Nat
W S (suc n) = P S (W S n)
foo : (S : Container) (n : Nat) (p : {k : Nat} → W S (suc k) → W S k)
      (u : W S (suc n)) → W S n
foo S n p u = |}
        ^ argument ^ "\n"
      in
      accepts ~bare:true ~options (source "p u");
      rejects ~bare:true ~options (source "p {zero} u") "!=<");
  it "should leave an index hidden by a non-eta record split unsolved"
    (fun () ->
      rejects ~bare:true ~options:"{-# OPTIONS --safe --cubical #-}\n"
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
record Container : Set₁ where
  no-eta-equality
  pattern
  constructor _,,_
  field A : Set
        B : A → Set
P : Container → Set → Set
P (A ,, B) X = Σ A (λ a → B a → X)
W : Container → Nat → Set
W S zero = Nat
W S (suc n) = P S (W S n)
foo : (S : Container) (n : Nat) (p : {k : Nat} → W S (suc k) → W S k)
      (u : W S (suc n)) → W S n
foo S n p u = p u
|}
        "this implicit argument cannot be inferred");
  it "should exclude arrow domains from copattern captures under with"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let types =
        {|
record R : Set where
  no-eta-equality
  field get : Bool
open R

data Stamp (r : R) : Bool → Set where
  yes : Stamp r true

|}
      in
      let clause domain =
        types ^ "test : (f : Bool → Bool) (x : Bool) → " ^ domain
        ^ {|
       Stamp (λ where .get → x) (f x)
test f x eq with f x
test f x refl | true = yes
|}
      in
      accepts ~options (clause "f x ≡ true →");
      List.iter
        (fun binder ->
          rejects ~options (clause binder)
            "the type of the generated with-function is not well-formed")
        [ "(p : f x ≡ true) →"; "(_ : f x ≡ true) →" ];
      accepts ~options
        (types
       ^ {|
test : (f : Bool → Bool) (x : Bool) → f x ≡ true → (y : Bool) →
       Stamp (λ where .get → y) (f x)
test f x eq y with f x
test f x refl y | true = yes
|}
        ));
  it "should specialize a polymorphic proof before comparing relation indices"
    (fun () ->
      let proof ?(parameters = "{ℓ} {A : Set ℓ}") conclusion application =
        {|
open import Agda.Builtin.Equality
open import Agda.Primitive

Trans : {A : Set} → (A → A → Set) → Set
Trans R = ∀ {i j k} → R i j → R j k → R i k

trans : ∀ |}
        ^ parameters ^ {| {i j k : A} → i ≡ j → j ≡ k → |} ^ conclusion
        ^ {|
trans refl q = q

carry : {A : Set} {R : A → A → Set} → Trans R → Trans R
carry p = p

test : {A : Set} → Trans {A} _≡_
test {i = i} {k = k} = carry |}
        ^ application ^ " {k = k}\n"
      in
      let implicit = "trans {i = i}" in
      accepts ~bare:true (proof "i ≡ k" implicit);
      accepts ~bare:true
        (proof ~parameters:"{A : Set}" "i ≡ k" implicit
        ^ {|
open import Agda.Builtin.Nat
compute : test {Nat} {zero} {zero} {zero} refl refl ≡ refl
compute = refl
|}
        );
      accepts ~bare:true (proof "i ≡ k" ("{R = _≡_} " ^ implicit));
      rejects ~bare:true (proof "i ≡ k" "trans {i = k}") "!=<";
      rejects ~bare:true
        (proof ~parameters:"{T : Set} {ℓ} {A : Set ℓ}" "i ≡ k" implicit)
        "unsolved metavariable";
      rejects ~bare:true (proof "j ≡ k" implicit) "!=<");
  it "should let a later conversion determine the relation for symmetry"
    (fun () ->
      let fold target =
        {|
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

Sym : (Nat → Nat → Set) → Set
Sym S = ∀ {x y} → S x y → S y x

sym : ∀ {a} {A : Set a} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

data Box (R : Nat → Nat → Set) (x y : Nat) : Set where
  box : R x y → Box R x y

fold : {R S : Nat → Nat → Set} → Sym S →
       (∀ {x y} → R x y → S x y) → (∀ {x y} → Box R x y → S y x)
fold flip convert (box p) = flip (convert p)

convert : ∀ {x y} → x ≡ y → suc x ≡ suc y
convert refl = refl

test : ∀ {x y} → Box _≡_ x y → |}
        ^ target ^ "\ntest = fold sym convert\n"
      in
      accepts ~bare:true (fold "suc y ≡ suc x");
      rejects ~bare:true (fold "y ≡ x") "!=<");
  it "should let a later path determine interval application in a family"
    (fun () ->
      let keep endpoints operands =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
apply : {A : Set} {B : A → Set} (x : A) → B x → B x
apply x y = y
module _ {D : Set} {a b : D} (P : D → Set) (x : P a) (y : P b)
         (r : a ≡ b) (pr : PathP (λ i → P (r i)) x y) where
  keep : PathP (λ i → P (r i)) x y
  keep = apply {B = λ p → PathP (λ i → P (p i)) |}
        ^ endpoints ^ "} " ^ operands ^ "\n"
      in
      accepts ~bare:true (keep "x y" "r pr");
      rejects ~bare:true (keep "y y" "r pr") "P b !=< P a";
      rejects ~bare:true (keep "x x" "r pr") "P a !=< P b";
      rejects ~bare:true (keep "x y" "(λ i → r (primINeg i)) pr") "P a !=<";
      rejects ~bare:true (keep "x y" "r (λ _ → x)") "P a !=<");
  it "should resolve local interval applications from a later operand"
    (fun () ->
      let context path =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical

Both : Set → Set → Set
Both A B = A → B

module _ {D : Set} {a b : D} (P : D → Set) (x : P a) (y : P b)
         (tag : |}
        ^ path ^ " → Set) where\n"
      in
      let law endpoints path =
        context path
        ^ {|  use : ((p : a ≡ b) → Set) → Set₁
  use R = (p : a ≡ b) → R p → Set

  example : Set₁
  example = use Law
    where
    Law = λ p → Both (PathP (λ i → P (p i)) |}
        ^ endpoints ^ ") (tag p)\n"
      in
      accepts ~bare:true (law "x y" "a ≡ b");
      rejects ~bare:true (law "x y" "b ≡ a") "!=<";
      rejects ~bare:true (law "y y" "a ≡ b") "!=<";
      rejects ~bare:true (law "x x" "a ≡ b") "!=<";
      rejects ~bare:true (law "_ y" "a ≡ b") "unsolved metavariable";
      (* Outside the local block, Agda leaves the type of Law open. *)
      rejects ~bare:true
        (context "a ≡ b"
       ^ {|  Law = λ p → Both (PathP (λ i → P (p i)) x y) (tag p)
  check : (p : a ≡ b) → Law p → PathP (λ i → P (p i)) x y → tag p
  check p f = f
|}
        )
        "!=<");
  it "should keep erased variables out of run-time code as the model does"
    (fun () ->
      (* [Quantities] in context.agda (decision 0526): run-time code uses
         only run-time variables, while types, erased arguments, and erased
         bindings may use any. Pinned Agda 2.8.0 gives the same answers. *)
      let options = "{-# OPTIONS --erasure #-}\n" in
      let ignore_erased = "g : @0 ℕ → ℕ\ng x = 0\n" in
      let secret = "@0 secret : ℕ\nsecret = 3\n" in
      accepts ~options
        (ignore_erased ^ secret
       ^ {|
id′ : (@0 A : Set) → A → A
id′ A x = x

use : @0 ℕ → ℕ
use n = g n

bound : ℕ → ℕ
bound n = let @0 m : ℕ
              m = suc n
          in n

same : (@0 n : ℕ) → n ≡ secret → ℕ
same n p = 0
|}
        );
      rejects ~options "f : @0 ℕ → ℕ\nf x = x\n" "[VariableIsErased]";
      rejects ~options "h : ℕ → ℕ\nh x = x\n\nuse : @0 ℕ → ℕ\nuse n = h n\n"
        "[VariableIsErased]";
      (* Agda reports [VariableIsErased] for the let-bound name. *)
      rejects ~options
        "bound : ℕ → ℕ\n\
         bound n = let @0 m : ℕ\n\
        \              m = suc n\n\
        \          in m\n"
        "is declared erased, so it cannot be used here";
      rejects ~options
        (secret ^ "leak : ℕ\nleak = secret\n")
        "[DefinitionIsErased]";
      rejects ~options "k : @0 ℕ → ℕ\nk zero = 0\nk (suc n) = 1\n"
        "[SplitError.ErasedDatatype");
  it "should wait for a record family before splitting a field in a clause"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      accepts ~options
        {|
open import Agda.Builtin.Sigma

apply : {P : ℕ → Set} → (Σ ℕ P → ℕ) → Σ ℕ P → ℕ
apply f pair = f pair

witness : Σ ℕ (λ n → n ≡ zero)
witness = zero , refl

result : ℕ
result = (apply (λ { (_ , refl) → 1 })) witness

test : result ≡ 1
test = refl
|};
      rejects ~options
        {|
open import Agda.Builtin.Sigma

apply : {P : ℕ → Set} → (Σ ℕ P → ℕ) → ((n : ℕ) → P n) → ℕ
apply f h = f (0 , h 0)

result : ℕ
result = (apply (λ { (_ , refl) → 1 })) (λ n → refl {x = n})
|}
        "cannot eliminate the reflexive equation";
      let prefix =
        {|
open import Agda.Builtin.Sigma

apply : {A : Set} → (Σ ℕ (λ _ → A) → ℕ) → A → ℕ
apply f x = f (0 , x)

result : ℕ
result = (apply (λ { (_ , true) → 1|}
      in
      let both = prefix ^ " ; (_ , false) → 2 })) " in
      accepts ~options (both ^ "false\ntest : result ≡ 2\ntest = refl\n");
      rejects ~options (prefix ^ " })) true\n") "incomplete pattern matching";
      rejects ~options
        (prefix ^ " ; (_ , false) → true })) true\n")
        "Bool !=< Nat";
      rejects ~options (both ^ "_\n") "cannot match on a value");
  it "should check erased pattern lambdas only in erased contexts" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let definition = "f : @0 ℕ → ℕ\nf = λ @0 { n → n }\n" in
      accepts ~options ("@0 " ^ definition);
      accepts ~options "@0 f : ℕ → ℕ\nf = λ @erased where\n  n → n\n";
      accepts ~options
        "use : @0 (ℕ → ℕ) → ℕ\nuse _ = 0\nx : ℕ\nx = use (λ @0 { n → n })\n";
      rejects ~options definition "[LambdaIsErased]";
      rejects ~options "f : ℕ → ℕ\nf = λ @0 @0 { n → n }\n" "[LambdaIsErased]";
      rejects "f : ⊥ → ℕ\nf = λ @0 ()\n" "[AttributeKindNotEnabled]";
      rejects ~options "f : ℕ → ℕ\nf = λ @erased where\n  n → 0\n"
        "[LambdaIsErased]";
      rejects ~options "@0 f : ℕ → ℕ\nf = λ @0 { n → true }\n" "Bool !=< Nat";
      rejects "f : ℕ → ℕ\nf = λ @0 { n → n }\n" "[AttributeKindNotEnabled]");
  it "should check erased domains and binder types in compile-time mode"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      accepts ~options
        {|
arrow : @0 ℕ → ℕ
arrow _ = 0

pi : (@0 A : Set) → (@0 a : A) → Set
pi A a = ℕ

annotated : (@0 A : Set) → ((A → ℕ) → ℕ) → ℕ
annotated A k = k (λ (x : A) → 0)

kept : ((@0 n : ℕ) → ℕ) → ℕ
kept k = k 3

constant : ℕ
constant = kept (λ n → 0)

inferred : ℕ
inferred = (λ (@0 n : ℕ) → 0) 1
|};
      (* The domain of a function type that is not erased is run-time code. *)
      rejects ~options "G : (@0 A : Set) → Set\nG A = A → A\n"
        "[VariableIsErased]";
      rejects ~options
        "h : ((@0 n : ℕ) → ℕ) → ℕ\nh k = k 3\n\nf : ℕ\nf = h (λ n → n)\n"
        "[VariableIsErased]";
      rejects ~options "f : ℕ → ℕ\nf = λ (@0 n) → 0\n" "an erased lambda binder";
      (* [@0 {{A}} → B] takes an erased instance, which instance search can
         use only in compile-time mode. *)
      let choose =
        "choose : (b : Bool) → (@0 {{ b ≡ true }} → ℕ) → (@0 {{ b ≡ false }} → \
         ℕ) → ℕ\n\
         choose true x y = x\n\
         choose false x y = y\n"
      in
      accepts ~options choose;
      rejects ~options
        (choose
       ^ "proof : (b : Bool) → @0 {{ b ≡ true }} → b ≡ true\n\
          proof b {{p}} = p\n")
        "[VariableIsErased]");
  it "should read a hidden domain without a name" (fun () ->
      (* Agda 2.8.0 accepts the same file. *)
      accepts
        "postulate f : {ℕ} → ℕ\n\
         g : {Bool} → Bool\n\
         g {b} = b\n\
         x : ℕ\n\
         x = f {1}\n\
         y : g {true} ≡ true\n\
         y = refl\n");
  it "should require a type for an unused let definition" (fun () ->
      rejects
        {|
id : {A : Set} → A → A
id x = x

unused : ℕ
unused = let functions = id ∷ [] in 0
|}
        "unsolved metavariable");
  it "should reject a character literal beyond the last code point" (fun () ->
      (* Agda 2.8.0: "character literal out of bounds". *)
      let chars = "open import Agda.Builtin.Char\n" in
      accepts (chars ^ "c : Char\nc = '\\1114111'\n");
      rejects
        (chars ^ "c : Char\nc = '\\1114112'\n")
        "character code out of bounds");
  it "should require a conversion before using a negative literal" (fun () ->
      rejects "negative : ℕ\nnegative = -2\n" "need the FROMNEG builtin");
  it "should ignore converters loaded for an unrelated module" (fun () ->
      let modules =
        [
          ( "Conversion",
            {|
module Conversion where
open import Agda.Builtin.Nat using (Nat)
negate : Nat → Nat
negate n = n
{-# BUILTIN FROMNEG negate #-}
|}
          );
          ( "UsesNegative",
            {|
module UsesNegative where
open import Agda.Builtin.Nat using (Nat)
negative : Nat
negative = -2
|}
          );
        ]
      in
      rejects ~modules "import Conversion\nimport UsesNegative\n"
        "need the FROMNEG builtin");
  it "should check the literal argument against the converter's domain"
    (fun () ->
      rejects
        {|
from-negative : Bool → ℕ
from-negative _ = 0
{-# BUILTIN FROMNEG from-negative #-}
negative : ℕ
negative = -2
|}
        "!=<");
  it "should compare values of a record with singleton fields by eta" (fun () ->
      let prefix =
        {|
open import Agda.Builtin.Unit using (⊤)

record Wrapper (A : Set) : Set where
  field
    contents : A
|}
      in
      accepts (prefix ^ "equal : (x y : Wrapper ⊤) → x ≡ y\nequal _ _ = refl\n");
      rejects
        (prefix ^ "bad : (x y : Wrapper ℕ) → x ≡ y\nbad _ _ = refl\n")
        "!=<");
  it "should compare applications of one head at its argument types" (fun () ->
      (* As upstream's [compareElims]: arguments of type ⊤ are equal by
         eta, so the applications are equal too. *)
      let prefix =
        {|
open import Agda.Builtin.Unit using (⊤)

T : Bool → Set
T true = ⊤
T false = ⊤

postulate
  P : ⊤ → ⊤ → Set
  h : ⊤ → ℕ
|}
      in
      accepts
        (prefix
       ^ {|
same : (g : ⊤ → Bool) (y z : ⊤) → g y ≡ g z
same g y z = refl

refined : (d : Bool) (g : T d → Bool) (y z : T d) → g y ≡ g z
refined true g y z = refl
refined false g y z = refl

defined : (y z : ⊤) → P y z ≡ P z y
defined y z = refl

postulated : (y z : ⊤) → suc (h y) ≡ suc (h z)
postulated y z = refl

erased : (g : .ℕ → Bool) → g 0 ≡ g 1
erased g = refl
|}
        );
      List.iter
        (fun body -> rejects (prefix ^ body) "!=<")
        [
          {|
bad : (g : Bool → Bool) (y z : Bool) → g y ≡ g z
bad g y z = refl
|};
          {|
bad : (g : ⊤ → Bool → Bool) (y : ⊤) → g y true ≡ g y false
bad g y = refl
|};
          {|
postulate Q : Bool → Set
bad : Q true ≡ Q false
bad = refl
|};
        ]);
  it "should compare functions and records by eta at their types" (fun () ->
      (* As upstream's [compareTerm]: at a function type, two values are
         compared applied to a fresh variable, and at a record type with
         eta, a constructor and a neutral value are compared by fields.
         The fields and the variables of type ⊤ are then equal. *)
      let prefix =
        {|
open import Agda.Builtin.Unit using (⊤; tt)

record R : Set where
  constructor mk
  field
    a : Bool
    b : ⊤
open R

record Pair (A : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : ⊤
open Pair

record Dependent : Set₁ where
  constructor mkD
  field
    T : Set
    t : T
    u : ⊤
open Dependent
|}
      in
      accepts
        (prefix
       ^ {|
under : (g : ⊤ → Bool) → (λ (y : ⊤) (z : ⊤) → g y) ≡ (λ y z → g z)
under g = refl

bound : (y z : ⊤) → (λ (h : ⊤ → Bool) → h y) ≡ (λ h → h z)
bound y z = refl

fields : (g : R → Bool) (r : R) (u : ⊤) → g r ≡ g (mk (a r) u)
fields g r u = refl

reversed : (g : R → Bool) (r : R) (u : ⊤) → g (mk (a r) u) ≡ g r
reversed g r u = refl

nested : (g : (Bool → Pair Bool) → Bool) (f : Bool → Pair Bool) →
         g f ≡ g (λ x → fst (f x) , tt)
nested g f = refl

dependent : (g : Dependent → Bool) (d : Dependent) (v : ⊤) →
            g d ≡ g (mkD (T d) (t d) v)
dependent g d v = refl
|}
        );
      List.iter
        (fun body -> rejects (prefix ^ body) "!=<")
        [
          {|
bad : (g : Bool → Bool) → (λ (y : Bool) (z : Bool) → g y) ≡ (λ y z → g z)
bad g = refl
|};
          {|
bad : (g : R → Bool) (r : R) (u : ⊤) → g r ≡ g (mk true u)
bad g r u = refl
|};
          {|
record S : Set where
  no-eta-equality
  constructor mkS
  field
    a : Bool
    b : ⊤
open S

bad : (g : S → Bool) (s : S) (u : ⊤) → g s ≡ g (mkS (a s) u)
bad g s u = refl
|};
        ]);
  it "should retry a postponed equation at its head's type" (fun () ->
      (* [H _n y ≡ H _n z] waits for [_n]. Once [fix] solves it, the
         equation is [g y = g z], and upstream compares [y] and [z] at
         [g]'s domain. *)
      let program domain =
        Printf.sprintf
          {|
open import Agda.Builtin.Unit using (⊤)

postulate g : %s → Bool

H : ℕ → %s → Bool
H zero t = g t
H (suc n) t = g t

record Box (y z : %s) : Set where
  field
    n : ℕ
    eq : H n y ≡ H n z
    fix : n ≡ zero

test : (y z : %s) → Box y z
test y z = record { n = _ ; eq = refl ; fix = refl }
|}
          domain domain domain domain
      in
      accepts (program "⊤");
      rejects (program "Bool") "!=<");
  it "should compare proofs of a proposition as equal" (fun () ->
      (* Upstream's [compareIrrelevant]: any two proofs agree, and a
         metavariable among them is solved when it can be. *)
      let options = "{-# OPTIONS --prop #-}\n" in
      accepts ~options
        {|
record Box (A : Prop) (x : A) : Set where
  constructor box

postulate
  P : Prop
  p1 p2 : P

foo : {c : P} → Box P c → Set₁
foo _ = Set

solved : Box P p1 → Set₁
solved b = foo b

given : Box P p1 → Set₁
given b = foo {p2} b

boxes : Box P p1 ≡ Box P p2
boxes = refl
|};
      rejects ~options
        {|
record Box (A : Set) (x : A) : Set where
  constructor box

bad : Box Bool true ≡ Box Bool false
bad = refl
|}
        "!=<");
  it "should scope shared binder types outside the whole typed group" (fun () ->
      accepts
        {|
A : Set
A = ℕ

select : (A {hidden} ⦃ named ⦄ last : A) → ℕ
select A {hidden} ⦃ named ⦄ last = hidden

select-works : select 1 {2} ⦃ 3 ⦄ 4 ≡ 2
select-works = refl

select-lambda : ℕ → {hidden : ℕ} → ℕ
select-lambda = λ (A {hidden} : A) → hidden

select-lambda-works : select-lambda 1 {2} ≡ 2
select-lambda-works = refl

module Scoped (A {hidden} : A) where
  result : ℕ
  result = hidden
|};
      rejects "postulate\n  wrong : (B {x} : B) → Set\n" "not in scope: B");
  it "should infer an addend when clauses return a variable or a constructor"
    (fun () ->
      accepts
        {|
left-addend : ∀ {m} n → m + n ≡ m + n → ℕ
left-addend {m} n _ = m

infer-left-addend : ∀ m n → m + n ≡ m + n → ℕ
infer-left-addend m n equality = left-addend n equality

computed : infer-left-addend 3 5 refl ≡ 3
computed = refl
|});
  it "should infer a successor addend through a known sum result" (fun () ->
      let prefix =
        {|
left-addend : ∀ {m} n → m + n ≡ m + n → ℕ
left-addend {m} n _ = m
|}
      in
      accepts
        (prefix
       ^ {|
successor-addend : ∀ m n → suc (m + n) ≡ suc (m + n) → ℕ
successor-addend m n p = left-addend n p

literal-addend : ∀ n → suc (suc n) ≡ suc (suc n) → ℕ
literal-addend n p = left-addend n p

test-successor : successor-addend 1 5 refl ≡ 2
test-successor = refl

test-literal : literal-addend 5 refl ≡ 2
test-literal = refl
|}
        );
      rejects
        (prefix
       ^ {|
different-tail : ∀ m n → suc (m + n) ≡ suc (m + n) → ℕ
different-tail m n p = left-addend m p
|}
        )
        (* As pinned Agda 2.8.0, inverting [_+_] reaches [m != n]. *)
        "!=<");
  it "should elaborate let declarations between function binders" (fun () ->
      let prefix =
        {|
open import Agda.Builtin.Sigma

pair : ℕ → Σ ℕ (λ _ → ℕ)
pair n = n , suc n

project : ∀ n (let (a , b) = pair n) (p : a ≡ n) → b ≡ suc n
project n p = refl

again : (let A = ℕ) → A → A
again x = x

normal : (let A = ℕ in A) → ℕ
normal x = x
|}
      in
      accepts (prefix ^ "closed : project 2 refl ≡ refl\nclosed = refl\n");
      rejects (prefix ^ "outside : ℕ\noutside = b\n") "not in scope: b");
  it "should scope an opening in a function telescope over later binders"
    (fun () ->
      let prefix =
        {|
module Family (A : Set) where
  Carrier : Set
  Carrier = A

local-opening : ∀ (A : Set) (open Family A using (Carrier)) (x : Carrier) → Carrier
local-opening A x = x

head-opening : (open Family ℕ renaming (Carrier to Here)) → Here → Here
head-opening x = x
|}
      in
      accepts
        (prefix
       ^ "computed : local-opening ℕ 3 ≡ head-opening 3\ncomputed = refl\n");
      rejects
        (prefix ^ "outside : Carrier → Carrier\noutside x = x\n")
        "not in scope: Carrier");
  it "should apply do operands through in-scope operators" (fun () ->
      accepts
        {|
module _ (_>>=_ : ℕ → (ℕ → ℕ) → ℕ) (_>>_ : ℕ → ℕ → ℕ) where
  infixl 2 _>>_
  steps : ℕ → ℕ
  steps x = do
    x ← suc x
    3
    y <- suc x
    _ ← 9
    x + y

  same : (x : ℕ) → steps x ≡
         _>>=_ (suc x) (λ y → _>>_ 3 (_>>=_ (suc y) (λ z → _>>=_ 9 (λ _ → y + z))))
  same x = refl

single : (do ℕ)
single = do 7
|};
      accepts
        {|
apply : (F : Set → Set) → ({A : Set} → A → F A) →
        ({A B : Set} → F A → (A → F B) → F B) →
        {A B : Set} → F (A → B) → F A → F B
apply F wrap _>>=_ mf mx = do
  f ← mf
  x ← mx
  wrap (f x)
|};
      rejects
        "postulate\n  _>>=_ : ℕ → (ℕ → ℕ) → ℕ\nbad : ℕ\nbad = do\n  1\n  2\n"
        "not in scope for do notation: _>>_";
      rejects "bad : ℕ\nbad = do\n  x ← 1\n  x\n"
        "not in scope for do notation: _>>=_";
      rejects
        "postulate\n\
        \  _>>=_ : ℕ → (ℕ → ℕ) → ℕ\n\
         bad : ℕ\n\
         bad = do\n\
        \  x ← x\n\
        \  x\n"
        "not in scope: x";
      rejects
        "postulate\n\
        \  _>>=_ : ℕ → (ℕ → ℕ) → ℕ\n\
         bad : ℕ\n\
         bad = do\n\
        \  zero ← 1\n\
        \  zero\n"
        "incomplete pattern matching");
  it "should bind a hidden lambda argument by its name" (fun () ->
      let apply =
        {|
apply : ({A : Set} {B : ℕ} → ℕ) → ℕ
apply k = k {ℕ} {7}
|}
      in
      accepts
        (apply
       ^ {|
second : apply (λ {B = b} → b) ≡ 7
second = refl

both : ({x : ℕ} {y : ℕ} → ℕ → ℕ) → ℕ
both k = k {1} {2} 3

sum : both (λ {x = a} {y = _} c → a + c) ≡ 4
sum = refl
|}
        );
      rejects
        (apply ^ "wrong : ℕ\nwrong = apply (λ {C = c} → c)\n")
        "a lambda cannot have the type");
  it "should match the alternatives of a bind and scope do lets" (fun () ->
      accepts
        {|
open import Agda.Builtin.Maybe

_>>=_ : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
nothing >>= _ = nothing
just x >>= k = k x

pred? : ℕ → Maybe ℕ
pred? zero = nothing
pred? (suc n) = just n

twice : ℕ → Maybe ℕ
twice n = do
  just m ← just (pred? n) where nothing → just 100
  zero ← pred? m
    where suc k → just k
  let r = m + 1
      s = r + r
  just s

values : twice 5 ≡ just 2
values = refl

fallback : twice 0 ≡ just 100
fallback = refl

doubled : twice 2 ≡ just 4
doubled = refl
|};
      rejects
        {|
open import Agda.Builtin.Maybe

_>>=_ : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
nothing >>= _ = nothing
just x >>= k = k x

partial : Maybe ℕ → Maybe ℕ
partial m = do
  just n ← just m where just _ → nothing
  just n
|}
        "incomplete pattern matching");
  it "should determine a do-bound telescope before looking up a hidden name"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source type_ argument =
        {|
open import Agda.Primitive using (Setω)
record Monad (M : ∀ {ℓ} → Set ℓ → Set ℓ) : Setω where
  field _>>=_ : ∀ {a b} {A : Set a} {B : Set b} → M A → (A → M B) → M B
open Monad ⦃ ... ⦄ using (_>>=_)

record Ops (M : ∀ {ℓ} → Set ℓ → Set ℓ) : Setω where
  field
    get : ∀ {a} {A : Set a} → ℕ → M A
    put : ∀ {a} {A : Set a} → A → M ℕ
open Ops ⦃ ... ⦄ using (get; put)

module _ {M : ∀ {ℓ} → Set ℓ → Set ℓ} ⦃ _ : Monad M ⦄ ⦃ _ : Ops M ⦄
         {N : ∀ {ℓ} → Set ℓ → Set ℓ} ⦃ _ : Monad N ⦄ ⦃ _ : Ops N ⦄
         {a b} (A : Set a) (B : A → Set b) where
  demo : ℕ → A → M ℕ
  demo m x = do
    f ← get {A = |}
        ^ type_ ^ "} m\n    put (f " ^ argument ^ ")\n"
      in
      let hidden = source "∀ {y : A} → B y" in
      accepts ~options (hidden "{y = x}");
      accepts ~options (source "∀ ⦃ y : A ⦄ → B y" "⦃ y = x ⦄");
      rejects ~options (hidden "{y = m}") "!=<";
      rejects ~options (hidden "{z = x}") "not a function type";
      rejects ~options (hidden "⦃ y = x ⦄") "not a function type";
      rejects ~options (source "A" "{y = x}") "not a function type");
  it "should require exhaustive patterns in a do bind" (fun () ->
      let pair =
        {|
record Pair : Set where
  constructor _,_
  field
    first second : ℕ

_>>=_ : {A B : Set} → A → (A → B) → B
x >>= k = k x
|}
      in
      accepts
        (pair
       ^ {|
swap : Pair → Pair
swap p = do
  (a , b) ← p
  b , a

swapped : swap (1 , 2) ≡ (2 , 1)
swapped = refl
|}
        );
      rejects
        (pair
       ^ {|
data Maybe : Set where
  nothing : Maybe
  just : ℕ → Maybe

unwrap : Maybe → ℕ
unwrap m = do
  just n ← m
  n
|}
        )
        "incomplete pattern matching");
  it "should respect shadowing of generated operators under a do bind"
    (fun () ->
      let bind = {|
_>>=_ : {A B : Set} → A → (A → B) → B
x >>= k = k x
|} in
      let sequence_block =
        {|
sequence : ℕ
sequence = do
  _>>_ ← (λ (_ _ : ℕ) → 7)
  1
  2
|}
      in
      accepts
        (bind ^ {|
_>>_ : ℕ → ℕ → ℕ
x >> y = x + y
|} ^ sequence_block
       ^ {|
sequence-result : sequence ≡ 7
sequence-result = refl

bind-result : (do
  _>>=_ ← (λ (_ : ℕ) (_ : ℕ → ℕ) → 8)
  x ← 1
  x) ≡ 8
bind-result = refl
|}
        );
      rejects (bind ^ sequence_block) "not in scope for do notation: _>>_");
  it "should ensure that hidden arguments are inserted and can be given"
    (fun () ->
      accepts
        {|
id : {A : Set} → A → A
id x = x
a : ℕ
a = id 1
b : ℕ
b = id {ℕ} 1
c : ℕ
c = id {A = ℕ} 1
const : {A : Set} {B : Set} → A → B → A
const x _ = x
d : ℕ
d = const {B = Bool} 1 true
|};
      rejects {|
id : {A : Set} → A → A
id x = x
bad : ℕ
bad = id {Bool} 1
|}
        "!=<";
      rejects {|
f : ℕ → ℕ
f x = x
bad : ℕ
bad = f {ℕ} 1
|}
        "unexpected hidden argument");
  it "should ensure that hidden lambdas are inserted for hidden function types"
    (fun () ->
      accepts
        {|
id : {A : Set} → A → A
id = λ x → x
id″ : {A : Set} → A → A
id″ {A} = λ (x : A) → x
use : ({A : Set} → A → A) → ℕ
use f = f 1
a : use id ≡ 1
a = refl
|};
      rejects "f : ℕ → ℕ\nf = λ {x} → x\n" "hidden";
      (* The clause already binds the hidden argument, as upstream's does. *)
      rejects "id′ : {A : Set} → A → A\nid′ = λ {A} x → x\n" "hidden");
  (* Pinned Agda 2.8.0 accepts the first module and rejects the others. *)
  it "should bind a named hidden lambda argument with or without its type"
    (fun () ->
      accepts
        {|
use : ({A : Set} → A → A) → ℕ
use f = f 1
typed : use (λ {A = B : Set} (x : B) → x) ≡ 1
typed = refl
three : ℕ
three = let g = λ {A = B : Set} (x : B) → x in g 3
four : ℕ
four = let g = λ {A = B} (x : B) → x in g {A = ℕ} 4
|};
      rejects "t : ℕ\nt = let g = λ {A = B} (x : B) → x in g {B = ℕ} 3\n"
        "unexpected hidden argument";
      rejects
        "use : ({A : Set} → A → A) → ℕ\n\
         use f = f 1\n\
         t : ℕ\n\
         t = use (λ {A = B : ℕ} (x : B) → x)\n"
        "Nat !=< Set");
  (* Agda checks an inferred lambda's body against a new metavariable,
     which inserts the trailing hidden and instance arguments of a name or
     application below the binders. Pinned Agda 2.8.0 accepts the first
     module and rejects the others. *)
  it "should insert the trailing arguments of an inferred lambda's body"
    (fun () ->
      let f = "f : ⦃ _ : ℕ ⦄ → ℕ\nf ⦃ n ⦄ = n\n" in
      accepts
        (f
       ^ {|t : ℕ
t = (λ ⦃ x ⦄ → f) ⦃ 3 ⦄
u : ℕ
u = let g = λ ⦃ x : ℕ ⦄ → f in g ⦃ 4 ⦄
ok : t + u ≡ 7
ok = refl
|}
        );
      rejects
        (f ^ "t : ℕ\nt = (λ (x : ℕ) → f) 3\n")
        "No instance of type Nat was found in scope.";
      rejects
        (f ^ "t : ℕ\nt = (λ ⦃ x ⦄ ⦃ y ⦄ → f) ⦃ 3 ⦄ ⦃ 4 ⦄\n")
        "Resolve instance argument of type Nat";
      (* The hidden argument depends on the lambda's variable, which a
         literal later instantiates, so it stays unsolved. *)
      rejects
        "id : {A : Set} → A → A\nid x = x\nt : ℕ\nt = (λ (x : ℕ) → id) 0 3\n"
        "this implicit argument cannot be inferred");
  it "should preserve local evidence with an implicit function argument"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let record =
        {|
P : ℕ → ℕ → Set
P x y = ∀ {k : ℕ} → k ≡ x → k ≡ y

record R : Set where
  no-eta-equality
  pattern
  constructor mk
  field
    x y : ℕ
    .p : P x y
|}
      in
      accepts ~options
        (record
       ^ {|
cong : ∀ {x y z w} .{a : P x z} .{b : P y w} →
       x ≡ y → z ≡ w → mk x z a ≡ mk y w b
cong refl refl = refl

test : (r s : R) → R.x r ≡ R.x s → R.y r ≡ R.y s → r ≡ s
test (mk x z _) (mk y w _) = cong
|}
        );
      rejects ~options
        (record ^ "bad : (x y : ℕ) → .(P x x) → R\nbad x y f = mk x y f\n")
        "!=<";
      rejects ~options
        (record ^ "bad : (x y : ℕ) → R\nbad x y = mk x y _\n")
        "this implicit argument cannot be inferred";
      rejects ~options
        {|
P : Set
P = ∀ {k : ℕ} → ℕ → ℕ
data R : Set where
  mk : .P → R
bad : .P → R
bad f = mk f
|}
        "this implicit argument cannot be inferred");
  it "should infer a family from the rigid arguments of a polymorphic operand"
    (fun () ->
      accepts
        {|
open import Agda.Builtin.Sigma

module _ (A : Set) (_∼_ : A → A → Set)
  (trans : {x y z : A} → x ∼ y → y ∼ z → x ∼ z) where

  join : (R : A → A → Set) →
         ({x y z : A} → R x y → R y z → R x z) →
         {x y : A} → Σ A (λ k → Σ (R x k) (λ _ → R k y)) → R x y
  join _ step (_ , left , right) = step left right

  inferred : {x y : A} → Σ A (λ k → Σ (x ∼ k) (λ _ → k ∼ y)) → x ∼ y
  inferred = join _ trans

  same : {x y : A} (p : Σ A (λ k → Σ (x ∼ k) (λ _ → k ∼ y))) →
         inferred p ≡ join _∼_ trans p
  same p = refl
|};
      accepts
        {|
poly : {n : ℕ} → n ≡ n
poly = refl
fixed : {unused : ℕ} → 3 ≡ 3
fixed = poly
|};
      accepts
        {|
open import Agda.Builtin.Sigma using (Σ; snd)

compose : {A : Set} {B : A → Set} {C : {x : A} → B x → Set₁} →
          ({x : A} (y : B x) → C y) → (g : (x : A) → B x) →
          (x : A) → C (g x)
compose f g x = f (g x)

module _ (I : Set) (Code : I → Set) (decode : {i : I} → Code i → Set) where
  unpack : Σ I Code → Set
  unpack = compose decode snd
|};
      rejects
        "poly : {n : ℕ} → n ≡ n\n\
         poly = refl\n\
         bad : {unused : ℕ} → 3 ≡ 4\n\
         bad = poly\n"
        "!=<");
  it
    "should ensure that functions are applied to as many arguments as they take"
    (fun () ->
      rejects "f : ℕ → ℕ\nf x = x\nbad : ℕ\nbad = f 1 2\n"
        "is not a function type";
      rejects "bad : ℕ\nbad = 1 2\n" "is not a function type";
      accepts
        {|
apply : {A B : Set} → (A → B) → A → B
apply f x = f x
a : apply suc 1 ≡ 2
a = refl
b : apply (apply (λ f → f) suc) 1 ≡ 2
b = refl
|});
  it "should ensure that lambdas need a function type" (fun () ->
      rejects "bad : ℕ\nbad = λ x → x\n" "a lambda cannot have the type";
      accepts "f : ℕ → ℕ → ℕ\nf = λ x y → x + y\n";
      accepts "f : (A : Set) → A → A\nf = λ A (x : A) → x\n";
      rejects "f : (A : Set) → A → A\nf = λ A (x : ℕ) → x\n" "!=<";
      (* Without an expected type the binder's type is found from its use. *)
      accepts "a : (λ x → x + 1) 1 ≡ 2\na = refl\n");
  it "should check dependent record binders through lexical projections"
    (fun () ->
      let body =
        {|
open import Agda.Builtin.Sigma

second : (A : Set) (B : A → Set) (p : Σ A B) → B (fst p)
second = λ A B (_ , y) → y

neutral : (p : Σ ℕ (λ _ → Bool)) → second ℕ (λ _ → Bool) p ≡ snd p
neutral p = refl

nested : ℕ → Σ ℕ (λ _ → Σ ℕ (λ _ → ℕ)) → ℕ → ℕ
nested x = λ (x , (y , z)) tail → x + y + z + tail

nested-value : nested 10 (1 , (2 , 3)) 4 ≡ 10
nested-value = refl

typed : Σ ℕ (λ _ → ℕ) → ℕ
typed = λ ((x , y) : Σ ℕ (λ _ → ℕ)) → y

typed-value : typed (2 , 3) ≡ 3
typed-value = refl
|}
      in
      accepts body;
      rejects (body ^ "bad : ℕ\nbad = y\n") "not in scope: y");
  it "should reject refutable, repeated, or irrelevant lambda patterns"
    (fun () ->
      rejects "bad : ℕ → ℕ\nbad = λ (suc n) → n\n"
        "needs the constructor of a record with eta";
      rejects
        {|
record R : Set where
  no-eta-equality
  constructor wrap
  field
    value : ℕ

bad : R → ℕ
bad = λ (wrap v) → v
|}
        "needs the constructor of a record with eta";
      rejects
        {|
open import Agda.Builtin.Sigma
bad : Σ ℕ (λ _ → ℕ) → ℕ
bad = λ (x , x) → x
|}
        "repeated pattern variable: x";
      rejects
        {|
record Secret : Set where
  constructor pack
  field
    .hidden : ℕ

bad : Secret → ℕ
bad = λ (pack hidden) → hidden
|}
        "hidden is declared irrelevant";
      rejects
        {|
record Secret : Set where
  constructor pack
  field
    value : ℕ
    .hidden : ℕ
bad : ℕ
bad = (λ .((pack n p) : Secret) → n) (pack 1 2)
|}
        "an irrelevant pattern in a lambda binder";
      rejects
        {|
open import Agda.Builtin.Sigma
bad : .(Σ ℕ (λ _ → ℕ)) → ℕ
bad = λ (x , y) → x
|}
        "an irrelevant pattern in a lambda binder");
  it "should ensure that let and underscore are checked" (fun () ->
      accepts
        {|
a : ℕ
a = let x = 1 ; y = x + x in y * y
b : a ≡ 4
b = refl
c : ℕ
c = let f : ℕ → ℕ
        f n = suc n
    in f (f 0)
d : c ≡ 2
d = refl
pair : {A : Set} → A → A → List A
pair x y = x ∷ y ∷ []
e : List ℕ
e = pair {_} 1 2
|};
      rejects "a : ℕ\na = let x = true in x\n" "!=<";
      (* A let-bound function has a single clause. *)
      rejects
        "a : ℕ\n\
         a = let pred : ℕ → ℕ\n\
        \        pred zero = zero\n\
        \        pred (suc m) = m\n\
        \    in pred 3\n"
        "not a valid let binding";
      rejects
        "a : ℕ\n\
         a = let f : ℕ → ℕ\n\
        \        f n = m\n\
        \          where m = n\n\
        \    in f 3\n"
        "not a valid let binding";
      (* Its patterns are binders: only record constructors can match. *)
      let boxed declaration =
        declaration
        ^ "unbox : Box → ℕ\n\
           unbox b = let f : Box → ℕ\n\
          \              f (box n) = n\n\
          \          in f b\n"
      in
      rejects
        (boxed "data Box : Set where\n  box : ℕ → Box\n")
        "match only on a record constructor";
      accepts
        (boxed "record Box : Set where\n  constructor box\n  field unbox : ℕ\n");
      rejects
        "a : ℕ → ℕ\na m = let f : ℕ → ℕ\n          f .m = m\n      in f m\n"
        "not a valid let binding";
      (* An argument is not named by an as-pattern; one inside a record
         pattern is a binder of its own. *)
      let pairs pattern =
        "record P : Set where\n\
        \  constructor _,_\n\
        \  field\n\
        \    a b : ℕ\n\
         g : ℕ\n\
         g = let f : P → ℕ\n\
        \        f " ^ pattern ^ " = 0\n    in f (1 , 2)\n"
      in
      rejects (pairs "p@(x , y)") "an as-pattern cannot name an argument";
      rejects (pairs "p@_") "an as-pattern cannot name an argument";
      accepts (pairs "(x , p)");
      (* A let is not recursive: its own name means what it meant around
         the let. *)
      let shadowed body =
        "g : ℕ → ℕ\ng x = x\nh : ℕ → ℕ\nh y = let g : ℕ → ℕ\n          g z = "
        ^ body ^ "\n      in g y\n"
      in
      accepts (shadowed "g (suc z)");
      rejects
        "h : ℕ → ℕ\nh y = let k : ℕ → ℕ\n          k z = k z\n      in k y\n"
        "not in scope: k");
  it "should check explicit instance arguments" (fun () ->
      accepts
        {|
it : {A : Set} → {{A}} → A
it {{x}} = x
a : it {{3}} ≡ 3
a = refl
named : {A : Set} {{x : A}} → A
named {{x = y}} = y
b : named {{x = 4}} ≡ 4
b = refl
|};
      rejects "it : {{ℕ}} → ℕ\nit {{x}} = x\nn : ℕ\nn = it\n"
        "No instance of type";
      rejects
        "it : {A : Set} → {{A}} → A\nit {{x}} = x\nn : ℕ\nn = it {{true}}\n"
        "!=<");
  it "should ensure that a field is projected after a dot" (fun () ->
      let records =
        {|
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open _×_
record Irr (A : Set) : Set where
  constructor [_]
  field .irr : A
open Irr
|}
      in
      accepts
        (records
       ^ {|
p : ℕ × (Bool × ℕ)
p = 1 , (true , 3)
a : p .fst ≡ 1
a = refl
b : p .snd .snd ≡ 3
b = refl
c : (p .snd) .fst ≡ snd p .fst
c = refl
make : {A : Set} → A → A × A
make x = x , x
d : make 2 .fst + make 3 .snd ≡ 5
d = refl
swap : ℕ × Bool → Bool × ℕ
swap q = q .snd , q .fst
|}
        );
      rejects (records ^ "p : ℕ\np = 1 .fst\n") "fst is not a field of Nat";
      rejects
        (records ^ "f : ℕ → ℕ × ℕ\nf n = n , n\np : ℕ\np = f .fst\n")
        "fst is not a field of";
      (* An irrelevant field has no projection function, in any position. *)
      rejects
        (records ^ "bad : {A : Set} → Irr A → Irr A\nbad r = [ r .irr ]\n")
        "the projection of an irrelevant field cannot be used";
      rejects
        (records ^ "bad : {A : Set} → Irr A → Irr A\nbad r = [ irr r ]\n")
        "the projection of an irrelevant field cannot be used");
  it "should ensure that a variable given twice does not block what ignores it"
    (fun () ->
      let compose =
        {|
infixr 9 _∘_
infixr -1 _$_
_$_ : ∀ {A : Set} {B : A → Set} → ((x : A) → B x) → ((x : A) → B x)
f $ x = f x
_∘_ : ∀ {A : Set} {B : A → Set} {C : {x : A} → B x → Set} →
      (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) → ((x : A) → C (g x))
f ∘ g = λ x → f (g x)
|}
      in
      (* The family of [_$ a] is a metavariable applied to [a] twice: once as a
     variable in scope and once as the argument. It is constant, so it is
     found. *)
      accepts
        (compose
       ^ {|
t : {A B : Set} → A → (B → ⊥) → (A → B) → ⊥
t a ¬b = ¬b ∘ (_$ a)
u : {A B : Set} → A → (B → ⊥) → (A → B) → ⊥
u a ¬b = ¬b ∘ (λ f → f a)
pick : {P : ℕ → ℕ → Set} (n : ℕ) → P n n → P n n
pick n p = p
good : (n : ℕ) → 3 ≡ 3
good n = pick n refl
|}
        );
      (* Two equations that each repeat a variable can settle the matter between
     them: [?g x = f x] shows that [y] is of no use, and [?g y = f y] is then
     a pattern. *)
      accepts
        {|
cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl
icong : ∀ {A B : Set} {f : A → B} {x y} → x ≡ y → f x ≡ f y
icong = cong _
icong′ : ∀ {A B : Set} {f : A → B} {x y} → x ≡ y → f x ≡ f y
icong′ {f = f} {x} {y} p = cong _ p
|};
      (* One such equation alone does not. *)
      rejects
        {|
u : (f : ℕ → ℕ) (x : ℕ) → f x ≡ f x → ℕ
u f x q = x
v : (f : ℕ → ℕ) (x : ℕ) → ℕ
v f x = u _ x (refl {x = f x})
|}
        "unsolved metavariable";
      (* A family that must mention the repeated variable is not guessed. *)
      rejects
        {|
pick : {P : ℕ → ℕ → Set} (n : ℕ) → P n n → P n n
pick n p = p
bad : (n : ℕ) → n ≡ n
bad n = pick n refl
|}
        "unsolved metavariable");
  it "should ensure that a stuck application is compared by its arguments"
    (fun () ->
      let decisions =
        {|
open import Agda.Builtin.Unit using (⊤; tt)
T : Bool → Set
T true = ⊤
T false = ⊥
infix 2 _because_
record Dec (A : Set) : Set where
  constructor _because_
  field
    does : Bool
    proof : T does → A
isYes : {A : Set} → Dec A → Bool
isYes (true because _) = true
isYes (false because _) = false
True : {A : Set} → Dec A → Set
True a? = T (isYes a?)
toWitness : {A : Set} {a? : Dec A} → True a? → A
toWitness {a? = true because p} _ = p tt
toWitness {a? = false because _} ()
|}
      in
      (* [True ?a] against [True d]: every clause of [T] and of [isYes] gives a
     constructor or a type, so [T (isYes ?a)] can only be the stuck
     [T (isYes d)] by [?a] being [d]. *)
      accepts
        (decisions
       ^ {|
use : {A : Set} (d : Dec A) → True d → A
use d s = toWitness s
apply : {A : Set} (d : ℕ → Dec A) → True (d 0) → A
apply d s = toWitness s
|}
        );
      (* A function that may reduce to itself gives no such conclusion:
     [skip (suc m)] is [skip m] as well. *)
      rejects
        {|
skip : ℕ → ℕ
skip zero = zero
skip (suc n) = skip n
P : ℕ → Set
P n = n ≡ n
use : {n : ℕ} → P (skip n) → ℕ
use {n} _ = n
t : (m : ℕ) → P (skip m) → ℕ
t m p = use p
|}
        "unsolved");
  it "should ensure that idiom brackets apply through pure and ap" (fun () ->
      let maybe =
        {|
data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A
pure : {A : Set} → A → Maybe A
pure = just
infixl 4 _<*>_
_<*>_ : {A B : Set} → Maybe (A → B) → Maybe A → Maybe B
just f <*> just x = just (f x)
_ <*> _ = nothing
|}
      in
      accepts
        (maybe
       ^ {|
a : ⦇ suc (just 2) ⦈ ≡ just 3
a = refl
b : ⦇ just 1 + just 2 ⦈ ≡ just 3
b = refl
c : ⦇ 5 ⦈ ≡ just 5
c = refl
d : ⦇ (just 1) + nothing ⦈ ≡ nothing
d = refl
e : Maybe ℕ
e = ⦇ _+_ (just 1) (just 2) ⦈
|}
        );
      (* The brackets mean whatever [pure] and [_<*>_] are where they stand. *)
      accepts
        {|
pure : ℕ → ℕ
pure n = suc n
_<*>_ : ℕ → ℕ → ℕ
m <*> n = m + n
a : ⦇ 1 2 3 ⦈ ≡ 7
a = refl
|};
      rejects "t : ℕ\nt = ⦇ suc 2 ⦈\n" "pure needs to be in scope");
  it "should ensure that record expressions need a record type" (fun () ->
      let r = "record R : Set where\n  field\n    n : ℕ\n    b : Bool\n" in
      accepts (r ^ "x : R\nx = record { n = 1 ; b = true }\n");
      accepts (r ^ "x : R\nx = record { b = true ; n = 1 }\n");
      (* A field that is left out is to be inferred, like an underscore. *)
      rejects (r ^ "x : R\nx = record { n = 1 }\n") "unsolved metavariable";
      accepts
        {|
open import Agda.Builtin.Unit using (⊤)
record Setoid : Set₁ where
  field
    Carrier : Set
    _≈_ : Carrier → Carrier → Set
    extra : ⊤
s : Setoid
s = record { _≈_ = _≡_ {A = ℕ} }
a : Setoid.Carrier s ≡ ℕ
a = refl
record Dep : Set where
  field
    n : ℕ
    p : n ≡ 3
d : Dep
d = record { p = refl }
b : Dep.n d ≡ 3
b = refl
|};
      (* An assignment to a field that the record does not have is scope
         checked, ignored, and reported with TooManyFields. *)
      accepts (r ^ "x : R\nx = record { n = 1 ; b = true ; c = Set }\n");
      rejects ~options:"{-# OPTIONS -W ignore -WTooManyFields -Werror #-}\n"
        (r ^ "x : R\nx = record { n = 1 ; b = true ; c = 0 }\n")
        "[TooManyFields] The record type R does not have the field c";
      rejects ~options:"{-# OPTIONS -W ignore -WTooManyFields -Werror #-}\n"
        (r ^ "x : R → R\nx y = record y { c = 0 ; d = 0 }\n")
        "[TooManyFields] The record type R does not have the fields c, d but \
         it would have the fields n, b";
      rejects
        (r ^ "x : R\nx = record { n = 1 ; b = true ; c = λ y → z }\n")
        "not in scope: z";
      rejects (r ^ "x : R\nx = record { n = true ; b = true }\n") "!=<";
      rejects "x : ℕ\nx = record { n = 1 }\n" "is not a record type");

  it "should infer and check updates without changing record parameters"
    (fun () ->
      accepts
        {|
record Pair (A : Set) : Set where
  field first second : A

make : ℕ → Pair ℕ
make n = record { first = n ; second = 7 }

edit : Pair ℕ → Pair ℕ
edit old = record (record old {}) { first = Pair.second old }

from-expected : Pair ℕ
from-expected = record (record { first = 1 ; second = 2 }) { second = 3 }

inferred = record (make 3) { first = 5 }

changed : Pair.first inferred ≡ 5
changed = refl

retained : Pair.second inferred ≡ 7
retained = refl

outer-scope : Pair.first (edit (make 4)) ≡ 7
outer-scope = refl

base-literal : Pair.first from-expected ≡ 1
base-literal = refl
|};
      (* An update whose expected type is still a metavariable infers its
         record from the base, as pinned Agda 2.8.0 does. *)
      let through_meta claim =
        {|
record Pair (A : Set) : Set where
  field first second : A

make : ℕ → Pair ℕ
make n = record { first = n ; second = 7 }

id : {A : Set} → A → A
id a = a

claim : |}
        ^ claim ^ "\nclaim = refl\n"
      in
      accepts
        (through_meta "Pair.second (id (record (make 3) { second = 9 })) ≡ 9");
      rejects
        (through_meta "Pair.first (id (record (make 3) { second = 9 })) ≡ 9")
        "!=");
  it "should recheck inherited fields and infer new hidden fields" (fun () ->
      let sized =
        {|
data Size : ℕ → Set where
  here : (n : ℕ) → Size n

record Sized : Set where
  field
    {length} : ℕ
    size : Size length

original : Sized
original = record { size = here 2 }
|}
      in
      accepts
        (sized
       ^ {|
short : Sized
short = record original { size = here 1 }

updated-index : Sized.length short ≡ 1
updated-index = refl
|}
        );
      rejects
        (sized ^ "bad : Sized\nbad = record original { length = 1 }\n")
        "!=<");
  it "should infer a fresh instance for an omitted instance field" (fun () ->
      let box =
        {|
record Box : Set where
  constructor box
  field
    ⦃ hidden ⦄ : ℕ
    value : ℕ

old : Box
old = box ⦃ 2 ⦄ 3
|}
      in
      accepts
        (box
       ^ {|
instance
  chosen : ℕ
  chosen = 1

edit : Box
edit = record old { value = 4 }

inferred-instance : Box.hidden edit ≡ 1
inferred-instance = refl
|}
        );
      rejects
        (box ^ "bad : Box\nbad = record old { value = 4 }\n")
        "No instance of type");
  it "should check omitted irrelevant fields in an update" (fun () ->
      let box field =
        "data Empty : Set where\nrecord Box : Set where\n  field\n    " ^ field
        ^ " : Empty\n    value : ℕ\n"
      in
      let edit fields = "edit : Box → Box\nedit old = record old " ^ fields in
      rejects
        (box ".erased" ^ edit "{ value = 4 }\n")
        "projection of an irrelevant field";
      rejects (box ".{erased}" ^ edit "{ value = 4 }\n") "unsolved metavariable");
  it "should check termination through the base of a record update" (fun () ->
      let box = "record Box : Set where\n  field first second : ℕ\n" in
      accepts
        (box
       ^ {|
loop : ℕ → Box
loop zero = record { first = 1 ; second = 2 }
loop (suc n) = record (loop n) { first = n }

computes : Box.second (loop 2) ≡ 2
computes = refl
|}
        );
      rejects
        (box ^ "loop : Box\nloop = record loop {}\n")
        "termination checking failed");
  it "should require a valid base and distinct unqualified field names"
    (fun () ->
      let box =
        {|
record Box (A : Set) : Set where
  field value : A

old : Box ℕ
old = record { value = 1 }
|}
      in
      rejects
        (box ^ "bad : Box Bool\nbad = record old { value = true }\n")
        "!=<";
      rejects (box ^ "bad : Box ℕ\nbad = record 0 { value = 2 }\n") "!=<";
      rejects (box ^ "bad = record 0 {}\n") "is not a record type";
      let fatal flag = "{-# OPTIONS -W ignore -W" ^ flag ^ " -Werror #-}\n" in
      rejects ~options:(fatal "TooManyFields")
        (box ^ "bad = record old { other = 2 }\n")
        "[TooManyFields] The record type Box does not have the field other";
      rejects ~options:(fatal "DuplicateFields")
        (box ^ "bad = record old { value = 2 ; value = 3 }\n")
        "[DuplicateFields] Duplicate field value in record";
      accepts
        (box
       ^ "bad = record old { value = 2 ; value = 3 ; other = 4 }\n\
          check : Box.value bad ≡ 2\n\
          check = refl\n"));

  it "should infer a qualified record and check its dependent fields" (fun () ->
      accepts
        {|
module Qualified where
  record Result (A : Set) : Set where
    field
      item : A
      proof : item ≡ item
module Alias = Qualified

outside : Qualified.Result ℕ
outside = nested
  where nested = record { item = 3 ; proof = refl }

computed : Alias.Result.item outside ≡ 3
computed = refl
|});
  it "should infer a record against an unknown argument type" (fun () ->
      accepts
        {|
record Item : Set where
  field value : ℕ

ignore : {A : Set} → A → ℕ
ignore _ = 3

computed : ignore (record { value = 4 }) ≡ 3
computed = refl
|});
  it "should keep the parameters captured by a record's enclosing module"
    (fun () ->
      accepts
        {|
module M (A : Set) (a : A) where
  record R : Set where
    field value : A
  chosen : R
  chosen = nested
    where nested = record { value = a }
  computes : R.value chosen ≡ a
  computes = refl
|});
  it "should reject an unresolved choice between qualified record types"
    (fun () ->
      rejects
        {|
module First where
  record R : Set where
    field item : ℕ
module Second where
  record R : Set where
    field item : ℕ

bad = record { item = 3 }
|}
        "ambiguous record expression");
  it "should wait for the type of a record expression its fields leave open"
    (fun () ->
      let records =
        {|
module First where
  record R : Set where
    field item extra : ℕ
module Second where
  record R : Set where
    field item : ℕ
open First
open Second

use : First.R → ℕ
use r = First.R.item r + First.R.extra r
pick : {A : Set} → A → A → A
pick x _ = x
postulate other : First.R
|}
      in
      accepts
        (records
       ^ {|
total : ℕ
total = use helper + use (pick (record { item = 5 ; extra = 6 }) other)
  where
    module M where
      extra = 2
    helper = record { item = 1 ; M }

proof : total ≡ 14
proof = refl
|}
        );
      rejects
        (records ^ "bad : ℕ\nbad = pick (record { item = 1 }) 2\n")
        "is not a record type";
      rejects
        (records
       ^ {|
ignore : {A : Set} → A → ℕ
ignore _ = 0
bad = ignore (record { item = 1 })
|}
        )
        "ambiguous record expression";
      rejects
        (records
       ^ {|
same : {A : Set} (x y : A) → x ≡ y → ℕ
same _ _ _ = 0
bad = same (record { item = 1 ; extra = 1 }) other refl
|}
        )
        "!=<");
  it "should solve a metavariable from projections of projections" (fun () ->
      accepts
        {|
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

record Cat : Set₁ where
  field
    Obj : Set
    Hom : Obj → Obj → Set

Prod : Cat → Cat → Cat
Prod C D = record
  { Obj = Σ (Cat.Obj C) (λ _ → Cat.Obj D)
  ; Hom = λ a b → Σ (Cat.Hom C (fst a) (fst b)) (λ _ → Cat.Hom D (snd a) (snd b))
  }

postulate
  F : Cat → Cat → Set
  assoc : (A B C : Cat) → F (Prod (Prod A B) C) (Prod A (Prod B C))
  C : Cat

assoc′ : F (Prod (Prod C C) C) (Prod C (Prod C C))
assoc′ = assoc _ _ _
|});
  it "should require a visible record type and still check assignments"
    (fun () ->
      let record = {|
record Item : Set where
  field item : ℕ
|} in
      let library =
        ( "Library",
          "module Library where\n\
           open import Agda.Builtin.Nat renaming (Nat to ℕ)\n" ^ record )
      in
      rejects ~modules:[ library ]
        "import Library using ()\nbad = record { item = 3 }\n"
        "no record in scope has the written fields";
      rejects
        (record ^ "bad = record { absent = 3 }\n")
        "no record in scope has the written fields";
      rejects (record ^ "bad = record { item = true }\n") "!=<";
      rejects ~options:"{-# OPTIONS -W ignore -WDuplicateFields -Werror #-}\n"
        (record ^ "bad = record { item = 1 ; item = 2 }\n")
        "[DuplicateFields] Duplicate field item in record");
  it "should reject synthesis through an unsupplied instance parameter"
    (fun () ->
      rejects
        {|
record Item {{index : ℕ}} : Set where
  field proof : index ≡ zero

bad = record { proof = refl }
|}
        "inferring an instance or irrelevant record parameter");
  it "should let a use fix the type of a lambda with clauses" (fun () ->
      (* As [step] in the ring solver's [⊠-cons-hom]: a where definition
         without a signature waits until the parent clause uses it. Pinned
         Agda 2.8.0 accepts the module. *)
      accepts
        {|
app : (ℕ → ℕ) → ℕ → ℕ
app f n = f n

g : ℕ → ℕ
g n = app step n
  where
  step = λ { zero → zero ; (suc m) → m }
|});
  it "should let an enclosing use determine a split after an accumulator"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source ?(element = "Pair") ?(result = "run xs") clause =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
fold : ∀ {A B : Set} → (B → A → B) → B → List A → B
fold f z [] = z
fold f z (x ∷ xs) = fold f (f z x) xs

Pair : Set
Pair = Σ Nat (λ _ → Bool)

compute : List %s → Nat
compute xs = %s
  where run = fold (λ { %s }) zero
|}
          element result clause
      in
      let good = "n (d , _) → d" in
      let reject text = rejects ~bare:true ~options text in
      accepts ~bare:true ~options
        (source good
       ^ {|proof : compute ((suc zero , true) ∷ []) ≡ suc zero
proof = refl
|});
      accepts ~bare:true ~options (source "_ (d , _) → d");
      reject (source "n (d , p) → p") "Bool !=< Nat";
      reject (source "n (zero , _) → n") "incomplete pattern matching";
      reject (source ~element:"Nat" good) "incomplete pattern matching";
      reject (source "n (d , _) → _") "unsolved metavariable";
      reject (source ~result:"zero" good) "cannot match on a value");
  it "should wait for the domain of a mixfix constructor pattern" (fun () ->
      let program body =
        {|
data Other : Set where
  [_] : ℕ → Other
data Wrapped : Set where
  [_] : ℕ → Wrapped
postulate
  D : Set → Set
  d : D ℕ
  map : {A B : Set} → (A → B) → (B → A) → D A → D B
  _$_ : {A : Set} {B : A → Set} → ((x : A) → B x) → ((x : A) → B x)
answer : D Wrapped
answer = map [_] (λ where [ p ] → |}
        ^ body ^ ") $ d\n"
      in
      accepts (program "p");
      rejects (program "Set") "Set₁ !=<");
  it "should refuse to infer the type of pattern syntax and hidden arguments"
    (fun () ->
      (* Checked against an unknown type, the lambda waits for a use that
         never comes. Pinned Agda 2.8.0 reports UnsolvedConstraints. *)
      rejects "f = λ { zero → zero ; (suc n) → n }\n" "unsolved constraint";
      rejects "f = λ ()\n" "a pattern-matching lambda needs an expected type";
      rejects "f = {zero}\n" "a hidden argument is not expected here";
      rejects "f = {{zero}}\n" "a hidden argument is not expected here";
      rejects "f = .zero\n" "this pattern syntax is not an expression";
      rejects "f = ...\n" "this pattern syntax is not an expression");
  it "should require the module that a record expression opens" (fun () ->
      rejects "record R : Set where\n  field x : ℕ\nr : R\nr = record { M }\n"
        "no module M in scope");
  (* Pinned Agda 2.8.0 checks or rejects each of the following modules as
     agx does. *)
  it "should check a projected family after a later argument determines it"
    (fun () ->
      let program family =
        {|
open import Agda.Builtin.Sigma
postulate
  use : {B : ℕ → Set} → (Σ ℕ B → ℕ) → (C : ℕ → Set) → C ≡ B → ℕ
test : ℕ
test = use (λ e → e .snd .fst) |}
        ^ family ^ " refl\n"
      in
      accepts (program "(λ n → Σ ℕ (λ _ → Bool))");
      rejects (program "(λ n → Bool)") "!=<");
  it "should project from the supplied record through an instance opening"
    (fun () ->
      let fields =
        {|
record C (A : Set) : Set where
  field a : A
record R (A : Set) {{c : C A}} : Set where
  field f : A → A
open R {{...}}
record S : Set where
  field f : ℕ → ℕ
open S
|}
      in
      accepts
        (fields
       ^ {|
read : (c : C ℕ) → R ℕ {{c}} → ℕ
read c r = f r 3
named : (c : C ℕ) → R ℕ {{c}} → ℕ
named c r = f {{c = c}} r 3
postfix : (c : C ℕ) → R ℕ {{c}} → ℕ
postfix c r = r .f 3
postulate t : C ℕ
computed : postfix t (record { f = λ n → n }) ≡ 3
computed = refl
|}
        );
      rejects
        (fields
       ^ "bad : (c d : C ℕ) → R ℕ {{c}} → ℕ\nbad c d r = f {ℕ} {{d}} r 3\n")
        "d !=< c";
      rejects
        (fields
       ^ "bad : (c : C ℕ) → R ℕ {{c}} → ℕ\nbad c r = f {{c}} {{r}} r 3\n")
        "[InvalidProjectionParameter]";
      rejects (fields ^ "bad : ℕ\nbad = f 3\n") "not a record type");
  it "should let the record type choose an overloaded postfix projection"
    (fun () ->
      accepts
        {|
record A : Set where
  field π : ℕ
record B : Set where
  field π : Bool
open A
open B

f : A → ℕ
f r = r .π

g : B → Bool
g r = r .π
|});
  it "should wait for a later use to fix an overloaded postfix receiver"
    (fun () ->
      let source =
        {|
{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero)
record Count : Set where
  constructor count
  field key : Nat
record Flag : Set where
  constructor flag
  field key : Bool
open Count using (key)
open Flag using (key)
record NoKey : Set where
  field value : Nat
data Tag : Set where
  pack : Count → Tag
  mark : Flag → Tag
  absent : NoKey → Tag
|}
      in
      accepts ~bare:true
        (source
       ^ {|
data Witness : Tag → Set where
  first : ∀ {x} → x .key ≡ zero → Witness (pack x)
  second : ∀ {x} → x .key ≡ true → Witness (mark x)

first-witness : Witness (pack (count zero))
first-witness = first refl

second-witness : Witness (mark (flag true))
second-witness = second refl
|}
        );
      rejects ~bare:true
        (source
       ^ "data Broken : Set where\n  missing : ∀ {x} → x .key ≡ zero → Broken\n"
        )
        "the type of its principal argument is not yet known";
      let witness tag argument =
        source ^ "data Broken : Tag → Set where\n  missing : ∀ {x} → x .key ≡ "
        ^ argument ^ " → Broken (" ^ tag ^ " x)\n"
      in
      rejects ~bare:true (witness "absent" "zero") "no matching candidate found";
      rejects ~bare:true (witness "pack" "true") "Nat !=< Bool");
  it "should check a lambda only against a function type" (fun () ->
      rejects "f : ℕ\nf = λ x → x\n" "a lambda cannot have the type");
  it "should check sections against the function types they stand for"
    (fun () ->
      accepts
        {|
if_then_else_ : {A : Set} → Bool → A → A → A
if true then x else y = x
if false then x else y = y

f : ℕ → ℕ → ℕ
f = if true then_else_

g : Bool → ℕ
g = if_then 1 else 2

h : ℕ → ℕ
h = _+ 3

k : ℕ → ℕ
k = 2 *_

apply : (ℕ → ℕ → ℕ) → ℕ
apply op = op 1 2

t : h 1 ≡ 4
t = refl

u : apply _*_ ≡ 2
u = refl
|};
      (* A section is no polymorphic function. *)
      rejects {|
g : ({A : Set} → A → A) → ℕ
g h = h 1

t : ℕ
t = g (_+ 0)
|}
        "!=<");
  it "should desugar do statements without a binding to _>>_" (fun () ->
      accepts
        {|
record M (F : Set → Set) : Set₁ where
  field
    _>>=_ : {A B : Set} → F A → (A → F B) → F B
    _>>_ : {A B : Set} → F A → F B → F B
open M {{...}}

record Id (A : Set) : Set where
  constructor box
  field unbox : A

instance
  mId : M Id
  mId = record { _>>=_ = λ x f → f (Id.unbox x) ; _>>_ = λ _ y → y }

prog : Id ℕ
prog = do
  box 1
  x ← box 2
  box x

t : Id.unbox prog ≡ 2
t = refl
|});
  it "should infer do blocks and check them under implicit binders" (fun () ->
      (* A do block that heads an application or an operator is inferred,
         and an implicit binder of the expected type is introduced first.
         Pinned Agda 2.8.0 accepts this module. *)
      accepts
        {|data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A
_>>=_ : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
nothing >>= _ = nothing
just x >>= f = f x
t1 : {A : Set} → Maybe ℕ
t1 = do
  x ← just 1
  just (suc x)
t2 : ℕ
t2 = (do
  let f = suc
  f) 1
t3 : Maybe ℕ
t3 = ((do
  x ← just 1
  just x) >>= λ y → just y)
|})
