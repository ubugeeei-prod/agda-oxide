let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "telescopes" @@ fun it ->
  it "should infer a level before binding a module parameter pattern" (fun () ->
      let source body =
        {|
open import Agda.Primitive
open import Agda.Builtin.Sigma
variable
  a : Level
  A : Set a
  i : A
module M (b : Set) {I : Set i} (u@(x , y) : Σ I (λ _ → I)) where
  id : I → I
  id _ = |}
        ^ body ^ "\n"
      in
      accepts ~bare:true (source "y");
      rejects ~bare:true (source "u") "!=<");
  it "should retain a composite map in an imported module parameter" (fun () ->
      let options = "{-# OPTIONS --lossy-unification #-}\n" in
      let maps =
        {|
module Maps where
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat

infixr 10 _∘_
infix 5 _~_
_∘_ : {A B C : Set} → (B → C) → (A → B) → A → C
(g ∘ f) x = g (f x)
_~_ : {A B : Set} → (A → B) → (A → B) → Set
f ~ g = ∀ x → f x ≡ g x
id : {A : Set} → A → A
id x = x
section : {A B : Set} → (A → B) → Set
section {A} {B} f = Σ (B → A) (λ g → f ∘ g ~ id)
square : {A B C D : Set} → (A → B) → (A → C) → (B → D) → (C → D) → Set
square top left right bottom = bottom ∘ left ~ right ∘ top

module _ {A B X : Set} (f : A → X) (g : B → X) (h : A → B)
         (H : f ~ g ∘ h) (s : section f) where
  postulate tri : section g
|}
      in
      let modules = [ ("Maps", maps) ] in
      let source map =
        Printf.sprintf
          {|
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Maps
T = Σ (Nat → Nat) (λ _ → Nat)
g : T → Nat
g x = fst x zero
h : Nat → T
h x = (λ _ → x) , zero
postulate
  sq : square h id g id
  s : section %s

test : section g
test = tri _ _ _ sq s
|}
          map
      in
      accepts ~bare:true ~modules ~options (source "(id {Nat})");
      rejects ~bare:true ~modules ~options (source "suc") "!=<");
  it "should infer relation indices only from calls inside the fields"
    (fun () ->
      let options = "{-# OPTIONS --lossy-unification #-}\n" in
      let modules observed =
        let relations =
          Printf.sprintf
            {|
module Relations where
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
T = Nat → Nat
value : T → Nat
value x = x zero
module _ (x y : T) where
  Rel : Set
  Rel = Σ (%s) (λ _ → Nat)
  module _ (r : Rel) where
    postulate project : Nat
|}
            observed
        in
        [ ("Relations", relations) ]
      in
      let source args =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Relations
test : (x y : T) → Rel x y → Nat
test x y r = project %s r
|}
          args
      in
      let named = modules "value x ≡ value y" in
      accepts ~bare:true ~modules:named ~options (source "_ _");
      rejects ~bare:true ~modules:named ~options (source "x x") "!=<";
      rejects ~bare:true
        ~modules:(modules "x zero ≡ y zero")
        ~options (source "_ _") "unsolved metavariable");
  it "should retain a named pair predicate below a generalized parameter"
    (fun () ->
      let options = "{-# OPTIONS --cubical --lossy-unification #-}\n" in
      let source predicate =
        {|
open import Agda.Primitive
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path
variable
  ℓ : Level

record Extra (A : Set ℓ) : Set ℓ where
  field
    val : A
    hidden : Nat
P : {A : Set ℓ} → Extra A → A → Set ℓ
P x y = Extra.val x ≡ y
T : {A : Set ℓ} → Extra A → Set ℓ
T {A = A} x = Σ A (λ y → |}
        ^ predicate
        ^ {|)
postulate
  use : {A : Set ℓ} {x : Extra A} → T x → Nat
module _ {A : Set ℓ} (x : Extra A) (e : T x) where
  test : Nat
  test = use e
|}
      in
      let named = source "P x y" in
      accepts ~bare:true ~options named;
      rejects ~bare:true ~options
        (source "Extra.val x ≡ y")
        "unsolved metavariable";
      rejects ~bare:true ~options:"{-# OPTIONS --cubical #-}\n" named
        "unsolved metavariable");
  it "should infer a module parameter type from an earlier erased parameter"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let source quantity last =
        Printf.sprintf
          {|open import Agda.Primitive using (Level)
postulate
  f : {ℓ : Level} {%sA : Set ℓ} {@0 x y : A} → Set
module M (T : Set) where
  U = T
module N {ℓ} {@0 A} {@0 x} {@0 y} = M (f {ℓ} {A} {x} {%s})
|}
          quantity last
      in
      accepts ~bare:true ~options (source "@0 " "y");
      rejects ~bare:true ~options (source "@0 " "A") "Set ℓ !=< A";
      rejects ~bare:true ~options (source "" "y") "VariableIsErased");
  it "should infer one shared level domain for a written hole" (fun () ->
      let options =
        "{-# OPTIONS --safe --level-universe #-}\nmodule test where\n"
      in
      accepts ~bare:true ~options
        {|
module Levels {ℓ k : _} (X : Set ℓ) (Y : Set k) where
  left : X → Y → X
  left x y = x
first : {ℓ k : _} {X : Set ℓ} {Y : Set k} → X → Y → X
first {ℓ} {k} {X} {Y} = Levels.left {ℓ} {k} X Y
|};
      rejects ~bare:true ~options
        {|
module Levels {ℓ X : _} (A : Set ℓ) (x : X) where
  get : X
  get = x
|}
        "Level is not a sort";
      rejects ~bare:true ~options
        {|
bad : {ℓ X : _} (A : Set ℓ) (x : X) → X
bad A x = x
|}
        "Level is not a sort";
      rejects ~bare:true ~options
        {|
module Levels {ℓ : _} where
  Id : Set → Set
  Id A = A
|}
        "unsolved metavariable";
      rejects ~bare:true ~options {|
bad : {ℓ : _} → Set → Set
bad A = A
|}
        "unsolved metavariable");
  it "should keep a hidden parameter label out of local scope" (fun () ->
      let signature = "ident : {A = X : Set} → X → X\n" in
      let use = signature ^ "ident x = x\nv : ℕ\nv = ident " in
      accepts (use ^ "{A = ℕ} 2\n");
      rejects (use ^ "{X = ℕ} 2\n") "unexpected hidden argument";
      rejects
        (signature ^ "ident {X = Y} x = x\n")
        "unexpected hidden argument pattern";
      rejects "ident : {A = X : Set} → A → A\nident x = x\n" "not in scope: A";
      accepts
        {|
module M {A = X : Set} (x : X) where
  get : X
  get = x
ok : M.get {A = ℕ} 3 ≡ 3
ok = refl
|});
  it "should scope nested as-patterns over module parameters and bodies"
    (fun () ->
      let sigma = "open import Agda.Builtin.Sigma using (Σ; _,_; snd)\n" in
      let source =
        sigma
        ^ {|
Pair : Set
Pair = Σ ℕ (λ _ → ℕ)
Triple : Set
Triple = Σ ℕ (λ _ → Pair)
module Parts (whole@(a , tail@(b , c)) : Triple) (eq : tail ≡ snd whole) where
  all : Triple
  all = a , tail
  middle : ℕ
  middle = b
  last : ℕ
  last = c
same : Parts.all (1 , (2 , 3)) refl ≡ (1 , (2 , 3))
same = refl
middle : Parts.middle (1 , (2 , 3)) refl ≡ 2
middle = refl
last : Parts.last (1 , (2 , 3)) refl ≡ 3
last = refl
|}
      in
      accepts source;
      rejects
        (source ^ "bad : Pair\nbad = Parts.tail (1 , (2 , 3)) refl\n")
        "not in scope: Parts.tail";
      rejects
        (sigma
       ^ {|
module Duplicate ((a , tail@(tail , c)) : Σ ℕ (λ _ → Σ ℕ (λ _ → ℕ))) where
  keep : ℕ
  keep = a
|}
        )
        "repeated pattern variable: tail";
      accepts
        (sigma
       ^ {|
Pair : Set
Pair = Σ ℕ (λ _ → ℕ)
module Shadow (tail@(a , tail@(b , c)) : Σ ℕ (λ _ → Pair)) where
  keep : Pair
  keep = tail
same : Shadow.keep (1 , (2 , 3)) ≡ (2 , 3)
same = refl
|}
        );
      rejects
        (sigma
       ^ {|
module Refutable ((a , whole@(suc n)) : Σ ℕ (λ _ → ℕ)) where
  keep : ℕ
  keep = a
|}
        )
        "a pattern binder needs the constructor of a record with eta");
  let levels =
    {|
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
variable
  a b : Level
  A B : Set a
  x y : A
|}
  in
  it "should scope telescope lets over later parameters and the body" (fun () ->
      accepts
        {|
module M (A : Set) (let X : Set; X = A) (x : X) (let y = x) where
  get : X
  get = y
ok : M.get ℕ 3 ≡ 3
ok = refl
|};
      rejects
        {|
module M (A : Set) (let X = A) where
  keep : X → X
  keep x = x
bad : Set
bad = M.X ℕ
|}
        "not in scope: M.X";
      let local source = "module M (let " ^ source ^ ") where\n  y = x\n" in
      rejects (local "x = x") "not in scope: x";
      rejects (local "x : ℕ; x = true") "Bool !=< Nat";
      rejects (local "x : ℕ") "missing definition of x");
  it "should retain lexical parameters and separate a variable's own level"
    (fun () ->
      accepts
        {|
module Owner (X : Set) where
  variable
    Family : X → Set
    selected : (x : X) → Family x

  module Shadow (X : Set) where
    module Evidence (p : selected ≡ selected) where
      result : selected ≡ selected
      result = p

proof :
  Owner.Shadow.Evidence.result ℕ Bool {λ _ → ℕ} {λ _ → 0} refl ≡ refl
proof = refl
|};
      accepts
        {|
open import Agda.Primitive using (Level; lzero)
variable
  a : Level
  Carrier : Set a

module Shared (A : Set a) (x : Carrier) where
  value : Carrier
  value = x

shared : Shared.value {lzero} {lzero} {ℕ} ℕ 0 ≡ 0
shared = refl
|};
      rejects
        (levels
       ^ "module M (X : Set a) (x : A) where\n  bad : Set a\n  bad = A\n")
        "!=<");
  it "should bind renamed telescope variables by their first local spelling"
    (fun () ->
      let modules =
        [
          ( "Vars",
            "module Vars where\n\
             open import Agda.Primitive\n\
             variable\n\
            \  ℓ r : Level\n\
            \  A : Set ℓ\n" );
        ]
      in
      let header =
        "open import Agda.Primitive\n\
         open import Vars renaming (ℓ to a; r to b; A to T)\n"
      in
      let module_ =
        header ^ "module M (F : Set a → Set b) where\n  level : Level\n"
      in
      let result = module_ ^ "  level = a\n" in
      accepts ~modules
        (result
       ^ {|
  record R : Set (lsuc a ⊔ b) where
    field carrier : ∀ {A} → F A
go : Level
go = M.level {a = lzero} {b = lzero} (λ X → X)
|}
        );
      rejects ~modules (module_ ^ "  level = ℓ\n") "not in scope: ℓ";
      rejects ~modules
        (result ^ "go : Level\ngo = M.level {ℓ = lzero} {r = lzero} (λ X → X)\n")
        "unexpected hidden argument";
      accepts ~modules
        (header
       ^ {|
module Different (X : Set a) (x : T) where
  value : T
  value = x
check : Level
check = Different.value {lsuc lzero} {lzero} {Level} Set lzero
record Carrier : Set (lsuc a) where
  field Type : Set a
spec : Set₁
spec = Carrier {a = lzero}
|}
        );
      rejects ~modules
        (header
       ^ "module M (X : Set a) (x : T) where\n  bad : Set a\n  bad = T\n")
        "!=<");
  it "should search for dependent instances after generalizing a telescope"
    (fun () ->
      let prefix =
        {|
open import Agda.Primitive using (Level)
variable
  ℓ : Level
  A : Set ℓ

record Semigroup {ℓ} (A : Set ℓ) : Set ℓ where
  field combine : A → A → A

record Monoid {ℓ} (A : Set ℓ) ⦃ _ : Semigroup A ⦄ : Set ℓ where
  field unit : A

instance
  natSemigroup : Semigroup ℕ
  natSemigroup = record { combine = λ x y → x }
|}
      in
      let body = {|
  unit : A
  unit = Monoid.unit monoid
|} in
      accepts
        (prefix ^ "module _ ⦃ _ : Semigroup A ⦄ ⦃ monoid : Monoid A ⦄ where\n"
       ^ body
       ^ {|
use : Bool
use = unit {A = Bool} ⦃ record { combine = λ x y → x } ⦄ ⦃ record { unit = true } ⦄
|}
        );
      rejects
        (prefix ^ "module _ ⦃ monoid : Monoid A ⦄ where\n" ^ body)
        "No instance of type Semigroup";
      rejects
        (prefix ^ "module _ ⦃ s t : Semigroup A ⦄ ⦃ monoid : Monoid A ⦄ where\n"
       ^ body)
        "Failed to solve the following constraints");
  it "should ensure that module parameters are generalized" (fun () ->
      let variables =
        "open import Agda.Primitive using (Level)\n\
         variable\n\
        \  a : Level\n\
        \  A : Set a\n"
      in
      (* The variables a parameter's type mentions become hidden parameters of
     the module, and of everything in it. *)
      accepts
        (variables
       ^ {|
module _ (f : A → A) where
  twice : A → A
  twice x = f (f x)
  thrice : A → A
  thrice x = f (twice x)
t : twice suc 0 ≡ 2
t = refl
module Named (x : A) where
  self : A
  self = x
u : Named.self 3 ≡ 3
u = refl
v : Named.self {A = ℕ} 4 ≡ 4
v = refl
|}
        );
      (* The variables stand before every written parameter, in the order they
     are first used. *)
      accepts
        (variables
       ^ {|
open import Agda.Primitive using (_⊔_; lzero)
variable
  b : Level
data P (A : Set a) (B : Set b) : Set (a ⊔ b) where
  mk : A → B → P A B
t : Set
t = P {lzero} {lzero} ℕ Bool
u : P ℕ Bool
u = mk {lzero} {lzero} {ℕ} {Bool} 1 true
module M (A : Set a) (B : Set b) where
  first : A → B → A
  first x y = x
v : M.first {lzero} {lzero} ℕ Bool 1 true ≡ 1
v = refl
record R (A : Set a) (B : Set b) : Set (a ⊔ b) where
  constructor both
  field
    x : A
    y : B
w : R {lzero} {lzero} ℕ Bool
w = both 1 true
|}
        );
      rejects
        (variables
       ^ {|
open import Agda.Primitive using (_⊔_; lzero)
variable
  b : Level
module M (A : Set a) (B : Set b) where
  first : A → B → A
  first x y = x
v : ℕ
v = M.first {lzero} ℕ {lzero} Bool 1 true
|}
        )
        "unexpected hidden argument";
      (* A name that an earlier parameter binds is that parameter. *)
      accepts
        (variables
       ^ {|
data Q (A : Set) (x : A) : Set where
  q : Q A x
s : Q ℕ 3
s = q
|}
        );
      (* Inside the module the variable is that parameter, not a new one. *)
      rejects
        (variables
       ^ {|
module _ (x : A) where
  other : A → ℕ
  other y = 0
bad : other 1 true ≡ 0
bad = refl
|}
        )
        "!=<";
      (* The same holds for the parameters of a datatype or a record: the
     variables come first, hidden, and the written names keep their places. *)
      accepts
        (variables
       ^ {|
data Box (x : A) : Set where
  box : Box x
b : Box 3
b = box
record Wrap (A : Set a) : Set a where
  constructor wrap
  field
    unwrap : A
open Wrap
w : unwrap (wrap 5) ≡ 5
w = refl
data Later (A : Set a) : Set a
data Later A where
  now : A → Later A
l : Later ℕ
l = now 1
|}
        ));
  it "should ensure that a parameter without a type may get it from the body"
    (fun () ->
      accepts
        {|
module _ {A : Set} {e} (f : A → A) where
  g : e ≡ f e → A
  g _ = e
t : ℕ
t = g {e = 3} (λ x → x) refl
|};
      (* What neither the telescope nor the body says is still unknown when the
     module ends. *)
      rejects
        "module _ {A : Set} {e} (f : A → A) where\n  g : A → A\n  g x = f x\n"
        "unsolved metavariable");
  it "should ensure that a telescope gives each variable its own levels"
    (fun () ->
      (* The parameters of a module are generalized before they are elaborated,
     so the variables their types mention are shared, except levels. *)
      accepts
        (levels
       ^ {|
module M (f : A → B) where
  apply : A → B
  apply z = f z
t : (Set → ℕ) → Set → ℕ
t = M.apply
u : (Set → ℕ) → Set → ℕ
u = M.apply {lsuc lzero} {Set} {lzero} {ℕ}
|}
        ));
  it "should abstract variables captured by opened submodules" (fun () ->
      let signature =
        {|
record Based : Set₁ where
  field
    Carrier : Set
    elem : Carrier
record Wrapped (base : Based) : Set where
  field
    index : ℕ
  module Elem where
    open Based base public
variable source target : Based
|}
      in
      accepts
        (signature
       ^ {|
keep : (r : Wrapped source) (open Wrapped r) →
       ℕ → Elem.elem ≡ Elem.elem → Based.elem source ≡ Based.elem source
keep r n proof = proof
nat : Based
nat = record { Carrier = ℕ ; elem = 0 }
wrapped : Wrapped nat
wrapped = record { index = 0 }
result : keep wrapped 0 refl ≡ refl
result = refl
|}
        );
      rejects
        (signature
       ^ {|
keep : (r : Wrapped source) (open Wrapped r) →
       ℕ → Elem.elem ≡ Elem.elem → Based.elem target ≡ Based.elem target
keep r n proof = proof
|}
        )
        "!=");
  it "should name a nested generalized parameter after its owner" (fun () ->
      let relation =
        {|
postulate
  Vec : ℕ → Set
  Rel : ∀ {n} → Vec n → Set → Set
variable
  n : ℕ
  xs : Vec n
|}
      in
      accepts
        (relation
       ^ {|
module M {A} (r : Rel xs A) where
  f : n ≡ n → n ≡ n
  f {n = n} proof = proof
postulate
  one : Vec 1
  r : Rel one ℕ
other : 5 ≡ 5
other = M.f r {n = 5} refl
|}
        );
      rejects
        (relation
       ^ {|
module M {A} (r : Rel xs A) (ys : Vec n) where
  f : n ≡ n → n ≡ n
  f {n = n} proof = proof
|}
        )
        "unexpected hidden argument pattern");
  it "should generalize what the type of a parameter leaves open" (fun () ->
      let source =
        {|
postulate
  Vec : ℕ → Set
  Even : ∀ {n} → Vec n → Set
  Rel : ∀ {n} {xs : Vec n} → Even xs → Set → Set
variable
  even : Even _
module M {A} (r : Rel even A) where
  f : A → A
  f x = x
postulate
  xs : Vec 1
  ys : Even xs
  r : Rel ys ℕ
|}
      in
      accepts (source ^ {|
applied : M.f r 3 ≡ 3
applied = refl
|});
      rejects (source ^ {|
applied : M.f r 3 ≡ 4
applied = refl
|}) "!=")
