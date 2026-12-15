let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should read solved instance projections in a generalized result"
    (fun () ->
      let source instances value target =
        {|module test where
data N : Set where z : N
data T (n : N) : Set where t : T n
record Class (k : N) : Set where
  field method : T k → T k
open Class {{...}} using (method)
|}
        ^ instances
        ^ {|variable n : N
data P : ∀ {k} → T k → Set where
  mk : {x : T n} (let y = |}
        ^ value ^ ") → " ^ target ^ "\n"
      in
      let one = "instance\n  c : ∀ {k} → Class k\n  c .method x = x\n" in
      let two = one ^ "  d : ∀ {k} → Class k\n  d .method x = t\n" in
      accepts ~bare:true
        (source one "method x" "P y"
        ^ "verify : ∀ {n} {x : T n} → P x\nverify = mk\n");
      accepts ~bare:true (source one "method x" "P (method y)");
      rejects ~bare:true (source "" "method x" "P y") "No instance";
      rejects ~bare:true (source two "method x" "P y") "unsolved metavariable";
      rejects ~bare:true (source one "method z" "P y") "N !=< T";
      rejects ~bare:true
        (source one "method {missing = n} x" "P y")
        "unexpected hidden argument";
      rejects ~bare:true
        (source one "method x" "P {z} y")
        "cannot be fixed to a data constructor");
  it "should bind generalized parameters explicitly in a separate definition"
    (fun () ->
      let source =
        {|module test where
data N : Set where z : N
data C (n : N) : Set where c : C n
variable n : N
|}
      in
      let data = source ^ "data D (x : C n) : Set\ndata D " in
      let record = source ^ "record D (x : C n) : Set\nrecord D " in
      let body = " x where\n  mk : C m → D {m} x\n" in
      accepts ~bare:true (data ^ "{m}" ^ body);
      accepts ~bare:true (data ^ "{n = m}" ^ body);
      accepts ~bare:true (data ^ "x where\n  mk : D x\n");
      accepts ~bare:true (record ^ "{m} x where\n  field val : C m\n");
      accepts ~bare:true
        (source ^ "data D (x : C n) : Set where\n  mk : C n → D {n} x\n");
      accepts ~bare:true (data ^ "{m} x where\n  mk : C n → D {m} x\n");
      rejects ~bare:true (data ^ "{other = m}" ^ body) "NoParameterOfName";
      rejects ~bare:true
        (record ^ "{n = m} x where\n  field val : C m\n")
        "a record parameter cannot have a named pattern";
      List.iter
        (fun header ->
          rejects ~bare:true
            (data ^ header ^ "x where\n  mk : C n → D {n} x\n")
            "a generalized constructor variable cannot be identified")
        [ ""; "{m} " ]);
  it "should solve shared indices before generalizing datatype parameters"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source binder =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
data C (k n : Nat) : Set where
  here : C k n
data W {k : Nat} (n : Nat) (c : C k n) : Set where
  wrap : W n c
variable
  n : Nat
  c : C _ _
data View |}
        ^ binder ^ "(w : W n c) : Set where\n  reveal : View w\n"
      in
      let example c =
        source "" ^ "f : View {n = zero} (wrap {k = suc zero} {c = " ^ c
        ^ "})\nf = reveal\n"
      in
      accepts ~bare:true ~options (example "here");
      rejects ~bare:true ~options (example "here {n = suc zero}") "1 !=< 0";
      rejects ~bare:true ~options (source "{n : Nat} ") "unsolved constraint");
  it "should require constructors to determine open index domains" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let header =
        {|
open import Agda.Builtin.Nat using (Nat; suc)
data T (n : Nat) : Set where
  t : T n
data Identity {n : Nat} (x : T n) : Set where
  rid : Identity x
data View {n : Nat} (x : T n) : ∀ y → Identity y → Set where
|}
      in
      let intro = header ^ "  intro : View x x rid\n" in
      accepts ~bare:true ~options intro;
      rejects ~bare:true ~options header "unsolved metavariable";
      rejects ~bare:true ~options
        (intro ^ "  other : View x (t {suc n}) rid\n")
        "suc n !=< n");
  it "should ensure that parameters and indices are distinguished" (fun () ->
      accepts
        {|
data Vec (A : Set) : ℕ → Set where
  [] : Vec A zero
  _∷ᵛ_ : ∀ {n} → A → Vec A n → Vec A (suc n)
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n
two : suc zero ≤ suc (suc zero)
two = s≤s z≤n
|};
      rejects {|
data Vec (A : Set) : ℕ → Set where
  [] : Vec ℕ zero
|}
        "declared parameters");
  it "should infer constructor fields from omitted datatype parameters"
    (fun () ->
      accepts
        {|
module _ {A : Set} (equal : A → A → Set) where
  data Related (x y : A) : Set where
    proof : equal x y → Related x y

  data IsEquality {x y} : Related x y → Set where
    exact : ∀ evidence → IsEquality (proof evidence)

  recover : {x y : A} {r : Related x y} → IsEquality r → equal x y
  recover (exact evidence) = evidence
|});
  it
    "should fix the implicit fields of a record parameter before generalization"
    (fun () ->
      let source parameter =
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
data N : Set where z : N
record R : Set where
  field
    a b : N
data W (i j : N) : Set where
data S (i : N) : Set where
data T (c : R) : N → Set where
  unit : ∀ {n} → S (R.a c) → T c n
  wk : ∀ {m n} → W n m → T c m → T c n
variable
  d : R
  l : T _ _
  ρ : W _ _
  s : S _
data Good {c n} : T c n → Set where
  item : Good (unit s)
  weaken : Good l → Good |}
        ^ parameter ^ " (wk ρ l)\n"
      in
      accepts ~bare:true (source "");
      accepts ~bare:true (source "{c}");
      rejects ~bare:true (source "{d}") "applied to the declared parameters");
  it "should infer generalized witnesses from omitted result parameters"
    (fun () ->
      let source target =
        {|
data Bool : Set where
  yes no : Bool
T : Bool → Set
T yes = Bool
T no = Bool → Bool
record Variant : Set where
  no-eta-equality
  field allowed : Bool
data Mode (v : Variant) : Set where
  zero : {{ok : T (Variant.allowed v)}} → Mode v
  one : Mode v
variable
  {{p q}} : T _
  u : Variant
data Rel {v w : Variant} : Mode v → Mode w → Set where
  both : Rel |}
        ^ target ^ "\n"
      in
      let arguments = "(zero {{p}}) (zero {{q}})" in
      accepts ~bare:true
        (source arguments
       ^ {|
pair : (v w : Variant) (x : T (Variant.allowed v)) (y : T (Variant.allowed w)) →
       Rel {v} {w} (zero {{x}}) (zero {{y}})
pair v w x y = both {{x}} {{y}}
|}
        );
      rejects ~bare:true (source "(zero {{p}}) (zero {{p}})") "!=<";
      rejects ~bare:true
        (source ("{u} {w} " ^ arguments))
        "applied to the declared parameters");
  it "should infer a projected family under a datatype during composition"
    (fun () ->
      let source second =
        {|
data B : Set where
  z o : B
record R : Set₁ where
  no-eta-equality
  field F : B → B → Set
data Wrap (A : Set) : Set where
  box : A → Wrap A
postulate
  Rel : B → B → Set
  step : (r t : R) → {x y s : B} → Rel x y → Wrap (R.F t s y) → Wrap (R.F r s x)
  compose : {x z : B} {P Q S : B → Set} →
    (∀ {i j} → Rel i j → S j → Q i) →
    (∀ {i j} → Rel i j → Q j → P i) →
    Rel x z → S z → P x
test : (a b c : R) → {x z s : B} → Rel x z → Wrap (R.F c s z) → Wrap (R.F a s x)
test a b c = compose (step b c) (step a |}
        ^ second ^ ")\n"
      in
      accepts ~bare:true (source "b");
      rejects ~bare:true (source "c") "!=<";
      rejects ~bare:true (source "b {s = z}") "!=<");
  it "should infer a field from a weakened constructor result parameter"
    (fun () ->
      let source binders parameter =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; suc; zero)
record C : Set where
  field index : Nat
data G : Nat → Set where
  grade : ∀ {n} → G n
data T (c : C) (n : Nat) : Set where
  node : (r p q : G (C.index c)) → T c n → T c n
variable
  r q : G _
data Good {c : C} {n : Nat} : T c n → Set where
  good : %s → Good %s (node r p q t)
|}
          binders parameter
      in
      accepts ~bare:true (source "∀ p t" "");
      accepts ~bare:true (source "G zero → ∀ p t" "");
      rejects ~bare:true (source "∀ (p : G zero) t" "") "!=<";
      rejects ~bare:true
        (source "∀ p t" "{n = suc n}")
        "applied to the declared parameters");
  it "should type an untyped parameter from the constructors" (fun () ->
      (* As [i] in [Codata.Sized.Conat.Bisimilarity._⊢_≈_]. *)
      let positive = "data P : ℕ → Set where\n  p : P zero\n" in
      accepts (positive ^ "data D i : Set where\n  c : P i → D i\n");
      accepts
        (positive
       ^ "data D i : ℕ → Set where\n  c : D i zero\n  d : P i → D i 1\n");
      accepts (positive ^ "data D i : Set\ndata D i where\n  c : P i → D i\n");
      rejects "data D i : Set where\n  c : D i\n" "unsolved metavariable");
  it "should use a later constructor to infer index and field universes"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let header =
        {|
open import Agda.Primitive using (Level; _⊔_)
module _ {a p : Level} where
  data Fix (A : Set a) : Set where
  data D {A} (P : A → Set p) : A → Set (a ⊔ p)|}
      in
      let first = " where\n    first : (x : A) → P x → D P x\n" in
      let second = "    second : (x : A) → Fix A → D P x\n" in
      accepts ~options (header ^ first ^ second);
      accepts ~options (header ^ "\n  data D {A} P" ^ first ^ second);
      rejects ~options (header ^ first) "unsolved metavariable");
  it "should reject large indices and fields after inferring a parameter"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let header = "data Fix (A : Set₁) : Set where\ndata D {A} (x : A) : " in
      let indexed = header ^ "A → Set" in
      let witness = " where\n  witness : Fix A → D x x\n" in
      let mismatch = "without K, the index A of sort Set₁ does not fit" in
      accepts ~options:"{-# OPTIONS --safe --with-K #-}\n" (indexed ^ witness);
      rejects ~options (indexed ^ witness) mismatch;
      rejects ~options (indexed ^ "\ndata D {A} x" ^ witness) mismatch;
      rejects ~options
        (header ^ "Set where\n  first : A → D x\n  witness : Fix A → D x\n")
        "this constructor does not fit";
      rejects ~options
        (indexed ^ "\nrecord D {A} x where\n  field witness : Fix A\n")
        "a datatype cannot be defined as a record";
      rejects ~options "record R : Set\ndata R where\n  c : R\n"
        "a record cannot be defined as a datatype");
  it "should infer a shared parameter annotation from the constructors"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let fields =
        {|
data Number : ℕ → Set where
  present : Number zero
data Flag : Bool → Set where
  on : Flag true
|}
      in
      let pair header body =
        fields ^ "data Pair " ^ header ^ " : Set where\n" ^ body
      in
      accepts ~options
        (pair "(x y : _)"
           "  pair : Number x → Pair x y\n\n\
            element : Pair 0 1\n\
            element = pair present\n");
      accepts ~options (pair "(x y : (_))" "  pair : Number x → Pair x y\n");
      accepts ~options
        (fields
       ^ "data Pair (x y : _) : Set\n\
          data Pair x y where\n\
         \  pair : Number x → Pair x y\n");
      accepts ~options
        (pair "(x : _) (y : _)" "  pair : Number x → Flag y → Pair x y\n");
      rejects ~options
        (pair "(x y : _)"
           "  first : Number x → Pair x y\n  second : Flag y → Pair x y\n")
        "Nat !=< Bool";
      rejects ~options
        (pair "(x y : _)" "  pair : Number x → Pair y x\n")
        "declared parameters";
      rejects ~options
        (pair "(x y : ?)" "  pair : Number x → Pair x y\n")
        "unsolved goal");
  it "should require parameter holes to be solved before later declarations"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let header = "data Unknown (x : _) : Set where\n" in
      rejects ~options header "unsolved metavariable";
      rejects ~options
        (header ^ "  item : Unknown x\nuse : Unknown zero\nuse = item\n")
        "unsolved metavariable";
      rejects ~options
        (header ^ "  item : (A : Set) → x ≡ zero → Unknown x\n")
        "does not fit in the universe");
  it "should take a constructor's module parameters from the context" (fun () ->
      (* Agda's getDefFreeVars: where the module that declared the datatype
         is open, its parameters are applied already, so written hidden
         arguments start at the datatype's own. Pinned Agda 2.8.0 accepts
         each use. *)
      accepts
        {|
module M (A : Set) where
  data D (n : ℕ) : Set where
    c : A → D n
  inside : A → D 2
  inside a = c {2} a

outside : M.D ℕ 3
outside = M.c {ℕ} {3} 0

module _ (A : Set) where
  data E (n : ℕ) : Set where
    e : A → E n
  module Inner (B : Set) where
    deep : A → E 5
    deep a = e {5} a

module _ (B : Set) where
  sibling : E ℕ 6
  sibling = e {ℕ} {6} 1

module N (A : Set) where
  record V (n : ℕ) : Set where
    constructor mkV
    field v : A
  made : A → V 1
  made a = mkV {1} a

imported : List ℕ
imported = [] {_} {ℕ}
|};
      rejects
        {|
module M (A : Set) where
  data D (n : ℕ) : Set where
    c : A → D n
  inside : A → D 2
  inside a = c {A} {2} a
|}
        "!=<");
  it "should fix the parameters that a module application gives a constructor"
    (fun () ->
      (* Agda's [copyDef] copies a constructor with the arguments of its
         module application. Pinned Agda 2.8.0 accepts the first module
         and rejects each of the others as noted. *)
      let family =
        {|
module M (n : ℕ) where
  data T : Set where
    mk : T
  module N (m : ℕ) where
    data U : Set where
      mu : U
  data V : ℕ → Set where
    mv : V n
|}
      in
      accepts
        (family
       ^ {|
module A = M 4

a : M.T 4
a = A.mk

b : M.T 4 → ℕ
b A.mk = 0

module W where
  open M 1 using (mk)
  w : M.T 1
  w = mk

module P (k : ℕ) where
  open M k public using (mk)

p : M.T 7 → ℕ
p P.mk = 0

module Q = M 3

q : M.N.U 3 5
q = Q.N.mu

v : M.V 2 2
v = M.mv {2}

open M 6 using (mv)

six : M.V 6 6
six = mv
|}
        );
      (* [UnequalTerms] *)
      rejects (family ^ "open M 1 using (mk)\n\nu : M.T 3\nu = mk\n") "1 !=< 3";
      rejects
        (family ^ "module A = M 4\n\nu : M.T 3 → ℕ\nu A.mk = 0\n")
        "4 !=< 3";
      rejects
        (family ^ "module Q = M 3\n\nq : M.N.U 4 5\nq = Q.N.mu\n")
        "3 !=< 4";
      (* [CantResolveOverloadedConstructorsTargetingSameDatatype] *)
      rejects
        (family
       ^ "open M 1 using (mk)\nopen M 2 using (mk)\n\nu : M.T 1\nu = mk\n")
        "cannot resolve overloaded constructors targeting the same datatype");
  it
    "should fix the parameters of a constructor that a submodule passes on \
     from around it" (fun () ->
      (* Agda's [applySection] copies [mk], re-exported by [P.M], with the
         arguments for the parameters of [P], the innermost module open
         where both [T] was declared and [P.M] ends. Pinned Agda 2.8.0
         accepts the first module and rejects each of the others with
         [UnequalTerms]. *)
      let family =
        {|
module P (n : ℕ) where
  data T : Set where
    mk : T
  module D where
    data U : Set where
      mu : U
  module M (m : ℕ) where
    open T public
    open D.U public
    k : ℕ
    k = m

module _ (n : ℕ) where
  data S : Set where
    ms : S

module _ (k : ℕ) where
  module N (m : ℕ) where
    open S public
    j : ℕ
    j = m
|}
      in
      accepts
        (family
       ^ {|
module A = P.M 1 5

a : P.T 1
a = A.mk

b : P.T 1 → ℕ
b A.mk = 0

c : P.D.U 1
c = A.mu

open P.M 2 7 using (mk)

d : P.T 2
d = mk

module B = N 3 4

s : S 9
s = B.ms
|}
        );
      rejects (family ^ "module A = P.M 1 5\n\nu : P.T 3\nu = A.mk\n") "1 !=< 3";
      rejects
        (family ^ "module A = P.M 4 5\n\nu : P.T 3 → ℕ\nu A.mk = 0\n")
        "4 !=< 3";
      rejects
        (family ^ "open P.M 1 5 using (mu)\n\nu : P.D.U 3\nu = mu\n")
        "1 !=< 3");
  it
    "should name the parameters of a constructor copy after the module that \
     holds it" (fun () ->
      (* As stdlib's [[] {S = U}]: the copies of [nil] and [cons] take the
         parameter [S] of [Uniq], not [A] of [Core]. In a pattern, Agda's
         [checkParameters] compares nothing while the copy of the datatype
         still takes parameters, so [S] is not asked for. Pinned Agda 2.8.0
         accepts the first module and rejects the second with
         [WrongNamedArgument]. *)
      let family =
        {|
module Core (A : Set) where
  data AP : List A → Set where
    nil : AP []
    cons : ∀ {x xs} → AP xs → AP (x ∷ xs)

record St : Set₁ where
  field
    Carrier : Set

module Uniq (S : St) where
  open Core (St.Carrier S) public renaming (AP to Unique)

open Uniq
|}
      in
      accepts
        (family
       ^ {|
size : ∀ (U : St) {xs} → Unique U xs → ℕ
size U nil = 0
size U (cons rest) = suc (size U rest)

empty : (U : St) → Unique U []
empty U = nil {S = U}

first : (U : St) → Unique U []
first U = nil {U}
|}
        );
      rejects
        (family
       ^ "empty : (U : St) → Unique U []\nempty U = nil {A = St.Carrier U}\n")
        "is not a function type")
