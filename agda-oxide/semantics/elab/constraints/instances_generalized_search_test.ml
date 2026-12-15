let accepts, prelude, rejects = Source_cases.(accepts, prelude, rejects)
let classes = Instances_class_sources_test.classes

let register it =
  it "should retry a level join once the carrier determines both levels"
    (fun () ->
      let source instances =
        {|
open import Agda.Primitive using (Level; lsuc; _⊔_)
data Empty {a : Level} : Set a where
record Wild (a b : Level) : Set (lsuc (a ⊔ b)) where
  field carrier : Set a
record Obj {a b} (A : Set a) (B : Set b) : Set (a ⊔ lsuc b) where
  field get : A → B
open Obj ⦃ ... ⦄ using (get)
instance
|}
        ^ instances
        ^ {|variable
  a b : Level
use : (P : Wild a b) → get P → get P
use P x = x
|}
      in
      let separate =
        {|  inst : ∀ {a b} → Obj (Wild a b) (Set a)
  get ⦃ inst ⦄ = Wild.carrier
|}
      in
      accepts (source separate);
      rejects
        (source
           {|  inst : ∀ {a} → Obj (Wild a a) (Set a)
  get ⦃ inst ⦄ = Wild.carrier
|})
        "No instance";
      rejects
        (source
           (separate
          ^ {|  other : ∀ {a b} → Obj (Wild a b) (Set a)
  get ⦃ other ⦄ _ = Empty
|}
           ))
        "candidates inst, other");
  it "should settle a constructor and its premise with a bound carrier"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source =
        {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero)

data More (A : Set) : Set where
  _∷_ : A → List A → More A

record Measure (A : Set) : Set where
  field size : A → Nat
open Measure ⦃...⦄ using (size)

listMeasure : {A : Set} → ⦃ _ : Measure A ⦄ → Measure (List A)
listMeasure .Measure.size [] = zero
listMeasure .Measure.size (x ∷ xs) = size x

equalSize : {A B : Set} → ⦃ _ : Measure A ⦄ → ⦃ _ : Measure B ⦄ → A → B → Set
equalSize x y = size x ≡ size y

|}
      in
      let list = "instance _ = listMeasure\n" in
      let more =
        {|
instance
  moreMeasure : {A : Set} → Measure (More A)
  moreMeasure .Measure.size _ = zero
|}
      in
      let example binder =
        "\nconsSize : " ^ binder
        ^ {|⦃ _ : Measure A ⦄ → (x : A) → (xs : List A) →
  equalSize x (x ∷ xs)
consSize x xs = refl
|}
      in
      let generalized = "\nvariable A : Set\n" ^ example "" in
      accepts ~bare:true ~options (source ^ list ^ example "{A : Set} → ");
      accepts ~bare:true ~options (source ^ list ^ generalized);
      rejects ~bare:true ~options (source ^ generalized) "No instance";
      rejects ~bare:true ~options
        (source ^ list ^ more ^ generalized)
        "Resolve instance argument");
  it "should search families blocked on a bound or generalized projection"
    (fun () ->
      let family =
        {|
data Bool : Set where
  yes no : Bool
T : Bool → Set
T yes = Bool
T no = Bool → Bool
record Variant : Set where
  no-eta-equality
  field allowed : Bool
read : (v : Variant) → {{p : T (Variant.allowed v)}} → T (Variant.allowed v)
read v {{p}} = p
variable
  v w : Variant
data Eq {A : Set} (x : A) : A → Set where
  refl : Eq x x
|}
      in
      accepts ~bare:true
        (family
       ^ {|
opaque
  use : {{p : T (Variant.allowed v)}} → Eq (read v) p
  use = refl
|}
        );
      rejects ~bare:true
        (family
       ^ {|
opaque
  use : {{p : T (Variant.allowed w)}} → Eq (read v) (read v)
  use = refl
|}
        )
        "No instance of type T";
      rejects ~bare:true
        (family
       ^ {|
use : {{p q : T (Variant.allowed v)}} → Eq (read v) (read v)
use = refl
|}
        )
        "Resolve instance argument";
      let local =
        family
        ^ {|
get : (v : Variant) → T (Variant.allowed v) → T (Variant.allowed v)
get v p = read v
  where instance
    ok : T (Variant.allowed v)
    ok = p
|}
      in
      accepts ~bare:true local;
      rejects ~bare:true
        (local
       ^ {|
outside : (v : Variant) → T (Variant.allowed v)
outside v = read v
|}
        )
        "No instance of type T");
  it "should search for a waiting instance once generalized variables are bound"
    (fun () ->
      let group =
        {|
record IsGroup (G : Set) : Set where
  field _∙_ : G → G → G
open IsGroup {{...}}

record Group : Set₁ where
  field
    G : Set
    {{IsG}} : IsGroup G
open Group using () renaming (G to [_])

variable
  G : Group

postulate
  idem : (x : [ G ]) → (x ∙ x) ≡ x

ℕ-group : Group
ℕ-group = record { G = ℕ ; IsG = record { _∙_ = λ m n → m } }
|}
      in
      (* The instance is the field of the bound [G], as Agda's Issue3358
         finds it, so it computes once [G] is given. *)
      accepts (group ^ "use : (n : ℕ) → n ≡ n\nuse n = idem {G = ℕ-group} n\n");
      rejects
        (group ^ "use : (n : ℕ) → n ≡ n\nuse n = idem {G = ℕ-group} (suc n)\n")
        "!=<";
      (* No candidate serves a bound variable's class. *)
      rejects
        {|
record Eq (A : Set) : Set where
  field _==_ : A → A → Bool
open Eq {{...}}

variable
  A : Set

same : (x : A) → (x == x) ≡ true → Bool
same x _ = true
|}
        "No instance of type Eq A was found");
  let defaults =
    {|
record Default (A : Set) : Set where
  field value : A

get : {A : Set} → {{d : Default A}} → A
get {{d}} = Default.value d
|}
  in
  it "should use a generalized instance only after binding its signature"
    (fun () ->
      rejects
        (defaults
       ^ {|
variable
  A : Set
  {{d}} : Default A
agrees : Default.value d ≡ get
agrees = refl
|}
        )
        "No instance of type Default";
      rejects
        (defaults
       ^ {|
variable
  A : Set
  .{{d}} : Default A
postulate observe : {A : Set} → .(Default A) → A
postulate law : observe d ≡ get
|}
        )
        "No instance of type Default";
      accepts
        (defaults
       ^ {|
variable {{d}} : Default ℕ
inside : Default.value d ≡ Default.value d → ℕ
inside {{d}} _ = get
law : inside {{record { value = 4 }}} refl ≡ 4
law = refl
|}
        ));
  let package =
    defaults
    ^ {|
record Package : Set₁ where
  field
    A : Set
    {{d}} : Default A
|}
  in
  it "should reach a nested generalized instance only through eta records"
    (fun () ->
      let nested option =
        package ^ "record Outer : Set₁ where\n" ^ option
        ^ {|  field inner : Package

variable o : Outer
nestedLaw : Default.value (Package.d (Outer.inner o)) ≡ get
nestedLaw = refl
|}
      in
      accepts (nested "");
      rejects (nested "  no-eta-equality\n") "No instance of type Default");
  it "should search a generalized instance field under module parameters"
    (fun () ->
      let source =
        package
        ^ {|

module M (k : ℕ) where
  variable p : Package
  agrees : Default.value (Package.d p) ≡ get
  agrees = refl

law : (k : ℕ) → k ≡ k
law k = M.agrees k {record { A = ℕ ; d = record { value = k } }}
|}
      in
      accepts source;
      rejects
        (source ^ "outside : ℕ\noutside = get\n")
        "No instance of type Default");
  let class_ =
    "record C (A : Set) : Set where\n  field c : A\nopen C {{...}}\n"
  in
  let parameterized =
    class_
    ^ {|
module M (n : ℕ) where
  instance
    cn : C ℕ
    cn = record { c = n }
  inside : c ≡ n
  inside = refl
|}
  in
  it "should apply an instance to the parameters of its module" (fun () ->
      (* Outside its module the instance takes the parameter explicitly, so
         it is no candidate, as in pinned Agda. *)
      rejects (parameterized ^ "x : ℕ\nx = c\n") "No instance of type C Nat";
      (* A hidden parameter is solved by the comparison, or left unsolved. *)
      accepts
        (class_
       ^ {|
module _ {A : Set} {{_ : C A}} where
  instance
    cf : C (ℕ → A)
    cf = record { c = λ _ → c }
  postulate instance _ : C Bool
  b : Bool
  b = c

instance
  c0 : C ℕ
  c0 = record { c = 0 }

f : (ℕ → ℕ)
f = c

x : f 3 ≡ 0
x = refl
|}
        );
      rejects
        (class_
       ^ "module _ {n : ℕ} where\n  postulate instance cn : C ℕ\nx : ℕ\nx = c\n"
        )
        "unsolved metavariable";
      accepts ~options:"{-# OPTIONS --no-qualified-instances #-}\n"
        (class_
       ^ "module M (n : ℕ) where\n\
         \  instance\n\
         \    cn : C ℕ\n\
         \    cn = record { c = n }\n\
         \  inside : c ≡ n\n\
         \  inside = refl\n"));
  it "should make the copies of instances by module application instances"
    (fun () ->
      accepts (parameterized ^ "module N = M 3\nx : c ≡ 3\nx = refl\n");
      accepts (parameterized ^ "open M 4\nx : c ≡ 4\nx = refl\n");
      rejects (parameterized ^ "module N = M 3\nx : c ≡ 4\nx = refl\n") "!=<";
      rejects
        (parameterized ^ "module N = M 3\nopen M 4\nx : ℕ\nx = c\n")
        "candidates cn, cn";
      (* Given one of two arguments the copy still takes the other
         explicitly, so it is no candidate either. *)
      rejects
        (class_
       ^ "module M (n m : ℕ) where\n\
         \  instance\n\
         \    cn : C ℕ\n\
         \    cn = record { c = n + m }\n\
          module N = M 3\n\
          x : ℕ\n\
          x = c\n")
        "No instance of type C Nat";
      accepts
        ~modules:
          [
            ( "Parameterized",
              "module Parameterized where\n" ^ prelude ^ parameterized );
          ]
        "open import Parameterized\n\
         open M 5\n\
         open C {{...}}\n\
         x : c ≡ 5\n\
         x = refl\n");
  it "should use the instances of a named where module within its clause"
    (fun () ->
      let where_ =
        class_
        ^ "f : ℕ → ℕ\n\
           f n = c\n\
          \  module W where\n\
          \    instance\n\
          \      x : C ℕ\n\
          \      x = record { c = n }\n\
           g : f 4 ≡ 4\n\
           g = refl\n"
      in
      accepts where_;
      (* Outside its clause the module is not in scope, nor its instance. *)
      rejects (where_ ^ "h : ℕ\nh = c\n") "No instance of type C Nat";
      accepts
        (class_
       ^ "f : ℕ → ℕ\n\
          f n = c\n\
         \  module W where\n\
         \    postulate instance x : C ℕ\n"));
  it "should not search the domain of a non-dependent instance arrow" (fun () ->
      let class_ =
        "postulate\n  C : Set → Set\n  m : {A : Set} {{_ : C A}} → A → Set\n"
      in
      (* Agda checks [{{C A}} → B] without its domain in the context. *)
      rejects
        (class_ ^ "postulate\n  q : {A : Set} → {{C A}} → (x : A) → m x\n")
        "No instance of type C A";
      accepts
        (class_ ^ "postulate\n  q : {A : Set} → {{_ : C A}} → (x : A) → m x\n");
      accepts (class_ ^ "q : {A : Set} → {{C A}} → A → Set\nq x = m x\n"));
  it "should search a goal with a generalizable variable once it is bound"
    (fun () ->
      let eq =
        {|
record Eq (A : Set) : Set where
  field _≈_ : A → A → Bool
open Eq {{...}}

instance
  eqNat : Eq ℕ
  eqNat = record { _≈_ = λ _ _ → true }

record Setoid : Set₁ where
  field
    Carrier : Set
    {{eq}} : Eq Carrier
open Setoid

variable
  A : Set
  x : A
  S : Setoid
  y : Carrier S
|}
      in
      (* No candidate may solve the variable [x.A]. *)
      rejects
        (eq ^ "postulate\n  q : (x ≈ x) ≡ true\n")
        "No instance of type Eq";
      (* The instance field of the bound [S] serves [Eq (Carrier S)]. *)
      accepts (eq ^ "q : (y ≈ y) ≡ (y ≈ y)\nq = refl\n"));
  it "should keep generalized variables rigid in nested instance searches"
    (fun () ->
      let prefix =
        {|
record C (A : Set) : Set where
  field pick : A
instance
  n : C ℕ
  n = record { pick = zero }
  cs : {A : Set} {{_ : C A}} → C (List A)
  cs = record { pick = [] }
record P (A : Set) {{p : C A}} : Set where
  field holds : A
variable
  A B : Set
postulate
  q : |}
      in
      let nested = prefix ^ "{{c : C A}} → P (List (List A))\n" in
      accepts nested;
      accepts ~options:"{-# OPTIONS --backtracking-instance-search #-}\n" nested;
      rejects (prefix ^ "P (List A)\n") "No instance of type C A";
      rejects (prefix ^ "{{c : C B}} → P (List A)\n") "No instance of type C A";
      rejects
        (prefix ^ "{{c d : C A}} → P (List A)\n")
        "Failed to solve the following constraints");
  it "should wait with backtracking for a class argument not yet known"
    (fun () ->
      accepts ~options:"{-# OPTIONS --backtracking-instance-search #-}\n"
        {|
record C (A : Set) : Set where
  field c : A → ℕ
open C {{...}}

instance
  cList : {A : Set} {{_ : C A}} → C (List A)
  cList = record { c = λ _ → 1 }

record S : Set₁ where
  field
    Carrier : Set
    {{eqC}} : C Carrier
open S

variable
  s : S

postulate
  q : (z : Carrier s) → c z ≡ c z

record Ix (n : ℕ) : Set where
  field ix : ℕ
open Ix {{...}}

instance
  ixSuc : {n : ℕ} → Ix (suc n)
  ixSuc = record { ix = 1 }

r : (n : ℕ) → ℕ
r n = ix {n = suc n}

t : {X : Set} {{_ : C X}} → X → ℕ
t x = c x
|});
  it "should infer a constructor field through a nested instance" (fun () ->
      let options = "{-# OPTIONS --backtracking-instance-search #-}\n" in
      let source goal =
        {|
data Tree : Set where
  leaf : Tree
  fork : Tree → Tree → Tree
data Sub : Tree → Tree → Set where
  same : ∀ {t} → Sub t t
  left : ∀ {s l r} → Sub s l → Sub s (fork l r)
  right : ∀ {s l r} → Sub s r → Sub s (fork l r)

instance
  here : ∀ {t} → Sub t t
  here = same
  downL : ∀ {s l r} → {{_ : Sub s l}} → Sub s (fork l r)
  downL {{p}} = left p
  downR : ∀ {s l r} → {{_ : Sub s r}} → Sub s (fork l r)
  downR {{p}} = right p

postulate
  A : Set
  f : ∀ {s t} → {{_ : Sub s t}} → A
test : Tree → A
test x = f |}
        ^ goal ^ "\n"
      in
      let accepts_goal goal = accepts ~bare:true ~options (source goal) in
      let rejects_goal goal = rejects ~bare:true ~options (source goal) in
      accepts_goal "{fork x _} {fork (fork x leaf) leaf}";
      accepts_goal "{fork x _} {fork leaf (fork x leaf)}";
      rejects_goal "{fork x _} {fork (fork x leaf) (fork x (fork leaf leaf))}"
        "Resolve instance argument";
      rejects_goal "{fork x _} {fork leaf leaf}" "No instance of type";
      rejects_goal "{fork _ x} {fork (fork x leaf) leaf}" "No instance of type";
      accepts_goal "{fork x _} {fork x leaf}";
      rejects_goal "{fork x _} {fork (fork x leaf) (fork x leaf)}"
        "Resolve instance argument");
  it "should compare solutions as the candidates are applied" (fun () ->
      (* [i1 {_X}] unfolds to [i0]'s record, but [_X] is still open, so
         the goal [C _X] stays ambiguous, as in pinned Agda. *)
      let program body =
        classes
        ^ "record C (A : Set) : Set where\n\
          \  field c : A → ℕ\n\
           instance\n\
          \  i0 : C Bool\n\
          \  i0 = record { c = λ _ → 1 }\n\
          \  i1 : {X : Set} {{_ : C X}} → C ℕ\n\
          \  i1 = record { c = λ _ → " ^ body ^ " }\np0 : C ℕ\np0 = it\n"
      in
      rejects (program "1") "Failed to solve the following constraints";
      rejects (program "2") "Failed to solve the following constraints");
  it "should take every meaning of an ambiguous instance name" (fun () ->
      (* The [q] of [open Q qv] and that of [open Q qq] are both in scope,
         as is [i1]: pinned Agda lists all three as candidates. *)
      let program extra =
        "record C (A : Set) : Set where\n\
        \  field c : A → ℕ\n\
         open C {{...}}\n\
         record Q (A : Set) : Set where\n\
        \  field instance q : C A\n\
         qv : Q Bool\n\
         qv = record { q = record { c = λ _ → 4 } }\n\
         open Q qv\n" ^ extra
        ^ "p0 : Q Bool → ℕ\np0 qq = c true\n  where open Q qq\n"
      in
      rejects
        (program "instance\n  i1 : C Bool\n  i1 = record { c = λ _ → 2 }\n")
        "candidates q, i1, q qq";
      rejects (program "") "candidates q, q qq");
  it "should leave an irrelevant instance to irrelevant goals" (fun () ->
      let irrelevant =
        "it : {A : Set} {{_ : A}} → A\n\
         it {{x}} = x\n\
         postulate\n\
        \  A : Set\n\
        \  instance .a : A\n"
      in
      (* Agda's Issue551a. *)
      rejects (irrelevant ^ "x : A\nx = it\n") "No instance of type A";
      accepts
        (irrelevant ^ "postulate\n  f : .{{_ : A}} → Set\nx : Set\nx = f\n"));
  it "should try an instance of a stuck type for every class" (fun () ->
      (* Agda's Issue7486: [F d] is stuck on [d], so [i] is a candidate
         for [A] beside [a], and the goal stays ambiguous. *)
      let stuck instance_ =
        "it : {A : Set} {{_ : A}} → A\n\
         it {{x}} = x\n\
         postulate\n\
        \  A : Set\n\
         data D : Set where\n\
        \  con : D\n\
         F : D → Set\n\
         F con = A\n\
         postulate\n\
        \  instance a : A\n" ^ instance_ ^ "x : A\nx = it\n"
      in
      rejects
        (stuck "postulate\n  instance i : {d : D} → F d\n")
        "candidates a, i";
      accepts (stuck ""));
  it "should open a record module with unicode instance brackets" (fun () ->
      accepts
        "record Fun (A B : Set) : Set where\n\
        \  field applyTo : A → B\n\
         open Fun ⦃ … ⦄ public\n\
         instance\n\
        \  idℕ : Fun ℕ ℕ\n\
        \  idℕ = record { applyTo = λ n → n }\n\
         x : ℕ\n\
         x = applyTo 3\n");
  it "should declare the instances of a mutual block before their bodies"
    (fun () ->
      (* Agda's Issue2753 without sizes: [r] uses [r′] declared after it. *)
      let mutual_ signature =
        "mutual\n\
        \  data D : Set where\n\
        \    c : D′ → D\n\
        \    e : D\n\
        \  data D′ : Set where\n\
        \    box : D → D′\n\
         record Fun (A B : Set) : Set where\n\
        \  field applyTo : A → B\n\
         open Fun {{...}}\n\
         mutual\n" ^ signature
        ^ "  instance\n\
          \    r : Fun D D\n\
          \    Fun.applyTo r (c y) = c (applyTo y)\n\
          \    Fun.applyTo r e = e\n\
          \    r′ : Fun D′ D′\n\
          \    Fun.applyTo r′ (box x) = box (applyTo x)\n"
      in
      accepts (mutual_ "");
      rejects
        (mutual_ "  q : Fun D D\n  instance\n    q = r\n")
        "an instance with a signature outside its block");
  it "should take an overlap pragma inside an instance block" (fun () ->
      let block pragma =
        "it : {A : Set} {{_ : A}} → A\n\
         it {{x}} = x\n\
         postulate\n\
        \  C : Set → Set\n\
        \  c : {A : Set} → C A\n\
        \  d : C ℕ\n\
         instance\n\
        \  anyC : {A : Set} → C A\n\
        \  anyC = c\n" ^ pragma ^ "  natC : C ℕ\n  natC = d\nx : C ℕ\nx = it\n"
      in
      accepts (block "  {-# OVERLAPPABLE anyC #-}\n");
      rejects (block "") "Failed to solve the following constraints")
