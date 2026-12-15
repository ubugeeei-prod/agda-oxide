let accepts, rejects = Source_cases.(accepts, rejects)
let classes = Instances_class_sources_test.classes

let register it =
  it "should let each overlap pragma prefer the more specific instance"
    (fun () ->
      let overlapping =
        {|
record D (A : Set) : Set where
  field v : ℕ
it : {A : Set} → {{A}} → A
it {{x}} = x
instance
  general : {A : Set} → D A
  general = record { v = 0 }
  specific : D ℕ
  specific = record { v = 1 }
|}
      in
      List.iter
        (fun pragma ->
          accepts
            (overlapping ^ "{-# " ^ pragma
           ^ " specific #-}\n\
              pick : D.v (it {D ℕ}) ≡ 1\n\
              pick = refl\n\
              other : D.v (it {D Bool}) ≡ 0\n\
              other = refl\n"))
        [ "OVERLAPPING"; "OVERLAPS"; "INCOHERENT" ];
      accepts
        (overlapping
       ^ "{-# INCOHERENT general #-}\npick : D.v (it {D ℕ}) ≡ 1\npick = refl\n"
        ));
  it "should consider only unqualified instances when asked" (fun () ->
      let qualified =
        {|
record D (A : Set) : Set where
  field v : ℕ
it : {A : Set} → {{A}} → A
it {{x}} = x
module M where
  instance
    i : D ℕ
    i = record { v = 1 }

|}
      in
      let options = "{-# OPTIONS --no-qualified-instances #-}\n" in
      rejects ~options
        (qualified ^ "pick : D ℕ\npick = it\n")
        "No instance of type D";
      accepts ~options (qualified ^ "open M\npick : D ℕ\npick = it\n");
      accepts (qualified ^ "pick : D ℕ\npick = it\n"));
  it "should search for an erased instance argument when it is applied"
    (fun () ->
      let erased =
        {|
record D (A : Set) : Set where
  field v : ℕ
instance
  i : D ℕ
  i = record { v = 1 }
f : (A : Set) → .{{D A}} → ℕ
f _ = 0
g : ℕ
g = f ℕ
|}
      in
      accepts erased;
      rejects (erased ^ "h : ℕ\nh = f Bool\n") "No instance of type D Bool");
  it "should infer an erased hidden argument when committing an instance"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let source quantity =
        {|
record Tagged (n : ℕ) : Set where
  field tag : ℕ

instance
  candidate : ∀ {|}
        ^ quantity
        ^ {|n} → Tagged n
  candidate = record { tag = 7 }

pick : ∀ {@0 n} → {{Tagged n}} → ℕ
pick {{w}} = Tagged.tag w

use : @0 ℕ → ℕ
use n = pick {n}
|}
      in
      accepts ~options (source "@0 ");
      rejects ~options (source "") "this implicit argument cannot be inferred");
  it "should register postulated instances with their pragmas" (fun () ->
      let postulated pragma =
        classes ^ {|
postulate
  C : Bool → Set
  instance Ct : C true
|}
        ^ pragma
        ^ {|
  use : ∀ x → ⦃ _ : C x ⦄ → Set

_ : ⦃ local : ∀ {x} → C x ⦄ → Set
_ = use true
|}
      in
      (* A global candidate can overlap a local one, as in Agda's
         OverlapLocal1. *)
      accepts (postulated "  {-# OVERLAPPING Ct #-}\n");
      rejects (postulated "") "Resolve instance argument");
  it "should pick the first of overlapping instance fields" (fun () ->
      let fields overlap =
        classes
        ^ Printf.sprintf
            {|
record Ord (A : Set) : Set where
  field
    lt : A → A → Bool
    %s{{eqA}} : Eq A

record Num (A : Set) : Set where
  field
    fromNat : ℕ → A
    %s{{eqA}} : Eq A

test : {A : Set} {{OrdA : Ord A}} {{NumA : Num A}} → A → Bool
test {{o}} {{n}} x = (x == Num.fromNat n 3) && Ord.lt o x (Num.fromNat n 3)
|}
            overlap overlap
      in
      accepts (fields "overlap ");
      rejects (fields "") "Resolve instance argument";
      rejects
        (classes ^ "record R : Set where\n  field\n    overlap x : ℕ\n")
        "only instance fields can overlap");
  it "should fill omitted instance fields by search" (fun () ->
      let ord =
        classes
        ^ {|
record Ord (A : Set) : Set where
  field
    lt : A → A → Bool
    {{eqA}} : Eq A
|}
      in
      (* An instance of the block serves the definitions after it. *)
      accepts
        (ord
       ^ {|
instance
  OrdNat : Ord ℕ
  Ord.lt OrdNat = Agda.Builtin.Nat._<_

  OrdNat′ : Ord ℕ
  OrdNat′ = record { lt = Agda.Builtin.Nat._<_ }
|}
        );
      rejects
        (ord ^ "bad : Ord Bool\nbad = record { lt = λ _ _ → true }\n")
        "No instance of type Eq Bool";
      rejects
        (ord ^ "bad : Ord Bool\nOrd.lt bad = λ _ _ → true\n")
        "No instance of type Eq Bool");
  it "should search for an instance that unification already solved" (fun () ->
      let solved instances =
        {|
record C (n : ℕ) : Set where
  field val : ℕ

postulate
  c0 c1 : C 0
  foo : {{c : C 0}} → c ≡ c0 → ℕ
|}
        ^ instances ^ "\nbar : ℕ\nbar = foo refl\n"
      in
      rejects (solved "") "No instance of type C 0";
      accepts (solved "instance\n  i0 : C 0\n  i0 = c0\n");
      rejects (solved "instance\n  i1 : C 0\n  i1 = c1\n") "c0 != c1");
  it "should compare an irrelevant instance with the witness that solved it"
    (fun () ->
      let irrelevant ?(sort = "Set") instances use =
        Printf.sprintf
          {|
record Box (A : %s) .(x : A) : Set where
  constructor box

postulate
  C : ℕ → %s
  c1 : C 0
%s
foo : .{{c : C 0}} → Box (C 0) c → ℕ
foo _ = 0

pure : .{{c : C 0}} → Box (C 0) c
pure = box
%s|}
          sort sort instances use
      in
      let one = "  instance i : C 0\n" in
      rejects
        (irrelevant one "bar : Box (C 0) c1 → ℕ\nbar b = foo b\n")
        "c1 != i";
      accepts (irrelevant one "bar : Box (C 0) i → ℕ\nbar b = foo b\n");
      rejects
        (irrelevant "  instance i1 i2 : C 0\n"
           "bar : Box (C 0) i2 → ℕ\nbar b = foo b\n")
        "i2 != i1";
      rejects (irrelevant one "bar : Box (C 0) c1\nbar = pure\n") "c1 != i";
      (* A rewrite still finds an expression whose irrelevant instance has
         other evidence, as conversion ignores it. *)
      accepts
        {|
record NonZero (n : ℕ) : Set where

instance
  nz : {n : ℕ} → NonZero (suc n)
  nz = record {}

postulate
  _/_ : (m n : ℕ) .{{_ : NonZero n}} → ℕ
  lemma : ∀ m n .{{_ : NonZero n}} → (m * n) / n ≡ m

f : ∀ {m n} .{{x : NonZero n}} → (P : ℕ → Set) → P ((m * n) / n) → P m
f {m} {n} {{x}} P p rewrite lemma m n {{x}} = p
|};
      (* Proofs of a proposition are equal, whichever solved the goal. *)
      accepts ~options:"{-# OPTIONS --prop #-}\n"
        (irrelevant ~sort:"Prop" one "bar : Box (C 0) c1 → ℕ\nbar b = foo b\n"));
  let ready =
    {|
record Ready (n : ℕ) : Set where

instance
  ready : {n : ℕ} → Ready (suc n)
  ready = record {}

P : (n : ℕ) → .{{Ready n}} → Set
P n = ℕ

variable m : ℕ
|}
  in
  it "should search for erased instances in a generalized signature" (fun () ->
      (* Each module is checked or rejected as pinned Agda 2.8.0 does. *)
      accepts (ready ^ "g : P 1 → m ≡ m → ℕ\ng _ _ = 0\n");
      accepts (ready ^ "g : {{r : Ready m}} → P m → ℕ\ng _ = 0\n");
      accepts
        (ready
       ^ "module M (k : ℕ) {{r : Ready k}} where\n\
         \  g : P k → m ≡ m → ℕ\n\
         \  g _ _ = 0\n");
      accepts
        (ready
       ^ {|
h : ℕ → ℕ
h k = k
  where
    instance
      local : Ready 7
      local = record {}
    g : P 7 → m ≡ m → ℕ
    g _ _ = 0
|}
        );
      rejects (ready ^ "g : P 0 → m ≡ m → ℕ\ng _ _ = 0\n") "No instance of type";
      (* A postulate is a class too; Agda finds no instance of it. *)
      rejects
        (ready
       ^ {|
postulate C : ℕ → Set
Q : (n : ℕ) → .{{C n}} → Set
Q n = ℕ
g : Q 1 → m ≡ m → ℕ
g _ _ = 0
|}
        )
        "No instance of type C 1");
  it "should search classes that are variables, constructors, and fields"
    (fun () ->
      accepts
        {|
id′ : {A : Set} → {{A}} → A
id′ {{a}} = a

use : {A : Set} → {{a : A}} → A
use = id′
|};
      (* A local instance whose type has no class is no candidate. *)
      accepts (ready ^ "f : {{A : Set}} → {{r : Ready 3}} → P 3 → ℕ\nf _ = 0\n");
      let constructor =
        {|
data D : Set where
  instance c : D

get : {{D}} → D
get {{d}} = d

t : get ≡ c
t = refl
|}
      in
      accepts constructor;
      accepts ~options:"{-# OPTIONS --no-qualified-instances #-}\n" constructor;
      accepts
        (ready
       ^ {|
record Pack : Set where
  field
    {{inner}} : Ready 1
open Pack

use : Pack → ℕ
use p = f
  where
    f : {{Ready 1}} → ℕ
    f = 0
|}
        ));
  it "should define instances by the projections of an opened class" (fun () ->
      accepts
        {|
record Monoid (A : Set) : Set where
  field
    mempty : A
    _<>_ : A → A → A
open Monoid {{...}}

instance
  ListMonoid : {A : Set} → Monoid (List A)
  mempty {{ListMonoid}} = []
  _<>_ {{ListMonoid}} xs ys = xs

  NatMonoid : Monoid ℕ
  NatMonoid .mempty = 0
  NatMonoid ._<>_ = _+_

mconcat : {A : Set} → {{Monoid A}} → List A → A
mconcat [] = mempty
mconcat (x ∷ xs) = x <> mconcat xs

six : mconcat (1 ∷ 2 ∷ 3 ∷ []) ≡ 6
six = refl
|});
  it "should read the class of a goal as Agda's getOutputTypeName does"
    (fun () ->
      (* A sort is no class: InvalidInstanceHeadType. *)
      rejects
        (classes ^ "bad : Set\nbad = it\n")
        "instance search needs a goal whose type is a datatype";
      (* A variable is a class whose candidates are local. *)
      accepts (classes ^ "h : {B : Set} {{b : B}} → B\nh = it\n");
      (* A function stuck on a variable is a class. *)
      let stuck =
        classes
        ^ {|
data ⊤ : Set where tt : ⊤
T : Bool → Set
T true = ⊤
T false = ⊥
|}
      in
      accepts (stuck ^ "f : (b : Bool) → {{T b}} → T b\nf b = it\n");
      rejects
        (stuck ^ "g : (b : Bool) → T b\ng b = it\n")
        "No instance of type T b");
  it "should register an anonymous top-level instance without a signature"
    (fun () ->
      (* Pinned Agda 2.8.0 checks this module. *)
      accepts
        {|
record W : Set where
  field n : ℕ

w0 : W
w0 = record { n = 4 }

instance
  _ = w0

get : {{W}} → ℕ
get {{w}} = W.n w

t : get ≡ 4
t = refl
|});
  it "should search for erased goals after generalization" (fun () ->
      let ready =
        {|
record Ready (n : ℕ) : Set where

instance
  ready : {n : ℕ} → Ready (suc n)
  ready = record {}

P : (n : ℕ) → .{{Ready n}} → Set
P n = ℕ

variable m n : ℕ
|}
      in
      (* The search must not instantiate the generalizable variable. *)
      rejects
        (ready ^ "g : P m → ℕ\ng _ = 0\n")
        "No instance of type Ready m was found";
      accepts (ready ^ "g : P (suc m) → ℕ\ng _ = 0\n");
      (* A local candidate over another bound variable does not fit. *)
      accepts
        (ready
       ^ "h : .{{_ : Ready m}} .{{_ : Ready n}} → P m → P n → ℕ\nh _ _ = 0\n");
      (* A parameterized local instance is instantiated with metavariables. *)
      accepts
        {|
record Fresh (n : ℕ) : Set where

Q : (n : ℕ) → .{{Fresh n}} → Set
Q n = ℕ

h : ℕ → ℕ
h k = go 0
  where
    instance
      local : {j : ℕ} → Fresh (suc j)
      local = record {}
    go : Q 7 → ℕ
    go _ = k
|});
  it "should warn about instances that search can never use" (fun () ->
      (* The warnings pinned Agda reports for the same declarations. *)
      let warnings body =
        match
          Check.run ~path:"M.agda"
            (Source.of_string ("module M where\n" ^ body))
        with
        | Ok checked ->
            List.map
              (fun (diagnostic : Check.diagnostic) ->
                List.hd (String.split_on_char ' ' diagnostic.message))
              (Check.warnings checked)
        | Error diagnostic -> [ diagnostic.message ]
      in
      Test.assert_eq
        ~expected:[ "[InstanceWithExplicitArg]" ]
        (warnings "instance\n  f : {A : Set} → A → A\n  f x = x\n");
      Test.assert_eq
        ~expected:[ "[WrongInstanceDeclaration]" ]
        (warnings "instance\n  s : Set₁\n  s = Set\n"));
  it
    "should use constructors of parameterized datatypes and incoherent \
     candidates" (fun () ->
      accepts
        (classes
       ^ {|
data Is (b : Bool) : Bool → Set where
  instance same : Is b b

x : Is true true
x = it

postulate
  C : ∀ {a} → Set a → Set
  instance
    anyC : ∀ {a} {A : Set a} → C A
    anyD : ∀ {a} {A : Set a} → C A
{-# INCOHERENT anyC anyD #-}

y : C (ℕ → ℕ)
y = it

z : C Set
z = it

-- Agda ignores an overlap pragma for a function that is no instance.
not : Bool → Bool
not true = false
not false = true
{-# OVERLAPPABLE not #-}
|}
        ));
  it "should refuse a local instance that has no class" (fun () ->
      rejects
        (classes ^ "f : ℕ → ℕ\nf n = n\n  where instance _ = λ (m : ℕ) → m\n")
        "a local instance without a direct datatype result");
  it "should use an anonymous instance only in its own module" (fun () ->
      let anonymous =
        "postulate\n  A : Set\n  f : {{A}} → A\npostulate instance _ : A\n"
      in
      accepts (anonymous ^ "test : A\ntest = f\n");
      accepts ~options:"{-# OPTIONS --no-qualified-instances #-}\n"
        (anonymous ^ "test : A\ntest = f\n");
      rejects
        ~modules:[ ("Anonymous", "module Anonymous where\n" ^ anonymous) ]
        "open import Anonymous\ntest : A\ntest = f\n" "No instance of type A");
  it "should use record instance constructors and literal classes" (fun () ->
      (* Agda.Builtin.Unit declares [instance constructor tt]. *)
      accepts
        (classes
       ^ {|
open import Agda.Builtin.Unit

unit : ⊤
unit = it

record Empty : Set where
  instance constructor empty

e : Empty
e = it
|}
        );
      (* The literal classes are Agda's, so their functions are fields. *)
      accepts
        {|
open import Agda.Builtin.FromString
open import Agda.Builtin.String
open import Agda.Builtin.Unit

instance
  iIsString : IsString String
  iIsString .IsString.Constraint _ = ⊤
  iIsString .fromString s = s

hello : String
hello = "hello"
|});
  it
    "should preserve instance methods and their overlap pragmas when applying \
     a record module" (fun () ->
      let source body =
        {|postulate Flag : Set
data Same (x : Flag) : Flag → Set where
  same : Same x x
read : {{f : Flag}} → Flag
read {{f}} = f
record Box : Set where
  field value : Flag
|}
        ^ body
        ^ {|module Test (b : Box) where
  open Box b using (found)
  result : Same read (Box.value b)
  result = same
|}
      in
      let method_ = {|  instance
    found : Flag
    found = value
|} in
      let prefer = {|  prefer : {{f : Flag}} → Same read f
  prefer = same
|} in
      let fallback = method_ ^ "    {-# INCOHERENT found #-}\n" in
      let field = "  field other : Flag\n" in
      accepts ~bare:true (source fallback ^ prefer);
      accepts ~bare:true (source (method_ ^ field));
      rejects ~bare:true (source (fallback ^ field)) "before the last field";
      rejects ~bare:true (source method_ ^ prefer) "Resolve instance argument";
      rejects ~bare:true
        (source "  found : Flag\n  found = value\n")
        "No instance of type Flag");
  it "should classify an instance projection under its receiver" (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let header = "data B : Set where\n  yes : B\n" in
      let field domain =
        header ^ "record R : Set₁ where\n  field instance p : " ^ domain ^ "\n"
      in
      accepts ~bare:true ~options (field "{x : B} → B");
      rejects ~bare:true ~options (field "B → B") "[InstanceWithExplicitArg]";
      rejects ~bare:true ~options (field "Set") "[WrongInstanceDeclaration]";
      rejects ~bare:true ~options
        "record R (A : Set) : Set where\n  field instance p : A\n"
        "[WrongInstanceDeclaration]";
      rejects ~bare:true ~options
        "record R : Set₁ where\n  field A : Set\n  field instance p : A\n"
        "[WrongInstanceDeclaration]");
  it "should retain valid instance projections across re-exports" (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let modules =
        [
          ( "Pack",
            options
            ^ "module Pack where\n\
               data B : Set where\n\
              \  yes : B\n\
               record R : Set where\n\
              \  field instance p : B\n" );
          ( "Via",
            options ^ "module Via where\nopen import Pack public using (B; R)\n"
          );
        ]
      in
      let body field =
        "open import Via using (B; R)\n\
         get : {{x : B}} → B\n\
         get {{x}} = x\n\
         test : R → B\n\
         test q = get\n\
        \  where open R q using (" ^ field ^ ")\n"
      in
      accepts ~bare:true ~options ~modules (body "p");
      rejects ~bare:true ~options ~modules (body "") "No instance of type B");
  it "should declare the projection of an instance field keyword an instance"
    (fun () ->
      let record =
        {|
postulate
  P : Set

record Q : Set where
  constructor mkQ
  field instance p : P
|}
      in
      (* The constructor takes the field explicitly, and a local [Q] is no
         candidate for [P], as in pinned Agda. *)
      accepts
        (record
       ^ "open Q {{...}}\n\nuse : {{Q}} → P\nuse = p\n\nmk : P → Q\nmk = mkQ\n"
        );
      rejects
        (record
       ^ "it : {A : Set} → {{A}} → A\n\
          it {{x}} = x\n\n\
          use : {{Q}} → P\n\
          use = it\n")
        "No instance of type P";
      (* Applying the record module makes the copy of [p] an instance. *)
      accepts
        (record
       ^ "it : {A : Set} → {{A}} → A\n\
          it {{x}} = x\n\n\
          f : Q → P\n\
          f q = it\n\
         \  where open Q q\n");
      rejects "record R : Set₁ where\n  field instance {A} : Set\n"
        "expected an explicit or instance field signature");
  it "should retain instance visibility on a registered field projection"
    (fun () ->
      let source =
        {|
data P : Set where
  ok : P
record R : Set where
  constructor make
  field instance {{p}} : P
get : {{x : P}} → P
get {{x}} = x
|}
      in
      let use = "use : R → P\nuse x = get where open R x\n" in
      let build = "r : R\nr = make\n" in
      let candidate = "instance\n  good : P\n  good = ok\n" in
      accepts ~bare:true (source ^ use);
      accepts ~bare:true (source ^ candidate ^ build);
      rejects ~bare:true (source ^ build) "No instance of type P";
      rejects ~bare:true (source ^ candidate ^ use) "Resolve instance argument")
