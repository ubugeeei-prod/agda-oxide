let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let pair =
  {|
record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open Pair
|}

let fields_must_fit_the_record's_universe () =
  rejects "record R : Set where\n  field\n    T : Set\n"
    "a field does not fit in the universe of its record";
  accepts "record R : Set₁ where\n  field\n    T : Set\n    x : T\n";
  rejects "record R : ℕ → Set where\n  field\n    n : ℕ\n"
    "a record type cannot have indices"

let declarations_after_the_fields_belong_to_the_record's_module () =
  (* They are functions of a value of the record, in which a field is that
     value's projection. *)
  accepts
    {|
open import Agda.Primitive using (Level; _⊔_; lsuc; lzero)
record RawSetoid (a ℓ : Level) : Set (lsuc (a ⊔ ℓ)) where
  infix 4 _≈_
  field
    Carrier : Set a
    _≈_ : Carrier → Carrier → Set ℓ
  infix 4 _≉_
  _≉_ : Carrier → Carrier → Set ℓ
  x ≉ y = x ≈ y → ⊥
  twice : (Carrier → Carrier) → Carrier → Carrier
  twice f x = f (f x)
nat : RawSetoid lzero lzero
nat = record { Carrier = ℕ ; _≈_ = _≡_ }
a : RawSetoid._≉_ nat 1 2
a ()
b : RawSetoid.twice nat suc 0 ≡ 2
b = refl
open RawSetoid
c : twice nat suc 3 ≡ 5
c = refl
d : ∀ {a ℓ} (S : RawSetoid a ℓ) → Carrier S → Carrier S → Set ℓ
d S = _≉_ S
|};
  (* The record's parameters are hidden arguments of them, as of the
     projections; private names stay inside; modules nest. *)
  accepts
    (pair
   ^ {|
record Triple (A : Set) : Set where
  field
    one two three : A
  first : A
  first = one
  private
    hidden : A
    hidden = two
  second : A
  second = hidden
  module Last where
    third : A
    third = three
  open Last public
t : Triple ℕ
t = record { one = 1 ; two = 2 ; three = 3 }
a : Triple.second t ≡ 2
a = refl
b : Triple.first {ℕ} t ≡ 1
b = refl
c : Triple.Last.third t ≡ 3
c = refl
d : Triple.third t ≡ 3
d = refl
|}
    );
  rejects
    {|
record R : Set where
  field
    n : ℕ
  private
    hidden : ℕ
    hidden = n
x : R → ℕ
x = R.hidden
|}
    "not in scope: R.hidden";
  (* A record inside a module with parameters takes them too. *)
  accepts
    {|
module M (k : ℕ) where
  record R : Set where
    field
      n : ℕ
    plus : ℕ
    plus = n + k
r : M.R 5
r = record { n = 1 }
a : M.R.plus r ≡ 6
a = refl
b : M.R.plus {5} r ≡ 6
b = refl
|}

let a_field's_type_is_generalized_like_a_signature () =
  let variables =
    {|
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
variable
  ℓ ℓ′ : Level
  A B : Set ℓ
  x y : A
|}
  in
  accepts
    (variables
   ^ {|
record RawFunctor (F : Set ℓ → Set ℓ′) : Set (lsuc ℓ ⊔ ℓ′) where
  field
    _<$>_ : (A → B) → F A → F B
  ignore : A → F B → F A
  ignore v w = (λ _ → v) <$> w
data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A
map : {A B : Set} → (A → B) → Maybe A → Maybe B
map f nothing = nothing
map f (just v) = just (f v)
functor : RawFunctor Maybe
functor = record { _<$>_ = map }
t : RawFunctor._<$>_ functor suc (just 1) ≡ just 2
t = refl
record Sub (R : ℕ → ℕ → Set) : Set₁ where
  field
    IsS : R x y → Set
    pick : ∀ (r : R x y) → IsS r → ℕ
|}
    );
  (* The hidden arguments count towards the field's universe. *)
  rejects
    (variables ^ "record Bad : Set where\n  field\n    f : A → A\n")
    "a field does not fit in the universe of its record"

let () =
  describe "records" @@ fun it ->
  it "should check a projected field level in a Setω record" (fun () ->
      let source sort =
        Printf.sprintf
          {|
import Agda.Primitive as P
record Bound : Set where
  field level : P.Level
record Pack : %s where
  field
    bound : Bound
    carrier : Set (Bound.level bound)
    inhabitant : carrier
unpack : (p : Pack) → Pack.carrier p
unpack p = Pack.inhabitant p
|}
          sort
      in
      accepts (source "P.Setω");
      rejects (source "Set₁")
        "a field's universe cannot depend on earlier fields");
  it "should infer the universe of a relation using a hidden level field"
    (fun () ->
      accepts
        {|
import Agda.Primitive as P
Rel : ∀ {a} → Set a → (ℓ : P.Level) → Set (a P.⊔ P.lsuc ℓ)
Rel A ℓ = A → A → Set ℓ
record Relation {a} (A : Set a) : P.Setω where
  field
    {level} : P.Level
    _≈_ : Rel A level
|});
  it "should reject strict and higher universes in a Setω record" (fun () ->
      let source sort field =
        Printf.sprintf
          {|
import Agda.Primitive as P
record Pack : %s where
  field
    level : P.Level
    carrier : Set level
    extra : %s
|}
          sort field
      in
      let reason = "a field does not fit in the universe of its record" in
      accepts (source "P.Setω₁" "P.Setω");
      rejects (source "P.Setω" "P.Setω") reason;
      rejects ~options:"{-# OPTIONS --two-level #-}\n"
        (source "P.Setω" "P.SSet level")
        reason);
  it "should use an erased level in the record sort only at compile time"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let levels = "open import Agda.Primitive using (Level)\n" in
      let explicit =
        levels
        ^ "record R (@0 ℓ : Level) (A : Set ℓ) : Set ℓ where\n  field x : A\n"
      in
      accepts ~options explicit;
      accepts ~options:"{-# OPTIONS --erasure --without-K #-}\n" explicit;
      accepts ~options
        (levels
       ^ "variable\n\
         \  @0 ℓ : Level\n\
          record R (A : Set ℓ) : Set ℓ where\n\
         \  field x : A\n");
      rejects ~options
        (explicit ^ "  leak : Level\n  leak = ℓ\n")
        "Variable ℓ is declared erased";
      rejects ~options
        (levels ^ "record R (@0 ℓ : Level) : Set ℓ where\n  field x : Set ℓ\n")
        "a field does not fit");
  it "should keep instance parameters in the record module and its constructor"
    (fun () ->
      let source =
        {|
record C (A : Set) : Set where
  field get : A
open C {{...}}
record R (A : Set) {{c : C A}} : Set where
  constructor make
  field n : A
  value : A
  value = get
postulate
  c : C ℕ
  r : R ℕ {{c}}
|}
      in
      accepts
        (source
       ^ {|
x : ℕ
x = R.value {ℕ} {{c}} r
y : ℕ
y = R.n {ℕ} {{c}} r
z : R ℕ {{c}}
z = make {ℕ} {{c}} 1
fromType : R ℕ {{c}}
fromType = make 1
instance
  inst : C ℕ
  inst = c
inferred = make {ℕ} 1
|}
        );
      rejects
        (source ^ "bad : ℕ\nbad = R.value {ℕ} {c} r\n")
        "unexpected hidden argument";
      rejects
        (source ^ "bad : R ℕ {{c}}\nbad = make {ℕ} {c} 1\n")
        "unexpected hidden argument";
      rejects (source ^ "bad = make {ℕ} 1\n") "No instance of type C");
  it "should erase fields declared with @0" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let record =
        "record R : Set where\n  constructor mk\n  field @0 x : ℕ\n"
      in
      accepts ~options (record ^ "make : (@0 n : ℕ) → R\nmake n = mk n\n");
      rejects ~options
        (record ^ "f : R → ℕ\nf (mk y) = y\n")
        "[VariableIsErased]";
      rejects ~options
        (record ^ "f : R → ℕ\nf r = R.x r\n")
        "[DefinitionIsErased]";
      rejects ~options
        (record ^ "open R\n\nf : R → ℕ\nf r = r .x\n")
        "[DefinitionIsErased]");
  it "should check wide record assignments in declaration order" (fun () ->
      let names = List.init 40 (Printf.sprintf "f%02d") in
      let declarations =
        List.map (fun name -> "    " ^ name ^ " : ℕ\n") names
      in
      let prefix =
        "record Wide : Set where\n  field\n" ^ String.concat "" declarations
      in
      let assignments = List.rev_map (fun name -> name ^ " = 0") names in
      let record extra =
        prefix ^ "value : Wide\nvalue = record { "
        ^ String.concat " ; " (assignments @ extra)
        ^ " }\n"
      in
      accepts (record [] ^ "computed : Wide.f00 value ≡ 0\ncomputed = refl\n");
      (* Agda keeps the first assignment to a field and the fields the
         record has, after scope checking the rest, and warns. *)
      let fatal flag = "{-# OPTIONS -W ignore -W" ^ flag ^ " -Werror #-}\n" in
      accepts
        (record [ "f00 = 1"; "f00 = Set" ]
        ^ "computed : Wide.f00 value ≡ 0\ncomputed = refl\n");
      rejects ~options:(fatal "DuplicateFields")
        (record [ "f00 = 1"; "f01 = 1"; "f00 = 2" ])
        "[DuplicateFields] Duplicate fields f00, f01 in record";
      accepts (record [ "bogus = 1"; "missing = λ x → x" ]);
      rejects ~options:(fatal "TooManyFields")
        (record [ "bogus = 1"; "missing = 2"; "bogus = 3" ])
        "[TooManyFields] The record type Wide does not have the fields bogus, \
         missing";
      rejects (record [ "bogus = unknown" ]) "not in scope: unknown";
      rejects (record [ "f00 = unknown" ]) "not in scope: unknown";
      rejects
        (record [ "bogus = let y = 0 in y" ])
        "an ignored record field value of this form");
  it "should fill record fields from applied modules" (fun () ->
      let prefix =
        {|
record Package : Set₁ where
  field
    Carrier : Set
    item : Carrier

module Numbers (n : ℕ) where
  Carrier : Set
  Carrier = ℕ
  item : Carrier
  item = n
|}
      in
      accepts
        (prefix
       ^ {|
from-module : Package
from-module = record { Numbers 4 }

overridden : Package
overridden = record { Numbers 4 ; item = 7 }

selected : Package
selected = record { Numbers 4 using (Carrier) ; item = 8 }

supplied : Package.item from-module ≡ 4
supplied = refl

override : Package.item overridden ≡ 7
override = refl

selection : Package.item selected ≡ 8
selection = refl
|}
        );
      rejects
        (prefix ^ "bad : Package\nbad = record { Numbers 4 ; Numbers 5 }\n")
        "ambiguous record field from modules";
      rejects
        (prefix ^ "bad : Package\nbad = record { Numbers 4 ; item = true }\n")
        "Bool !=< Nat";
      rejects
        (prefix ^ "bad : Package\nbad = record { Numbers 4 ; item = item }\n")
        "not in scope: item");
  it "should infer one shared module argument from the selected fields"
    (fun () ->
      let source =
        {|
record Seed (A : Set) : Set where
  field initial : A
  copy : A
  copy = initial
record Result (A B : Set) : Set where
  field
    initial : A
    copy : B
seed : {A : Set} → Seed (List A)
seed = record { initial = [] }
|}
      in
      accepts
        (source
       ^ {|
result : {A : Set} → Result (List A) (List A)
result = record { Seed seed }
proof : Result.copy (result {ℕ}) ≡ []
proof = refl
filtered : Result (List ℕ) Bool
filtered = record { Seed seed using (initial) ; copy = true }
|}
        );
      rejects
        (source
       ^ "bad : Result (List ℕ) (List Bool)\nbad = record { Seed seed }\n")
        "Nat !=< List lzero Bool";
      rejects
        (source
       ^ "bad : Result (List ℕ) (List Bool)\n\
          bad = record { Seed seed ; initial = [] ; copy = [] }\n")
        "unsolved metavariable";
      rejects (source ^ "module Applied = Seed seed\n") "unsolved metavariable");
  it "should resolve overloaded copatterns in record module arguments"
    (fun () ->
      let source =
        {|
record Source (A : Set) : Set where
  field value : A
record Target (A : Set) : Set where
  field value : A
open Target ⦃...⦄
open Source
identity : {A : Set} → A → A
identity x = x
|}
      in
      accepts
        (source
       ^ {|
example : {A : Set} → Target (A → A)
example = record { Source (λ where .value → identity) }
proof : Target.value (example {ℕ}) 4 ≡ 4
proof = refl
|}
        );
      rejects
        (source
       ^ "bad : Target ℕ\nbad = record { Source (λ where .value → true) }\n")
        "Bool !=< Nat";
      rejects
        (source
       ^ "bad : Target ℕ\n\
          bad = record { Source (λ where .value → identity) ; value = 1 }\n")
        "unsolved metavariable";
      rejects
        (source
       ^ "record Third : Set where\n\
         \  field other : ℕ\n\
          wrong : Third\n\
          wrong = λ where .value → 1\n")
        "not a field of the record type Third");
  it "should pass the written record to an instance projection after a dot"
    (fun () ->
      let source =
        {|
record Box (A : Set) : Set where
  constructor mk
  field value : A
module M {A : Set} (x : Box A) where
  open Box ⦃...⦄
  instance
    _ = x
  get : Box A → A
  get y = y .value
|}
      in
      accepts (source ^ "ok : M.get (mk 1) (mk 2) ≡ 2\nok = refl\n");
      rejects (source ^ "bad : M.get (mk 1) (mk 2) ≡ 1\nbad = refl\n") "!=<");
  it "should check the record before applying an instance field's result"
    (fun () ->
      let source =
        {|
record Box : Set where
  constructor mk
  field value : ℕ → ℕ
open Box ⦃...⦄
instance
  x : Box
  x = mk suc
|}
      in
      accepts (source ^ "ok : (mk suc) .value 3 ≡ 4\nok = refl\n");
      rejects (source ^ "bad : ℕ\nbad = 1 .value\n") "Nat !=< Box");
  it "should project a qualified field at its applied module's type" (fun () ->
      let source =
        {|
module M (A : Set) where
  record R (n : ℕ) : Set where
    constructor mk
    field key : A
  open R public

module Numbers = M ℕ
module Flags = M Bool
|}
      in
      accepts
        (source
       ^ {|
get : Numbers.R 0 → ℕ
get r = r .Numbers.key

example : get (M.mk 7) ≡ 7
example = refl
|}
        );
      rejects
        (source ^ {|
wrong : Flags.R 0 → ℕ
wrong r = r .Numbers.key
|})
        "R Bool 0 !=< R Nat");
  it "should ensure that fields become projections" (fun () ->
      accepts
        (pair
       ^ {|
p : Pair ℕ Bool
p = 1 , true
a : fst p ≡ 1
a = refl
b : Pair.snd p ≡ true
b = refl
swap : ∀ {A B} → Pair A B → Pair B A
swap q = snd q , fst q
c : fst (swap p) ≡ true
c = refl
|}
        );
      (* Projections are not in scope until the record module is opened. *)
      rejects
        {|
record R : Set where
  field
    n : ℕ
x : R → ℕ
x r = n r
|}
        "not in scope: n");
  it "should distinguish guarded and unguarded recursive record eta" (fun () ->
      let record ?(directive = "") field =
        "record Box (A : Set) : Set where\n\
        \  field val : A\n\
         record R : Set where\n\
        \  inductive\n" ^ directive ^ "  constructor mk\n  field get : " ^ field
        ^ "\nopen R\ntest : (r : R) → r ≡ mk (get r)\ntest r = refl\n"
      in
      List.iter
        (fun field -> accepts (record field))
        [ "List R"; "ℕ → List R"; "List (Box R)"; "Box (List R)" ];
      List.iter
        (fun field -> rejects (record field) "!=<")
        [ "R"; "ℕ → R"; "Box R" ];
      rejects (record ~directive:"  no-eta-equality\n" "List R") "!=<";
      accepts (record ~directive:"  eta-equality\n" "R"));
  it "should follow recursive paths through a second record" (fun () ->
      let cycle field =
        {|
mutual
  record R : Set where
    inductive
    constructor mk
    field get : |}
        ^ field
        ^ {|
  record S : Set where
    inductive
    constructor other
    field back : R
open R
test : (r : R) → r ≡ mk (get r)
test r = refl
|}
      in
      rejects (cycle "S") "!=<";
      accepts (cycle "List S"));
  it "should ensure that records have eta" (fun () ->
      accepts
        (pair
       ^ {|
η : ∀ {A B} (p : Pair A B) → p ≡ (fst p , snd p)
η p = refl
record Unit : Set where
  constructor tt
one : (u : Unit) → u ≡ tt
one u = refl
|}
        );
      (* A datatype with one constructor has no eta. *)
      rejects
        {|
data Unit : Set where
  tt : Unit
one : (u v : Unit) → u ≡ v
one u v = refl
|}
        "!=<";
      rejects
        {|
record Box : Set where
  no-eta-equality
  constructor box
  field
    out : ℕ
open Box
η : (b : Box) → b ≡ box (out b)
η b = refl
|}
        "!=<");
  it "should ensure that later fields may depend on earlier ones" (fun () ->
      accepts
        {|
record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ
p : Σ ℕ (λ n → n ≡ 2)
p = 2 , refl
a : fst p ≡ 2
a = refl
q : Σ ℕ (λ n → n ≡ 2)
q = record { fst = 2 ; snd = refl }
|});
  it "should use field fixities in later field signatures" (fun () ->
      accepts
        {|
record Category : Set₁ where
  infix 4 _≈_
  infixr 9 _∘_
  field
    _≈_ : ℕ → ℕ → Set
    _∘_ : ℕ → ℕ → ℕ
  field
    assoc : (h g f : ℕ) → (h ∘ g) ∘ f ≈ h ∘ (g ∘ f)
|});
  it "should keep differently associated fields in their own records" (fun () ->
      let left =
        {|
record Left : Set where
  infixl 5 _∘_
  field
    _∘_ : ℕ → ℕ → ℕ
    law : (a b c : ℕ) → a ∘ b ∘ c ≡ (a ∘ b) ∘ c
|}
      in
      let right =
        {|
record Right : Set where
  infixr 8 _∘_
  field
    _∘_ : ℕ → ℕ → ℕ
    law : (a b c : ℕ) → a ∘ b ∘ c ≡ a ∘ (b ∘ c)
|}
      in
      accepts
        (left ^ right
       ^ {|
left : Left
left = record { _∘_ = _+_ ; law = λ a b c → refl }

right : Right
right = record { _∘_ = _+_ ; law = λ a b c → refl }
|}
        );
      rejects (left ^ "open Left\n" ^ right) "different precedence levels");
  it "should use default fixity for a binder that shadows a field" (fun () ->
      rejects
        {|
record Shadow : Set where
  infixr 9 _∘_
  field
    _∘_ : ℕ → ℕ → ℕ
    law : (_∘_ : ℕ → ℕ → ℕ) (a b c : ℕ) →
          a ∘ b ∘ c ≡ a ∘ (b ∘ c)
|}
        "could not parse this operator application");
  it "should ensure that record constructors are patterns" (fun () ->
      accepts
        (pair
       ^ {|
add : Pair ℕ ℕ → ℕ
add (m , n) = m + n
a : add (1 , 2) ≡ 3
a = refl
|}
        ));
  it "should ensure that fields must fit the record's universe"
    fields_must_fit_the_record's_universe;
  it
    "should ensure that declarations after the fields belong to the record's \
     module"
    declarations_after_the_fields_belong_to_the_record's_module;
  it "should ensure that declarations may stand between the fields" (fun () ->
      let defs =
        "module Defs (A : Set) where\n  Op : Set\n  Op = A → A → A\n"
      in
      (* A later field may use what stands before it, and so may the rest of
     the record's module, which also holds a definition given there. *)
      accepts
        (defs
       ^ {|
record Magma : Set₁ where
  field
    Carrier : Set
  open Defs Carrier
  Unary : Set
  Unary = Carrier → Carrier
  field
    _∙_ : Op
    inv : Unary
  twice : Unary
  twice x = x ∙ x
nat : Magma
nat = record { Carrier = ℕ ; _∙_ = _+_ ; inv = suc }
a : Magma.twice nat 2 ≡ 4
a = refl
b : Magma.Unary nat ≡ (ℕ → ℕ)
b = refl
c : Magma.inv nat 1 ≡ 2
c = refl
|}
        );
      (* A module may be named there, a definition may take arguments and may
     be private, *)
      accepts
        (defs
       ^ {|
record R : Set₁ where
  field
    A : Set
  module D = Defs A
  private
    id′ : A → A
    id′ y = y
  same = id′
  field
    op : D.Op
    x : A
  y : A
  y = same (op x x)
r : R
r = record { A = ℕ ; op = _+_ ; x = 2 }
t : R.y r ≡ 4
t = refl
|}
        );
      (* bind hidden variables, *)
      accepts
        {|
record R : Set₁ where
  field
    F : ℕ → Set
    f : ∀ {n} → F n
  private
    g : ∀ {n} → F n
    g {n} = f {n}
  field
    p : g {0} ≡ f
|};
      (* What a module opened there holds is not the record's, *)
      rejects
        (defs
       ^ {|
record Magma : Set₁ where
  field
    Carrier : Set
  open Defs Carrier
  field
    _∙_ : Op
x : Magma → Set
x m = Magma.Op m
|}
        )
        "not in scope: Magma.Op";
      (* and nothing but these may stand before the last field. *)
      let refused declaration =
        rejects
          ("record R : Set₁ where\n  field\n    A : Set\n" ^ declaration
         ^ "  field\n    x : A\n")
          "this declaration cannot stand before the last field of a record"
      in
      refused "  data D : Set where\n    d : D\n";
      refused "  f : ℕ → ℕ\n  f zero = zero\n  f (suc n) = n\n";
      refused "  postulate\n    p : A\n";
      refused "  B : Set\n  B = A\n    where\n    C = A\n";
      refused "  B : {n : ℕ} → Set\n  B {zero} = A\n  B {suc n} = A\n";
      refused "  B : ⦃ n : ℕ ⦄ → Set\n  B ⦃ zero ⦄ = A\n");
  it "should match a parenthesized postfix name between fields" (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let source lhs =
        {|
open import Agda.Builtin.Nat
record R : Set₁ where
  field
    P : Nat → Set
  infix 40 _♭
  _♭ : {n : Nat} → P n → P n
  |}
        ^ lhs
        ^ {| = x
  field
    test : (n : Nat) → P n
    keep : {n : Nat} → P n → Set
    sample : (n : Nat) → keep {n} ((test n) ♭)
|}
      in
      Source_cases.accepts ~bare:true ~options (source "(_♭) {_} x");
      List.iter
        (fun lhs ->
          Source_cases.rejects ~bare:true ~options (source lhs)
            "this declaration cannot stand before the last field of a record")
        [ "(_♭) {zero} x"; "(_♯) {_} x" ]);
  it "should bind named and anonymous instance arguments between fields"
    (fun () ->
      accepts
        {|
record R : Set where
  field
    n : ℕ
  private
    add : ⦃ ℕ ⦄ → ℕ
    add ⦃ m ⦄ = m + n
    fixed : ⦃ ℕ ⦄ → ℕ
    fixed ⦃ _ ⦄ = n
  field
    p : add ⦃ 1 ⦄ ≡ suc (fixed ⦃ 2 ⦄)
r : R
r = record { n = 3 ; p = refl }
|});
  it "should ensure that a field takes a name that is free" (fun () ->
      rejects "record R (A : Set) : Set where\n  field\n    A : ℕ\n"
        "duplicate definition of A";
      rejects "record R : Set where\n  field\n    a : ℕ\n    a : ℕ\n"
        "duplicate definition of a";
      rejects "record R : Set where\n  field\n    a : ℕ\n  a : ℕ\n  a = 0\n"
        "duplicate definition of a";
      rejects "record R : Set where\n  field\n    refl : ℕ\n"
        "duplicate definition of refl";
      (* Records may share a field name, also where one of them is open. *)
      accepts
        {|
record R : Set where
  field
    a : ℕ
open R
record S : Set where
  field
    a : ℕ
|});
  it "should ensure that a field's type is generalized like a signature"
    a_field's_type_is_generalized_like_a_signature;
  it "should ensure that a variable of the record's sort is a parameter"
    (fun () ->
      (* A record has no indices, so a generalizable variable that only its
         sort mentions becomes a hidden parameter, with or without others. *)
      accepts
        {|
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
variable
  ℓ ℓ′ : Level

record Box : Set (lsuc ℓ) where
  field
    A : Set ℓ

b : Box {lzero}
b = record { A = ℕ }

record Tagged (A : Set ℓ) : Set (ℓ ⊔ lsuc ℓ′) where
  field
    Tag : Set ℓ′
    value : A

t : Tagged {ℓ′ = lzero} ℕ
t = record { Tag = ℕ ; value = 0 }

e : Box.A b ≡ ℕ
e = refl
|});
  it "should ensure that a parameter's variables are its own" (fun () ->
      (* [g] has a type of its own, [Y → X] here, as in a signature. *)
      accepts
        {|
Inverse : {X Y : Set} → (X → Y) → (Y → X) → Set
Inverse {X} f g = (x : X) → g (f x) ≡ x

variable
  X Y : Set
  f g : X → Y

record Inv {f : X → Y} (r : Inverse f g) : Set where
  field
    back : Y → X

id : {A : Set} → A → A
id a = a

i : Inv {X = Bool} {Y = Bool} {g = id} {f = id} (λ x → refl)
i = record { back = λ x → x }
|});
  it "should type a parameter written without a type from the fields" (fun () ->
      accepts
        {|
record Holder (A : Set) a : Set where
  field
    get : A
    same : get ≡ a
h : Holder ℕ 3
h = record { get = 3 ; same = refl }
|};
      rejects "record Loose a : Set₁ where\n  field\n    x : Set\n" "unsolved");
  it "should infer an open parameter sort from a field bounded by Set"
    (fun () ->
      let box sort =
        Printf.sprintf "record Box A : %s where\n  field value : A\n" sort
      in
      accepts
        (box "Set"
       ^ {|
record Relation A (_≈_ : A → A → Set) : Set where
  field reflexive : ∀ {x : A} → x ≈ x

boxed : Box ℕ
boxed = record { value = 2 }

value : Box.value boxed ≡ 2
value = refl
|}
        );
      rejects (box "Set₁") "unsolved metavariable";
      rejects ~options:"{-# OPTIONS --prop #-}\n" (box "Set")
        "unsolved metavariable");
  it "should ensure that the constructor is not in scope inside its record"
    (fun () ->
      rejects
        {|
record Pair′ (A B : Set) : Set where
  constructor _,′_
  field
    fst′ : A
    snd′ : B
  swap : Pair′ B A
  swap = snd′ ,′ fst′
|}
        "is not a function type, but it is applied";
      accepts
        {|
record Pair′ (A B : Set) : Set where
  constructor _,′_
  field
    fst′ : A
    snd′ : B
  swap : Pair′ B A
  swap = record { fst′ = snd′ ; snd′ = fst′ }
a : Pair′.swap (1 ,′ true) ≡ (true ,′ 1)
a = refl
|});
  it "should ensure that a coinductive record has no eta" (fun () ->
      let loop =
        "record Loop : Set where\n\
        \  coinductive\n\
        \  eta-equality\n\
        \  constructor delay\n\
        \  field\n\
        \    force : Loop\n\
         open Loop\n"
      in
      (* Agda ignores the directive, with a warning. *)
      rejects
        (loop ^ "eta : (l : Loop) → l ≡ delay (force l)\neta l = refl\n")
        "!=";
      accepts
        (loop
       ^ "{-# ETA Loop #-}\n\
          eta : (l : Loop) → l ≡ delay (force l)\n\
          eta l = refl\n");
      rejects ~options:"{-# OPTIONS --safe #-}\n"
        (loop ^ "{-# ETA Loop #-}\n")
        "Cannot use ETA pragma with safe flag.");
  it "should name a record's constructor as R.constructor" (fun () ->
      (* Pinned Agda 2.8.0 accepts the expressions and the bare pattern, and
         cannot parse the applied pattern. *)
      let records =
        "record Named : Set where\n\
        \  constructor mk\n\
        \  field\n\
        \    x : ℕ\n\
         record Anon : Set where\n\
        \  field\n\
        \    y : ℕ\n"
      in
      accepts
        (records
       ^ "n : Named\n\
          n = Named.constructor 1\n\
          a : Anon\n\
          a = Anon.constructor 2\n\
          same : Anon.constructor 2 ≡ record { y = 2 }\n\
          same = refl\n");
      rejects
        (records ^ "get : Anon → ℕ\nget (Anon.constructor k) = k\n")
        "could not parse the left-hand side";
      rejects
        (records ^ "get : Anon → ℕ\nget Anon.constructor = 0\n")
        "too few arguments in a constructor pattern");
  it "should ensure that unsupported record features are named" (fun () ->
      rejects "record R where\n  field\n    n : ℕ\n"
        "the record R has no signature";
      rejects "record R : Set\nx : ℕ\nx = 0\n" "missing definition of R")

(* Generated records with each eta setting, compared with pinned Agda
   2.8.0. *)
let () =
  describe "record eta differential" @@ fun it ->
  (* A linear congruential generator, so the cases do not depend on the
     standard library's [Random]. *)
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let choose state list = List.nth list (pick state (List.length list)) in
  let value = function "ℕ" -> "zero" | "Bool" -> "true" | _ -> "(λ n → n)" in
  (* One record with zero to two fields, some irrelevant, under one of the
     eta settings and record kinds, then one or two uses: eta expansion,
     equality of any two values, matching by the constructor or a record
     pattern, a definition by copatterns, record update, and constructor
     arguments that differ in an irrelevant field. *)
  let generate state =
    let fields = pick state 3 in
    let types =
      Array.init fields (fun _ -> choose state [ "ℕ"; "Bool"; "(ℕ → ℕ)" ])
    in
    let irrelevant = Array.init fields (fun _ -> pick state 5 = 0) in
    let any_irrelevant = Array.exists Fun.id irrelevant in
    let named = pick state 4 <> 0 in
    let directive =
      choose state
        [
          "";
          "";
          "  eta-equality\n";
          "  no-eta-equality\n";
          "  no-eta-equality\n  pattern\n";
          "  pattern\n";
          "  inductive\n";
          "  coinductive\n";
        ]
    in
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    add "record R : Set where\n";
    add directive;
    if named then add "  constructor mk\n";
    if fields > 0 then (
      add "  field\n";
      for i = 0 to fields - 1 do
        add
          (Printf.sprintf "    %sf%d : %s\n"
             (if irrelevant.(i) then "." else "")
             i types.(i))
      done);
    add "open R\n";
    let field_list f = String.concat "; " (List.init fields f) in
    let build values =
      if named then
        String.concat " " ("mk" :: List.init fields values) |> fun s ->
        if fields = 0 then "mk" else "(" ^ s ^ ")"
      else
        "record { "
        ^ field_list (fun i -> Printf.sprintf "f%d = %s" i (values i))
        ^ " }"
    in
    let pattern names =
      if named then
        if fields = 0 then "mk"
        else "(" ^ String.concat " " ("mk" :: List.init fields names) ^ ")"
      else
        "record { "
        ^ field_list (fun i -> Printf.sprintf "f%d = %s" i (names i))
        ^ " }"
    in
    let uses = 1 + pick state 2 in
    for u = 0 to uses - 1 do
      match pick state 7 with
      | 0 when not any_irrelevant ->
          add
            (Printf.sprintf "t%d : (x : R) → x ≡ %s\nt%d x = refl\n" u
               (build (fun i -> Printf.sprintf "(f%d x)" i))
               u)
      | 0 | 1 ->
          add (Printf.sprintf "t%d : (x y : R) → x ≡ y\nt%d x y = refl\n" u u)
      | 2 when fields > 0 ->
          let lemma = (not irrelevant.(0)) && pick state 2 = 0 in
          add
            (Printf.sprintf "get%d : R → %s\nget%d %s = a0\n" u types.(0) u
               (pattern (fun i -> if i = 0 then "a0" else "_")));
          if lemma then
            add
              (Printf.sprintf "t%d : (x : R) → get%d x ≡ f0 x\nt%d x = refl\n" u
                 u u)
      | 2 | 3 ->
          add (Printf.sprintf "g%d : ℕ → R\n" u);
          if fields = 0 then
            add (Printf.sprintf "g%d n = %s\n" u (build (fun _ -> "")))
          else
            for i = 0 to fields - 1 do
              add (Printf.sprintf "f%d (g%d n) = %s\n" i u (value types.(i)))
            done;
          if pick state 2 = 0 then
            add
              (Printf.sprintf "t%d : g%d zero ≡ %s\nt%d = refl\n" u u
                 (build (fun i -> value types.(i)))
                 u)
      | 4 when fields > 0 && not irrelevant.(0) ->
          add
            (Printf.sprintf
               "u%d : R → R\n\
                u%d x = record x { f0 = %s }\n\
                t%d : (x : R) → f0 (u%d x) ≡ %s\n\
                t%d x = refl\n"
               u u
               (value types.(0))
               u u
               (value types.(0))
               u);
          if pick state 2 = 0 then
            add
              (Printf.sprintf
                 "s%d : (x : R) → record x { f0 = f0 x } ≡ x\ns%d x = refl\n" u
                 u)
      | 5 when fields > 0 ->
          let last = fields - 1 in
          let binders =
            String.concat " "
              (List.init fields (fun i -> "a" ^ string_of_int i))
          in
          add
            (Printf.sprintf
               "t%d : (%s : ℕ) .(b c : %s) → %s ≡ %s\nt%d %s b c = refl\n" u
               binders types.(last)
               (build (fun i -> if i = last then "b" else value types.(i)))
               (build (fun i -> if i = last then "c" else value types.(i)))
               u binders)
      | _ ->
          add
            (Printf.sprintf "h%d : R → R\nh%d = λ { %s → %s }\n" u u
               (pattern (fun i -> "a" ^ string_of_int i))
               (build (fun i -> "a" ^ string_of_int i)))
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "R%d" i, generate state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 2, in order:
     [A]ccepted or [R]ejected. The rejections are UnequalTerms,
     VariableIsIrrelevant, SplitOnNonEtaRecord, SplitOnCoinductive,
     ComatchingDisabledForRecord, and ProjectionIsIrrelevant, and agx agrees
     on every case. *)
  let agda =
    "ARAAAARRRRRRAAARAAAARRAARAARRAAAAARARAARARAARRAARRRRRARAAARRRAAARAAARRRRRRRAARRRARAARARRARAARARRAAAARAARARRRRARRRARARRAARAAAARAARARRARARAAAAARAAAAAARRRRRARARRARRRRRARRRRAAARARARAARAAAARRARARRRAAAAARRAARARARAARARARAARRRARRRARAAAAARAAAAARARARAAARAAAARRAARARARRAARRARRRARARRRAARARAAARAAAARAARAAAAAARRRAAARARRARRARRRRAARRRRARRARAAARAARRARRRRRRRRAARRRRRARAAAARRAAARAAAAARARAARRRRRAARRAAARARAARAARRAAAAARAAAARRAAAAAARAARRARRAAARARRRAARAARRRARRRRRRAARRRRAAARARRRARRARRAAARARRARRRRARRARAARARARARARAARARRARARRAARRARARRARRRRRRAARRAARAAARARRAAAAAARRRRRAARARAARAAARAAARRAAARARAARAARRRAAAAAAARARARRARAAARARRRAAARAAAAARRAAARRRARAAARRRAAARAARAAARARARARAARAAARAARARAAARRARAAAAAAARRRARRRRARAARRRARARRARARRRRRAAAARARAAAAARARARAAAARRRAAAAARARRRARRARRARRAAARRAARAAAARARAARARRAARARAAAAAAAAARAARAAAAARRAARRRAAARRAARAAAAAARRRARRRARRRAARARRAARRAAAARRAAARRRRAARARAARRRRRAAARAAAAARARRRRRRAAARAARAAAAAARRAAARAARRRAARRRARRRRARAAARAAARAAAARAARRARARRARRRARARARRRARRAARRRRRRRRAARRRARARAAARRAARRRRRRRAARAARARARAAAAAARAARARRRRARAAAARARAARAAAAAAAAARARRARARRARAARRARRARARRARRRRARARARARAAARRAAAAARRRARAAAARRRRRAARAARAAARRAARAARAARRARRRARRAAAAAARARRRRAARRARARRARARRAAARRRAARARRARARARRRRARAAARRARAARAARARRARAARRRARAARAAARARARRRAAAAARARRRRRAAAAARARARRAAAAARRRRAAAARRARARRRARAARRARARAARRRARRAARRAARARAARAAARRAARRRRRAAAAARAAAARAARRRRRARARAARRARAAARAAAARARRRRAARRARRRRAAAAAAARAAARRRRRAARARARRAARAAAAARRAARAARRARRAARARAAAARARRARAAARARRRAAAARRAARARARRAAAAARARARAAARRAAARARRRRARRAARARAARRRRAAARAARRRAARRRRRAAARRAAARRAAARRRRARAARAARARRRRAAARAAARRARAAAAARRAAARRRRARRRRAARAAARRARRARAAARAARRRARAAARARRAARAAAARRRAAAAARARRARAAAAARRARRRARRRRAAARRAAARARARRARRRARRRRARRAARARAARAARAARAARRRARAAAAARRAAARRARRAARARARARRARRRAARARARRAARAARRAARRRRAAAARAARRARAAARRRARRAAAAARRARARRRRAARRRAAAARARRRRAARARARRRARAARARAARAARRRAAARAAAAAAARRRARARAAAAAARAARARARRRAARRRAAAARARRRRRARRRRARRRARARARRRRARRAARARRRRRAARARRRRARRAAARARARRRARRAAAARRRRAARRARRAARRRRARAARRAAAAAAARAAARRARARRARRRRRRAAARRARRARAAARAARAAARRAARRAARRAARRAAARRRARARRAARRRAAARRRRRAAAARAARRARARRRAARRARARRAAARARAARARAAARRAAAAARRAAAAAARARAAAAAAARAAAARRARRARAARRRARARARRRRRARAAAARRRRRRARRARAAAAAAAAAAAARAAAARAAARRRARARRRRAARRARAARAAAAAAARARRAAAAAAAAAARRRRRAARARAAARARAAAARRRARAAARRARARARRAARAARRAARAARARAAARRARAAAAARRARAAARAARAARRRAAARAAAAARAARARARAARRRAAARRRAARAAARRARRAAAAAAARRARRRAARRAAARRRAARARRAARAAARARAARRARARRARARRAARAAARARAARARAAARRAARAAARARARRRARRAAAARRAARAARARARAARRAAARARARRRAAAARRAARARAARRARAARARRAAAARAAAAAAARAAARAAAARARAARAARARRAARRRRARARAAARRARAARRARRARRAARRAAARARRAARAARAAARAARRRARRRARARARRRRARAAAARRAAARARARRARRRRRRARARRRARRAARRRRAARAAARAAARAAAAARRRRARARRRRRAARARRRRRARRRRRAARRRRAAARAARAAARAAAAARARARRRARRAAAAARARRRAAARAAARRRRRRAARAAAARARARARAAAAARRARRRARRARAARARRAAARAAARAAAARARRRRRRARAAARARAARRRARAAARRARAARARRARAARAARARRRAAARARRRARAAAAARRARRRRRRRRRARRAAAAAARRAAARRARRAARAARRARARARARAAAAARARRARRAAAAARAARRRRRARARAARRAARRRARRRRARRARAAARRRAARRRAARARRARARAARRRRRARARAARRRAARRAARRRAAAAARRARAARRRRAAAAAAAAAARRARAAARARAARRAARRAAARRARARARRRAAAAAAAARRRRRAARARARAAAAARAARAAAAAARAAARRRRRRAAARAARRAAAR"
  in
  it "should decide generated record uses as pinned Agda does" (fun () ->
      let cases = cases 2 3000 in
      Test.equal_string ~expected:"978cd976b6f8aba96b5cad1202b99481"
        (Digest.to_hex
           (Digest.string (String.concat "\000" (List.map snd cases))));
      let disagree = ref [] in
      List.iteri
        (fun i (name, body) ->
          let actual = verdict name body in
          if actual <> agda.[i] then
            disagree :=
              Printf.sprintf "R%d: agx %c, Agda %c\n%s" i actual agda.[i] body
              :: !disagree)
        cases;
      match List.rev !disagree with
      | [] -> ()
      | first :: _ as all ->
          Test.failf "%d cases disagree; the first:\n%s" (List.length all) first);
  match Sys.getenv_opt "AGX_RECORDS_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_RECORDS_SEED") in
          let count = int_of_string (Sys.getenv "AGX_RECORDS_COUNT") in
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
