let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should expose a projected instance before checking a constructor lambda"
    (fun () ->
      let source index =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
data D (P : Set) : Set where
  no : (P → Nat) → D P

record R : Set₁ where
  field reflect : Set → Set
open R ⦃ ... ⦄ using (reflect)
instance
  inst : R
  inst .R.reflect = D

elim : {C : Bool → Set} → (Nat → C true) → (Nat → C false) → (b : Bool) → C b
elim t f true = t zero
elim t f false = f zero

test : (b : Bool) → D ({x : Nat} → x ≡ zero → Nat)
test b =
  elim {C = λ _ → reflect ({x : Nat} → x ≡ zero → Nat)}
    (λ n → no λ d → d %srefl)
    (λ n → no λ _ → n)
    b
|}
          index
      in
      accepts ~bare:true (source "");
      rejects ~bare:true (source "{suc zero} ") "!=<");
  it "should wait for a projected record before selecting a reexported field"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source record expected =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Cubical.Path using (_≡_)
record A : Set where
  field from : Bool
record B : Set where
  field aux : A
  open A aux public
record Missing : Set where
  field lost : Bool
record D : Set where
  field from : Bool
open B
open D
record Kind (T U : Set) (R : Set₁) : Set₁ where
  field Arr : T → U → R
open Kind ⦃ ... ⦄
record G : Set₁ where
  field Ob : Set
  instance
    base : Kind Ob Ob Set
    base .Kind.Arr x y = %s
module _ (C : G) where
  open G C
  private variable x y : Ob
  postulate
    P : %s → Set
    use : ∀ {w} (e : Arr x y) (r : P (e .from)) → w ≡ true
|}
          record expected
      in
      accepts ~bare:true ~options (source "B" "Bool");
      rejects ~bare:true ~options (source "B" "Set") "Bool !=< Set";
      rejects ~bare:true ~options (source "Missing" "Bool")
        "no matching candidate");
  it "should supply the explicit record to an overloaded reexported field"
    (fun () ->
      let source ?(opened = "open Other") ?(extra = "") target =
        Printf.sprintf
          {|open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
record Inner (A : Set) : Set where
  constructor box
  field get : A
record Outer (A : Set) : Set where
  constructor outer
  field v : Inner A
  open Inner v public
record Other (A : Set) : Set where
  field get : A
module _ %s{A : Set} (s : Outer A) where
  %s
  open Outer s
  %s
|}
          extra opened target
      in
      let same = "test : A\n  test = get s" in
      accepts ~bare:true (source same);
      accepts ~bare:true (source "test : Outer A → A\n  test t = get t");
      accepts ~bare:true
        (source "test : (x : A) → get (outer (box x)) ≡ x\n  test x = refl");
      rejects ~bare:true
        (source ~extra:"{X : Set} " same)
        "no matching candidate found";
      rejects ~bare:true ~options:"{-# OPTIONS --no-projection-like #-}\n"
        (source same) "no matching candidate found";
      rejects ~bare:true (source ~opened:"" same) "is not a function type";
      rejects ~bare:true
        (source "test : A\n  test = get")
        "it is not applied to a visible argument";
      rejects ~bare:true
        (source "test : A\n  test = get zero")
        "which is not a record type");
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
