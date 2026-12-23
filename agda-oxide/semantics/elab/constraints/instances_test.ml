let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  Test.describe "instances" @@ fun it ->
  Instances_witness_test.register it;
  Instances_order_test.register it;
  it "should index a nested instance after its module is applied" (fun () ->
      let source = Instances_class_sources_test.nested in
      let opening = "open At B" in
      accepts ~bare:true (source opening);
      accepts ~bare:true (source "open At B renaming (chosen to use)");
      let absent input =
        rejects ~bare:true input "No instance of type Identity B"
      in
      absent (source "");
      absent (source "open At B hiding (chosen)");
      absent (source ~decl:"" opening);
      absent (source ~target:"A" opening));
  it "should rank a singleton above a dependent pair at a fixed path type"
    (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source single pair expected =
        Printf.sprintf
          {|open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
record C {u} (A : Set u) : Set u where
  field tag : Nat
open C ⦃ ... ⦄
instance
  single : ∀ {u} {A : Set u} {a : A} → C (Σ A (λ x → a ≡ x))
  single .C.tag = 1
%s  pair : ∀ {u v} {A : Set u} {B : A → Set v} → ⦃ C A ⦄ → ⦃ {a : A} → C (B a) ⦄ → C (Σ A B)
  pair .C.tag = 0
%sget : ∀ {u} (A : Set u) (a : A) → Nat
get A a = tag {A = Σ A (λ x → a ≡ x)}
chosen : ∀ {u} (A : Set u) a → get A a ≡ %d
chosen A a _ = 1
|}
          single pair expected
      in
      let single = "  {-# OVERLAPPING single #-}\n" in
      let pair = "  {-# OVERLAPPABLE pair #-}\n" in
      accepts ~bare:true ~options (source single pair 1);
      accepts ~bare:true ~options (source "" pair 1);
      accepts ~bare:true ~options (source single "" 1);
      rejects ~bare:true ~options (source "" "" 1) "candidates single, pair";
      rejects ~bare:true ~options (source single pair 0) "endpoint i1");
  it "should rank incoherent candidates with private blockers for a fixed goal"
    (fun () ->
      let source pragma expected =
        {|open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data X : Set where
  x : X
data Y : Set where
  y : Y
F : Nat → Set
F zero = X → X
F (suc _) = Y → Y
record C (A : Set) : Set where
  field tag : Nat
open C ⦃ ... ⦄
instance
  alt : ∀ {n} → C (F n)
  alt .C.tag = 0
|}
        ^ pragma
        ^ {|  concrete : C ({_ : X} → X)
  concrete .C.tag = 1
get : Nat
get = tag {A = {_ : X} → X}
chosen : get ≡ |}
        ^ expected ^ "\nchosen = refl\n"
      in
      let incoherent = "  {-# INCOHERENT alt #-}\n" in
      accepts ~bare:true (source incoherent "1");
      rejects ~bare:true (source "" "1") "candidates alt, concrete";
      rejects ~bare:true (source incoherent "0") "1 ≡ 1 !=< 1 ≡ 0");
  Instances_levels_test.register it;
  it "should infer witnesses through a projected datatype notation" (fun () ->
      let source second =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
record PairNotation : Set₁ where
  field pair : (A : Set) → (A → Set) → Set
open PairNotation ⦃ ... ⦄
instance
  pairs : PairNotation
  pairs .pair A = Σ A
H : Nat → Set → Set
H 0 A = pair A (λ _ → A)
H (suc n) A = A → A
record Witness (n : Nat) (A : Set) : Set where
  no-eta-equality
  field run : H n A
open Witness
ev : {A : Set} (n : Nat) ⦃ x : Witness n A ⦄ → H n A
ev n ⦃ x ⦄ = run x
postulate join : {A B : Set} (n : Nat) → H n A → H n B → H n (Σ A (λ _ → B))
test : {n : Nat} {A B : Set} → ⦃ a : Witness n A ⦄ → %sWitness n (Σ A (λ _ → B))
test .run = join _ (ev _) (ev _)
|}
          second
      in
      accepts ~bare:true (source "⦃ b : Witness n B ⦄ → ");
      rejects ~bare:true (source "") "No instance of type Witness");
  it "should retain blocked maps until a clause determines the family"
    (fun () ->
      let source extra proof =
        Printf.sprintf
          {|
data Eq {A : Set} (x : A) : A → Set where
  refl : Eq x x
record Map (A B : Set) : Set where
  field act : A → B
open Map {{...}}
postulate X Y : Set
postulate g : Y → X
record Family : Set₁ where
  field arr : X → Set
open Family
postulate
  ident : {c : Family} → {x : X} → arr c x
module _ (C : Family) (F : {x : X} → arr C x → Y) where
  instance
    mapF : {x : X} → Map (arr C x) Y
    act {{mapF}} = F
    mapG : Map Y X
    act {{mapG}} = g
%s
  postulate law : (x : X) → Eq (act (ident {C} {x})) (act (ident {C} {x}))
  test : (x : X) → Eq (act ident) (act ident)
  test x = %s
|}
          extra proof
      in
      accepts ~bare:true (source "" "law x");
      rejects ~bare:true (source "" "g") "!=<";
      rejects ~bare:true
        (source
           {|    other : {x : X} → Map (arr C x) Y
    act {{other}} = F|}
           "law x")
        "candidates mapF");
  it "should discard a local functor that contradicts a known record head"
    (fun () ->
      let source extra result =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Agda.Primitive
record Box (M : Set → Set) (A : Set) : Set where
  no-eta-equality
  field contents : M A
record Functor {b} (F : Set → Set b) : Set (lsuc b) where
  field map : ∀ {A B} → (A → B) → F A → F B
open Functor {{...}}
postulate
  instance boxMap : ∀ {M} → Functor (Box M)
%s
module _ {M F : Set → Set} {{fmap : Functor F}} {E : Set}
         (fold : F E → E) where
  test : Box M (F E) → Box M %s
  test s = map fold s
|}
          extra result
      in
      accepts ~bare:true (source "" "E");
      rejects ~bare:true (source "" "Nat") "No instance";
      rejects ~bare:true
        (source "  instance other : ∀ {M} → Functor (Box M)" "E")
        "candidates boxMap, other");
  it "should infer the level of a closed carrier before numeral trials"
    (fun () ->
      let source count value =
        let prefix =
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.FromNat using (Number; fromNat)
open import Agda.Builtin.Unit using (⊤)
instance
  numbers : Number Nat
  numbers = record { Constraint = λ _ → ⊤ ; fromNat = λ n → n }
family : Nat → Set
family zero = Nat
family (suc n) = Bool
use : (n : Nat) → family n → Bool → Bool
use n x b = b
test : Bool
test = |}
        in
        prefix
        ^ String.concat "" (List.init count (fun _ -> "use 2 true ("))
        ^ value ^ String.make count ')'
      in
      let check max_steps value =
        Check.run ~max_steps ~path:"Demo.agda"
          (Source.of_string (source 64 value))
      in
      Test.require
        (Result.is_ok (check 8_000 "true"))
        "expected a linear budget";
      Test.assert_eq ~expected:Check.Resource
        (Result.get_error (check 900 "true")).kind;
      Test.assert_eq ~expected:Check.Typing
        (Result.get_error (check 8_000 "zero")).kind);
  it "should settle a numeral before expanding equal path endpoints" (fun () ->
      let check depth target =
        let source =
          Printf.sprintf
            {|{-# OPTIONS --safe --cubical --lossy-unification #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.FromNat using (Number; fromNat)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Cubical.Path using (_≡_)
instance
  numbers : Number Nat
  numbers = record { Constraint = λ _ → ⊤ ; fromNat = λ n → n }
data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
grow : Nat → Nat → Tree
grow zero n = leaf n
grow (suc k) n = fork (grow k n) (grow k n)
f : Nat → Tree
f n = grow %d n
cong : (g : Nat → Tree) {x y : Nat} → x ≡ y → g x ≡ g y
cong g p i = g (p i)
path : (n : Nat) → n ≡ n
path n i = n
test : f 2 ≡ f %d
test = cong f (path 2)
|}
            depth target
        in
        Check.run ~max_steps:10_000 ~path:"Demo.agda" (Source.of_string source)
      in
      Test.require (Result.is_ok (check 12 2)) "expected a shared endpoint";
      Test.assert_eq ~expected:Check.Typing (Result.get_error (check 2 3)).kind);
  it "should invert the constructor computed by a numeral instance" (fun () ->
      let source constructor goal =
        Printf.sprintf
          {|open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.FromNat using (Number; fromNat)
open import Agda.Builtin.Unit using (⊤)
data Tag : Set where
  left : Nat → Tag
  right : Nat → Tag
instance
  numbers : Number Tag
  numbers = record { Constraint = λ _ → ⊤ ; fromNat = λ n → %s n }
point : Nat → Tag
point zero = 0
point (suc n) = right n
data Witness (t : Tag) : Set where
  witness : Witness t
intro : (m : Nat) → Witness (point m)
intro m = witness
%s
|}
          constructor goal
      in
      let variable = "test : (n : Nat) → Witness (point n)\ntest n = intro _"
      and concrete = "test : Witness (right zero)\ntest = intro _" in
      accepts ~bare:true (source "left" variable);
      accepts ~bare:true (source "left" concrete);
      rejects ~bare:true (source "right" concrete) "unsolved metavariable";
      rejects ~bare:true
        (source "left"
           "test : (n : Nat) → Witness (point n)\ntest n = intro zero")
        "!=<");
  let notation =
    {|open import Agda.Primitive using (Level; Setω; _⊔_)
open import Agda.Builtin.Sigma using (Σ; _,_)
record Underlying {ℓ} (T : Set ℓ) : Setω where
  field
    level : Level
    carrier : T → Set level
open Underlying ⦃ ... ⦄ using (level; carrier)
private variable
  a b c : Level
  A : Set a
  B : A → Set b
instance
  atType : Underlying (Set a)
  atType {a} .level = a
  atType .carrier x = x
record Quant {a b r} (T : Set a) ⦃ u : Underlying T ⦄ (U : Set b) (R : Set r) : Setω where
  field
    pi : (X : T) (F : carrier X → U) → R
open Quant ⦃ ... ⦄ using (pi)
instance
  quant : {T : Set a} ⦃ u : Underlying T ⦄ → Quant T (Set b) (Set (Underlying.level u ⊔ b))
  quant .Quant.pi X F = (x : carrier X) → F x
  other : ⦃ u : Underlying A ⦄ → Underlying (Σ A B)
  other ⦃ u ⦄ .level = Underlying.level u
  other .carrier (x , y) = carrier x
|}
  in
  it "should expose a nested function carrier before applying its argument"
    (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source value result =
        notation
        ^ Printf.sprintf
            {|law : {X : Set a} {Y : X → Set b} {Z : (x : X) → Y x → Set c} →
      pi (pi X Y) (λ f → pi X (λ x → Z x %s)) → X → X
law h x = %s
|}
            value result
      in
      accepts ~bare:true ~options (source "(f x)" "x");
      rejects ~bare:true ~options (source "x" "x") "!=<";
      rejects ~bare:true ~options (source "(f x)" "_") "unsolved metavariable";
      let motive value =
        notation
        ^ Printf.sprintf
            {|open import Agda.Builtin.Nat using (Nat; zero)
record R (F : Nat → Set) : Setω where
  field
    z : F zero
    elim : {w : Level} → pi (pi Nat (λ n → F n → Set w)) (λ P → P zero %s)
|}
            value
      in
      accepts ~bare:true ~options (motive "z");
      rejects ~bare:true ~options (motive "zero") "!=<");
  it "should infer a quantified field sort in either level order" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source levels index =
        notation
        ^ Printf.sprintf
            {|open import Agda.Builtin.Nat using (Nat; zero)
record R (V : ∀{ℓ} → Set ℓ → Nat → Set ℓ) : Setω where
  field
    z : ∀ {v} {A : Set v} → V A zero
    elim : {%s : Level} → pi (Set v) (λ A → pi (pi Nat (λ n → V A n → Set w))
           (λ P → pi (P zero z) (λ _ → pi Nat (λ n → pi (V A n) (λ xs → P %s xs)))))
|}
            levels index
      in
      accepts ~bare:true ~options (source "v w" "n");
      accepts ~bare:true ~options (source "w v" "n");
      rejects ~bare:true ~options (source "v w" "zero") "!=<");
  it "should let an inner quantifier determine the outer result level"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source index =
        notation
        ^ Printf.sprintf
            {|open import Agda.Builtin.Nat using (Nat; zero)
law : {X : Set a} (V : Nat → Set a) (P : (n : Nat) → V n → Set b)
    → pi Nat (λ n → pi X (λ x → pi (V n) (λ xs → P %s xs → P n xs)))
    → Nat
law _ _ _ = zero
|}
            index
      in
      accepts ~bare:true ~options (source "n");
      rejects ~bare:true ~options (source "zero") "!=<");
  it "should compare a solved instance premise with the searched witness"
    (fun () ->
      let source choices index =
        {|data Bit : Set where yes no : Bit
record Goal (i : Bit) : Set where
  no-eta-equality
  field answer : Bit
instance
  witness : Bit
  witness = yes
|}
        ^ choices
        ^ {|  derive : ⦃ i : Bit ⦄ → Goal i
  derive ⦃ i ⦄ .Goal.answer = i
read : ⦃ _ : Goal |}
        ^ index ^ {| ⦄ → Bit
read = yes
get : Bit
get = read
|}
      in
      accepts (source "" "yes");
      rejects (source "" "no") "no != yes of type Bit";
      rejects
        (source "  other : Bit\n  other = no\n" "yes")
        "candidates witness, other");
  it "should remove solved trial blockers before ranking incoherent instances"
    (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source pragma extra =
        {|open import Agda.Primitive.Cubical using (I; primINeg)
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)
record Dual {A B : Set} (R : A → B → Set) (S : B → A → Set) : Set where
  no-eta-equality
  field rev : {x : A} {y : B} → R x y → S y x
open Dual ⦃ ... ⦄ using (rev)
sym : {A : Set} {R : A → A → Set} ⦃ d : Dual R R ⦄ {x y : A} → R x y → R y x
sym = rev
open import Agda.Builtin.Unit using (⊤; tt)
instance
  alt : {A : Set} → Dual {⊤} {⊤} (λ _ _ → A) (λ _ _ → A)
  alt .rev p = p
|}
        ^ pragma
        ^ {|instance
  dual : {A : I → Set} → Dual (λ x y → PathP A x y) (λ x y → PathP (λ i → A (primINeg i)) x y)
  dual .rev p i = p (primINeg i)
|}
        ^ extra
        ^ {|ap : {A : Set} {B : A → Set} {x y : A} (f : (a : A) → B a) (p : x ≡ y)
   → PathP (λ i → B (p i)) (f x) (f y)
ap f p i = f (p i)
pick : {A : Set} {x y : A} → x ≡ y → ⊤
pick _ = tt
law : {A : Set} {x y : A} {p q : x ≡ y} → p ≡ q → ⊤
law h = pick (ap sym h)
|}
      in
      let incoherent = "  {-# INCOHERENT alt #-}\n" in
      accepts ~bare:true ~options (source incoherent "");
      rejects ~bare:true ~options (source "" "") "candidates alt, dual";
      rejects ~bare:true ~options
        (source incoherent
           {|  duplicate : {A : I → Set} → Dual (λ x y → PathP A x y) (λ x y → PathP (λ i → A (primINeg i)) x y)
  duplicate .rev p i = p (primINeg i)
|})
        "Resolve instance argument of type Dual");
  it "should resolve a binder index at a rigid written level" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source choices =
        {|open import Agda.Primitive using (Level; lsuc; lzero)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Bool using (Bool; true; false)
Apply : ∀ {u} → Bool → Set u → Set u
Apply true A = A → A
Apply false A = A
record Act (u : Level) (m : Bool) : Set (lsuc u) where
  no-eta-equality
  field act : (A : Set u) → Apply m A
open Act ⦃ ... ⦄ using (act)
private variable u : Level
instance
|}
        ^ choices ^ {|law : {A : Set u} (x : A) → act A x ≡ x
law x i = x
|}
      in
      let same = "  same : ∀ {ℓ} → Act ℓ true\n  same .act A x = x\n" in
      accepts ~bare:true ~options (source same);
      rejects ~bare:true ~options
        (source "  same : Act lzero true\n  same .act A x = x\n")
        "No instance of type Act";
      rejects ~bare:true ~options
        (source (same ^ "  other : ∀ {ℓ} → Act ℓ true\n  other .act A x = x\n"))
        "not a function type");
  it "should check projected function types at a rigid written level" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source instances =
        {|open import Agda.Primitive using (Level; lsuc; lzero)
open import Agda.Builtin.Cubical.Path using (_≡_)
record Arrow (u : Level) : Set (lsuc u) where
  field Fn : Set u → Set u
open Arrow ⦃ ... ⦄ using (Fn)
private variable u : Level
instance
|}
        ^ instances
        ^ {|law : {A : Set u} (f : Fn A) (x : A) → f x ≡ f x
law f x i = f x
|}
      in
      let polymorphic =
        {|  arrow : ∀ {ℓ} → Arrow ℓ
  arrow .Arrow.Fn A = A → A
|}
      in
      accepts ~bare:true ~options (source polymorphic);
      rejects ~bare:true ~options
        (source "  arrow : Arrow lzero\n  arrow .Arrow.Fn A = A → A\n")
        "No instance of type Arrow u";
      rejects ~bare:true ~options
        (source
           (polymorphic ^ "  other : ∀ {ℓ} → Arrow ℓ\n  other .Arrow.Fn A = A\n"))
        "is not a function type");
  it "should recover both levels of an instance for a function carrier"
    (fun () ->
      let source instances =
        {|open import Agda.Primitive using (Level)
data Bit : Set where yes no : Bit
record Arrow {a} (A : Set a) : Set a where
  field
    app : A → A
    tag : Bit
open Arrow ⦃ ... ⦄ using (app)
instance
|}
        ^ instances
        ^ {|variable
  a b : Level
  X : Set a
use : (f : X → Set b) → (x : X) → app f x → f x
use f x y = y
|}
      in
      let point =
        {|  point : ∀ {a b} {A : Set a} {B : Set b} → Arrow (A → B)
  point .Arrow.app f = f
  point .Arrow.tag = yes
|}
      in
      let same =
        {|  point : ∀ {a} {A B : Set a} → Arrow (A → B)
  point .Arrow.app f = f
  point .Arrow.tag = yes
|}
      in
      let other =
        {|  other : ∀ {a b} {A : Set a} {B : Set b} → Arrow (A → B)
  other .Arrow.app f = f
  other .Arrow.tag = no
|}
      in
      accepts ~bare:true (source point);
      accepts ~bare:true (source (same ^ other));
      rejects ~bare:true (source same) "No instance of type Arrow";
      rejects ~bare:true (source (point ^ other)) "Resolve instance argument");
  it "should recover the level of a datatype used as a function domain"
    (fun () ->
      let source parameters =
        {|open import Agda.Primitive using (Level; _⊔_)
data Pair {a b} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  pair : A → B → Pair A B
record Arrow {a} (A : Set a) : Set a where
  field app : A → A
open Arrow ⦃ ... ⦄ using (app)
instance
  point : ∀ |}
        ^ parameters
        ^ {| → Arrow (A → B)
  point .Arrow.app f = f
variable
  u v w : Level
  X : Set u
  Y : Set v
use : (f : Pair X Y → Set w) → (x : Pair X Y) → app f x → f x
use f x y = y
|}
      in
      accepts ~bare:true (source "{a b} {A : Set a} {B : Set b}");
      rejects ~bare:true
        (source "{a} {A B : Set a}")
        "No instance of type Arrow");
  it "should compare a class relation at its function type" (fun () ->
      let options =
        "{-# OPTIONS --safe --erased-cubical -Werror \
         -WnoUnsupportedIndexedMatch #-}\n"
      in
      let source relation other =
        {|open import Agda.Builtin.Cubical.Path using (_≡_)
data Bit : Set where yes no : Bit
path : (A : Set) → A → A → Set
path A x y = |}
        ^ relation
        ^ {|
record Laws {A : Set} (P : A → A → Set) : Set where
  field tag : Bit
instance
  evidence : {A : Set} → Laws (path A)
  evidence .Laws.tag = yes
|}
        ^ other
        ^ {|request : (A : Set) (P : A → A → Set) ⦃ _ : Laws P ⦄ → A → A
request A P x = x
use : (A : Set) → A → A
use A = request A _≡_
|}
      in
      accepts ~options ~bare:true (source "x ≡ y" "");
      rejects ~options ~bare:true (source "y ≡ x" "") "No instance of type Laws";
      let ambiguous =
        source "x ≡ y"
          {|  other : {A : Set} → Laws (path A)
  other .Laws.tag = no
|}
      in
      rejects ~options ~bare:true ambiguous "candidates evidence, other";
      let options =
        options ^ "{-# OPTIONS --backtracking-instance-search #-}\n"
      in
      rejects ~options ~bare:true ambiguous "candidates evidence, other");
  it "should distinguish registered sort and function keys before conversion"
    (fun () ->
      let source instances result =
        {|data Bit : Set where yes no : Bit
data D : Set₁ where
record C .(A : Set₁) : Set where
  field tag : Bit
read : (A : Set₁) ⦃ c : C A ⦄ → Bit
read A ⦃ c ⦄ = C.tag c
|}
        ^ instances ^ "\n" ^ result ^ "\n"
      in
      let register index =
        "instance\n  univ : C " ^ index ^ "\n  univ .C.tag = yes\n"
      in
      let read index = "answer : Bit\nanswer = read " ^ index in
      let arrow = "(Set → Set)" and hidden = "({T : Set} → Set)" in
      let accept instances result =
        accepts ~bare:true (source instances result)
      in
      let reject instance result =
        rejects ~bare:true
          (source (register instance) result)
          "No instance of type C"
      in
      accept (register "Set") (read "Set");
      accept (register hidden) (read hidden);
      accept (register "Set") (read arrow ^ " ⦃ univ ⦄");
      accept "" "answer : ⦃ c : C Set ⦄ → Bit\nanswer = read (Set → Set)";
      reject "Set" (read arrow);
      reject arrow (read "Set");
      reject hidden (read arrow);
      reject "D" (read arrow);
      reject "Set" "answer : (T : Set₁) → Bit\nanswer T = read T";
      reject "Set" "answer : (F : Set → Set₁) → Bit\nanswer F = read (F Bit)";
      reject "Set"
        {|record Box : Set₂ where
  field dom : Set₁
answer : (b : Box) → Bit
answer b = read (Box.dom b)|});
  it "should keep a pointwise postulated relation in ambiguity checks"
    (fun () ->
      let source =
        {|postulate R : (A : Set) → A → A → Set
data Bit : Set where yes no : Bit
path : (A : Set) → A → A → Set
path A x y = R A x y
record Laws {A : Set} (P : A → A → Set) : Set where
  field tag : Bit
instance
  evidence : {A : Set} → Laws (path A)
  evidence .Laws.tag = yes
  alt : {A : Set} → Laws (R A)
  alt .Laws.tag = no
request : (A : Set) (P : A → A → Set) ⦃ _ : Laws P ⦄ → A → A
request A P x = x
use : (A : Set) → A → A
use A = request A (R A)
|}
      in
      rejects ~bare:true source "candidates evidence, alt");
  Instances_indexed_search_test.register it;
  Instances_candidates_test.register it;
  Instances_sources_test.register it;
  Instances_constructors_test.register it;
  Instances_trials_test.register it;
  Instances_registered_fields_test.register it;
  Instances_generalized_search_test.register it
