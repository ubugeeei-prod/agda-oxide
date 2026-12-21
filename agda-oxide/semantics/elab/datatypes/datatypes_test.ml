let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "datatypes" @@ fun it ->
  let cubical =
    {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data T (A : Set) : Set where
  point : A → T A
|}
  in
  let square = cubical ^ "  squash : (x y : T A) (p q : x ≡ y) → p ≡ q\n" in
  Datatype_paths_test.register ~cubical it;
  Datatype_faces_test.register ~cubical ~square it;
  Datatype_cubes_test.register ~cubical it;
  Datatype_erasure_test.register it;
  Datatype_headers_test.register it;
  let section =
    {|module _ (A : Set) where
  data Expr : Set where
    leaf : A → Expr
    pair : Expr → Expr → Expr
|}
  in
  it "should specialize a constructor module under a fresh record binder"
    (fun () ->
      accepts
        (section
       ^ {|record Q : Set₁ where
  field carrier : Set
  T : Set
  T = Expr carrier
  open Expr T public
one : (X : Q) → Q.T X → Expr (Q.T X)
one X = Q.leaf {X}
|}
        );
      let specialized = section ^ "module B = Expr Bool\n" in
      accepts (specialized ^ "ok : Expr Bool\nok = B.leaf true\n");
      rejects (specialized ^ "bad : Expr ℕ\nbad = B.leaf zero\n") "!=<";
      rejects
        (specialized ^ "open B public\nbad : Expr Bool\nbad = leaf true\n")
        "cannot resolve overloaded constructors");
  it "should retain fixed parameters through aliases and partial applications"
    (fun () ->
      rejects
        (section
       ^ {|module E = Expr
module B = E Bool
bad : Expr ℕ
bad = B.leaf zero
|})
        "!=<";
      let partial =
        {|module N (A B : Set) where
  data D : Set where
    con : A → B → D
module M = N.D Bool
module X = M ℕ
|}
      in
      accepts (partial ^ "ok : N.D Bool ℕ\nok = X.con true zero\n");
      rejects (partial ^ "bad : N.D ℕ ℕ\nbad = X.con zero zero\n") "!=<");
  it "should leave datatype parameters outside the module telescope" (fun () ->
      let own =
        {|module N (A : Set) where
  data D (B : Set) : Set where
    con : A → B → D B
|}
      in
      accepts
        (own ^ "module X = N.D Bool\nok : N.D Bool ℕ\nok = X.con true zero\n");
      rejects (own ^ "module X = N.D Bool ℕ\n") "the module takes 1 argument";
      rejects (section ^ "module E = Expr true\n") "!=<";
      rejects (section ^ "module E = Expr _\n") "unsolved");
  it "should check hidden parameters in a constructor module application"
    (fun () ->
      let hidden =
        {|module _ {A : Set} (x : A) where
  data T : Set where
    pt : T
|}
      in
      accepts (hidden ^ "module X = T true\nok : T true\nok = X.pt\n");
      rejects (hidden ^ "module X = T {Bool} zero\n") "!=<");
  it "should require the instance of a constructor module" (fun () ->
      let source =
        {|module _ (b : Bool) where
  data Tagged : Set where
    mk : Tagged
module I = Tagged {{...}}
|}
      in
      let default = source ^ "instance\n  flag : Bool\n  flag = true\n" in
      accepts (default ^ "ok : Tagged true\nok = I.mk\n");
      accepts (source ^ "ok : Tagged true\nok = I.mk {{true}}\n");
      rejects (source ^ "bad : Tagged true\nbad = I.mk\n") "No instance";
      rejects (default ^ "bad : Tagged false\nbad = I.mk\n") "false != true";
      rejects
        (section
       ^ "module I = Expr {{...}}\nbad : Expr Bool\nbad = I.leaf true\n")
        "instance search needs a goal");
  it "should retain the visibility of a constructor module" (fun () ->
      rejects
        {|module N (A : Set) where
  private
    data Hidden : Set where
      ctor : Hidden
module H = N.Hidden Bool
|}
        "no module N.Hidden";
      rejects
        {|module N (A : Set) where
  abstract
    data D : Set where
      con : A → D
module M = N.D Bool
bad : N.D Bool
bad = M.con true
|}
        "is abstract");
  it "should check a constructor universe after a mutual field alias is known"
    (fun () ->
      let source field =
        "mutual\n  data Outer : Set where\n    wrap : Inner → Outer\n  Inner = "
        ^ field ^ "\n"
      in
      accepts (source "ℕ" ^ "witness : Outer\nwitness = wrap zero\n");
      rejects (source "Set") "does not fit in the universe";
      rejects (source "_") "unsolved";
      rejects (source "ℕ" ^ "witness : Outer\nwitness = wrap true\n") "!=<");
  let constructors_must_fit_the_datatype's_universe () =
    rejects "data D : Set where\n  c : Set → D\n"
      "does not fit in the universe of its datatype";
    rejects
      {|
open import Agda.Primitive using (Level; lsuc)
data D {a} (A : Set a) : Set a where
  c : Set a → D A
|}
      "does not fit in the universe of its datatype";
    (* A parameter is not stored, so its own level does not count. *)
    accepts "data D (A : Set₁) : Set where\n  c : D A\n"
  in
  it "should make generalized indices hidden constructor fields" (fun () ->
      accepts
        {|
private
  variable
    n : ℕ

data Bounded : ℕ → Set where
  first : Bounded (suc n)
  next : Bounded n → Bounded (suc n)

value : Bounded n → ℕ
value first = 0
value (next i) = suc (value i)

two : Bounded 3
two = next (next first)

explicit-index : value (next (first {n = 0})) ≡ 1
explicit-index = refl

recursive-value : value two ≡ 2
recursive-value = refl

data Fixed (n : ℕ) : ℕ → Set where
  same : Fixed n n

fixed : (k : ℕ) → Fixed k k
fixed k = same
|});
  it "should generalize variables in index domains after the parameters"
    (fun () ->
      accepts
        {|
data Vec (A : Set) : ℕ → Set where
  [] : Vec A 0
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

variable n : ℕ

data Witness (A : Set) : Vec A n → Set where
  empty : Witness A []
  step : ∀ {x} {xs : Vec A n} → Witness A xs → Witness A (x ∷ xs)

witness : Witness ℕ {n = 1} (0 ∷ [])
witness = step empty

length : {A : Set} {xs : Vec A n} → Witness A xs → ℕ
length empty = 0
length (step rest) = suc (length rest)

witness-length : length witness ≡ 1
witness-length = refl
|});
  it "should reject a generalized index in the datatype's sort" (fun () ->
      rejects
        {|
open import Agda.Primitive using (Level)
variable ℓ : Level
data Bad : ℕ → Set ℓ where
  bad : Bad {ℓ = ℓ} 0
|}
        "the sort of a datatype cannot depend on its indices");
  it "should check the target, parameters, and sort after generalization"
    (fun () ->
      rejects
        {|
variable n : ℕ
data Bad (m : ℕ) : ℕ → Set where
  pack : Bad n 0
|}
        "declared parameters";
      rejects {|
variable T : Set
data Small : Set where
  pack : T → Small
|}
        "does not fit in the universe of its datatype";
      rejects
        {|
variable n : ℕ
data Other : ℕ → Set where
data Bad : ℕ → Set where
  pack : Other n
|}
        "a constructor must build Bad, not");
  it "should ensure that a constructor must build its datatype" (fun () ->
      rejects "data D : Set where\n  c : ℕ\n" "a constructor must build D, not";
      rejects "data D : Set where\n  c : D → ℕ\n"
        "a constructor must build D, not";
      rejects "data D : Set where\n  c : D\n  c : D\n" "duplicate constructor c";
      rejects "data D : Set where\n  c = 0\n" "only constructor signatures");
  it "should ensure that a datatype lives in a sort" (fun () ->
      rejects "data D : ℕ where\n  c : D\n" "is not a sort";
      rejects "data D : ℕ → ℕ where\n" "is not a sort";
      accepts "data D : Set₁ where\n  c : Set → D\n";
      accepts
        {|
open import Agda.Primitive using (Level; _⊔_)
data Σ {a b} (A : Set a) (B : A → Set b) : Set (a ⊔ b) where
  _,_ : (x : A) → B x → Σ A B
|});
  it "should ensure that constructors must fit the datatype's universe"
    constructors_must_fit_the_datatype's_universe;
  it "should invert linear size successors without deleting other equations"
    (fun () ->
      let options = "{-# OPTIONS --cubical-compatible --sized-types #-}\n" in
      let family ?(pre = "") ?(indices = "Size") target =
        "open import Agda.Builtin.Size\n" ^ pre ^ "data D : " ^ indices
        ^ " → Set where\n  ctor : ∀ {i : Size} → Bool → D " ^ target ^ "\n"
      in
      let injective =
        "test : ∀ {i} (x y : Bool) → ctor {i} x ≡ ctor {i} y → x ≡ y\n\
         test x .x refl = refl\n"
      in
      List.iter
        (fun target -> accepts ~options (family target ^ injective))
        [ "i"; "(↑ i)"; "(↑ (↑ i))" ];
      List.iter
        (fun source -> rejects ~options (source ^ injective) "i = i without K")
        [
          family "∞";
          family ~indices:"Size → Size" "(↑ i) (↑ i)";
          family ~pre:"postulate F : Size → Size\n" "(F i)";
        ];
      rejects ~options
        (family "(↑ i)"
       ^ "test : ∀ {i} {x : Bool} → ctor {i} x ≡ ctor {i} x → x ≡ x\n\
          test refl = refl\n")
        "x = x without K");
  it "should keep index types inside the datatype's sort without K" (fun () ->
      let without_k = "{-# OPTIONS --without-K #-}\n" in
      let small_equality =
        {|
data _≡₀_ {ℓ} {A : Set ℓ} (x : A) : A → Set where
  refl : x ≡₀ x
|}
      in
      rejects ~options:without_k small_equality
        "without K, the index A of sort Set ℓ does not fit in the datatype's \
         sort Set";
      accepts small_equality;
      rejects ~options:"{-# OPTIONS --cubical-compatible #-}\n"
        "data Small : Set → Set where\n"
        "without K, the index Set of sort Set₁ does not fit";
      accepts ~options:without_k
        {|
open import Agda.Primitive using (Level; lsuc; _⊔_)
data _≡ˡ_ {ℓ} {A : Set ℓ} (x : A) : A → Set ℓ where
  refl : x ≡ˡ x
data Lifted : Level → Set where
  lifted : ∀ {ℓ} → Lifted ℓ
data Joined {a b} {A : Set a} : A → Set (a ⊔ b) where
data Large : Set → Set₁ where
  large : Large ℕ
data Vec (A : Set) : ℕ → Set where
  [] : Vec A zero
|});
  (* Conformance with LevelNormalCompleteness in core/unify.agda (records
     0465 and 0480): on normal levels the index rule admits exactly the
     sorts below the data sort in every environment, including sorts with
     two variables or a variable and a constant. *)
  it "should fit index sorts with several variables as the level order model"
    (fun () ->
      let without_k =
        "{-# OPTIONS --without-K #-}\n\
         open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)\n"
      in
      accepts ~options:without_k
        {|
data Swapped {a b} {A : Set (a ⊔ b)} (x : A) : A → Set (b ⊔ a) where
  same : Swapped x x
data Raised {a} {A : Set (a ⊔ lsuc lzero)} (x : A)
  : A → Set (a ⊔ lsuc (lsuc lzero)) where
  same : Raised x x
data Shifted {a b} {A : Set (a ⊔ b)} (x : A) : A → Set (lsuc a ⊔ b) where
  same : Shifted x x
|};
      rejects ~options:without_k
        {|
data Lowered {a} {A : Set (a ⊔ lsuc (lsuc lzero))} (x : A)
  : A → Set (a ⊔ lsuc lzero) where
|}
        "does not fit in the datatype's sort";
      rejects ~options:without_k
        "data Dropped {a b} {A : Set (a ⊔ b)} (x : A) : A → Set a where\n"
        "does not fit in the datatype's sort");
  it "should ensure that a signature can precede the constructors" (fun () ->
      accepts
        {|
data Tree : Set
data Forest : Set
data Tree where
  node : Forest → Tree
data Forest where
  nil : Forest
  cons : Tree → Forest → Forest
size : Tree → ℕ
sizes : Forest → ℕ
size (node f) = suc (sizes f)
sizes nil = 0
sizes (cons t f) = size t + sizes f
|};
      rejects "data D where\n  c : D\n" "the datatype D has no signature";
      rejects "data D : Set\nx : ℕ\nx = 0\n" "missing definition of D";
      rejects {|
data D (A : Set) : Set
data D A B where
  c : D A
|}
        "too many parameters";
      rejects "data D (A : Set) : Set\ndata D (A : Set) where\n  c : D A\n"
        "unexpected type signature for parameter A";
      rejects
        "record R (A : Set) : Set\nrecord R (A : Set) where\n  field x : A\n"
        "unexpected type signature for parameter A";
      rejects "data D (A : Set) : Set\ndata D .A where\n  c : D A\n"
        "unexpected modality annotation in parameter A";
      accepts
        "data D (A : Set) : Set\n\
         data D A where\n\
        \  c : A → D A\n\
         record R (A : Set) : Set\n\
         record R A where\n\
        \  field x : A\n";
      (* The definition binds only the parameters its header names, under
         any name or [_], and must name each. Pinned Agda 2.8.0 reports
         ExpectedBindingForParameter, or NotInScope first where the body
         uses the declared name. *)
      accepts
        "data D (A : Set) : Set\n\
         data D B where\n\
        \  c : B → D B\n\
         data E (A : Set) : Set\n\
         data E _ where\n\
        \  c : ℕ → E _\n\
         data H {a} (A : Set a) : Set a\n\
         data H A where\n\
        \  c : A → H A\n\
         record R (A : Set) : Set\n\
         record R B where\n\
        \  field x : B\n";
      List.iter
        (fun source ->
          rejects source
            "[ExpectedBindingForParameter] Expected binding for parameter A : \
             Set")
        [
          "data D (A : Set) : Set\ndata D where\n  c : D A\n";
          "data D (A : Set) : Set\ndata D where\n  c : D ℕ\n";
          "record R (A : Set) : Set\nrecord R where\n  field x : A\n";
          "data D (B A : Set) : Set\ndata D B where\n  c : D B B\n";
          "data D {B : Set} (A : Set) : Set\ndata D {B} where\n  c : D ℕ\n";
        ];
      rejects "data D {A : Set} : Set\ndata D where\n  c : D {A}\n"
        "not in scope: A";
      rejects "data D (A : Set) : Set\ndata D _ where\n  c : D A\n"
        "not in scope: A");
  it "should ensure that an empty datatype has no constructors" (fun () ->
      accepts
        {|
data Empty : Set where
absurd : {A : Set} → Empty → A
absurd ()
|});
  it "should fit Prop constructors as Set and Prop fields as Prop" (fun () ->
      let prop = "{-# OPTIONS --prop #-}\n" in
      accepts ~options:prop
        {|
data Squash {ℓ} (A : Set ℓ) : Prop ℓ where
  squash : A → Squash A

record Fin (n : ℕ) : Set where
  constructor fin
  field
    value : ℕ
    bound : Squash (value ≡ value)

fins-equal : (p q : Squash (0 ≡ 0)) → fin {1} 0 p ≡ fin 0 q
fins-equal p q = refl
|};
      rejects ~options:prop "data Big : Prop where\n  big : Set → Big\n"
        "this constructor does not fit in the universe of its datatype";
      rejects ~options:prop "record R : Prop where\n  field n : ℕ\n"
        "a field does not fit in the universe of its record";
      rejects ~options:prop "P : Set\nP = Prop\n" "Set₁ !=< Set";
      rejects "data D : Agda.Primitive.Prop where\n" "Prop is disabled");
  it "should name every Prop sort and place it in the hierarchy" (fun () ->
      let prop = "{-# OPTIONS --prop #-}\n" in
      accepts ~options:prop
        {|
open import Agda.Primitive

p0 : Set₁
p0 = Prop

p1 : Set₂
p1 = Prop₁

pω : Setω₁
pω = Propω

pω₁ : Setω₂
pω₁ = Propω₁

sω₁ : Setω₂
sω₁ = Setω₁

proofs : Propω
proofs = ∀ {ℓ} → (P : Prop ℓ) → P → P

data Empty : Prop where

apply : (ℕ → Empty) → ℕ → Empty
apply f n = f n

record Wrap : Set where
  constructor wrap
  field
    value : ℕ
    proof : value ≡ value → Empty

unwrap : (w : Wrap) → Wrap.value w ≡ Wrap.value w → Empty
unwrap w = Wrap.proof w
|};
      rejects ~options:prop
        "open import Agda.Primitive\nP : Propω\nP = ∀ {ℓ} → Prop (lsuc ℓ)\n"
        "Setω !=< Propω";
      rejects "open import Agda.Primitive\nX : Setω₁\nX = Propω\n"
        "Prop is disabled";
      rejects "open import Agda.Primitive\nX : Set₂\nX = Prop₁\n"
        "Prop is disabled";
      rejects "open import Agda.Primitive\nX : Set₁\nX = Prop\n"
        "Prop is disabled")
