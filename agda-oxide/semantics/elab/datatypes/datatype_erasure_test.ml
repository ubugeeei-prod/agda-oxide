let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should preserve indexed constructor parameters without K" (fun () ->
      let ordinary = "{-# OPTIONS --safe --erasure --without-K #-}\n" in
      let with_k = "{-# OPTIONS --safe --erasure --with-K #-}\n" in
      let indexed =
        {|
data Tag : Set where
  t : Tag
data D (A : Set) : Tag → Set where
  box : A → D A t
test : {@0 A : Set} → A → D A t
test {A} = box {A}
|}
      in
      accepts ~bare:true ~options:with_k indexed;
      rejects ~bare:true ~options:ordinary indexed
        "Variable A is declared erased");
  it "should erase parameters of plain constructors while checking their fields"
    (fun () ->
      let options = "{-# OPTIONS --safe --erasure --without-K #-}\n" in
      let data = {|
data D (A : Set) : Set where
  box : A → D A
|} in
      accepts ~bare:true ~options
        (data
       ^ {|
test : {@0 A : Set} → A → D A
test {A} = box {A}
inferred : {@0 A : Set} → A → D A
inferred = box
|}
        );
      rejects ~bare:true ~options
        (data ^ {|
test : {@0 A : Set} → (@0 x : A) → D A
test x = box x
|})
        "Variable x is declared erased");
  it "should select a hidden parameter by its signature label" (fun () ->
      let tagged label =
        "data D {A : Set} {B : Set} (x : A) : Set\ndata D {" ^ label
        ^ " = Y} x where\n  tag : Y → D x\n"
      in
      let use label =
        tagged "B" ^ "v : D {B = Bool} 1\nv = tag {" ^ label ^ " = Bool} true\n"
      in
      accepts (use "B");
      rejects (use "Y") "unexpected hidden argument";
      rejects (tagged "C") "No parameter of name C");
  it "should erase constructors declared with @0" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let tagged = "data T : Set where\n  live : ℕ → T\n  @0 dead : ℕ → T\n" in
      accepts ~options (tagged ^ "@0 ghost : T\nghost = dead 0\n");
      rejects ~options
        (tagged ^ "make : ℕ → T\nmake n = dead n\n")
        "[DefinitionIsErased]");
  let erased_cubical = "{-# OPTIONS --safe --erased-cubical --erasure #-}\n" in
  let line =
    {|open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (I)
data C : Set where
|}
  in
  it "should preserve the quantities of a path constructor and its interval"
    (fun () ->
      let accepts = accepts ~options:erased_cubical ~bare:true in
      let rejects = rejects ~options:erased_cubical ~bare:true in
      let circle = line ^ "  pt : C\n  loop : pt ≡ pt\n" in
      accepts (circle ^ "f : I → C\nf i = loop i\n");
      rejects
        (circle ^ "f : (@0 i : I) → C\nf i = loop i\n")
        "[VariableIsErased]";
      let ghost = line ^ "  pt : C\n  @0 loop : pt ≡ pt\n" in
      accepts (ghost ^ "@0 p : pt ≡ pt\np = loop\n");
      rejects (ghost ^ "f : I → C\nf i = loop i\n") "[DefinitionIsErased]";
      let erased_point = line ^ "  @0 pt : C\n" in
      accepts (erased_point ^ "  @0 loop : pt ≡ pt\n");
      rejects
        (erased_point ^ "  loop : pt ≡ pt\n")
        "unsupported: higher inductive types");
  it
    "should check the target, positivity and universe of an erased cubical line"
    (fun () ->
      let ctor ty = line ^ "  pt : C\n  edge : " ^ ty ^ "\n" in
      let reject ty = rejects ~options:erased_cubical ~bare:true (ctor ty) in
      accepts ~options:erased_cubical ~bare:true (ctor "(x y : C) → x ≡ y");
      reject "C ≡ C" "unsupported: higher inductive types";
      reject "(C → C) → pt ≡ pt" "not strictly positive";
      reject "(X : Set) → pt ≡ pt" "does not fit in the universe";
      accepts ~options:erased_cubical ~bare:true
        (ctor "(x y : C) (p q : x ≡ y) → p ≡ q");
      reject "(x y : C) (p q : x ≡ y) (u v : p ≡ q) → u ≡ v"
        "unsupported: higher inductive types");
  it "should check all four boundaries of an erased cubical square" (fun () ->
      let source =
        {|open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (I; i0; i1)
data T (A : Set) : Set where
  point : A → T A
  squash : (x y : T A) (p q : x ≡ y) → p ≡ q
start : {A : Set} (x y : T A) (p q : x ≡ y) → squash x y p q i0 ≡ p
start x y p q i = p
end : {A : Set} (x y : T A) (p q : x ≡ y) → squash x y p q i1 ≡ q
end x y p q i = q
bottom : {A : Set} (x y : T A) (p q : x ≡ y) (i : I) → squash x y p q i i0 ≡ x
bottom x y p q i j = x
top : {A : Set} (x y : T A) (p q : x ≡ y) (i : I) → squash x y p q i i1 ≡ y
top x y p q i j = y
|}
      in
      accepts ~options:erased_cubical ~bare:true source;
      rejects ~options:erased_cubical ~bare:true
        (source
       ^ {|
bad : {A : Set} (x y : T A) (p q : x ≡ y) → squash x y p q i1 ≡ p
bad x y p q i = p
|}
        )
        "at the endpoint i0");
  it "should require coverage and compatible faces for a live square" (fun () ->
      let read =
        {|open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (I; i0; i1)
data T (A : Set) : Set where
  point : A → T A
  squash : (x y : T A) (p q : x ≡ y) → p ≡ q
open import Agda.Builtin.Bool
read : T Bool → Bool
read (point b) = true
|}
      in
      let reject = rejects ~bare:true ~options:erased_cubical in
      reject read "incomplete pattern matching";
      reject (read ^ "read (squash x y p q i j) = true\n") "unsolved constraint");
  it "should check both boundaries and coverage when splitting a live line"
    (fun () ->
      let source quantity argument left right edge =
        Printf.sprintf
          {|open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (primINeg)
data C : Set where
  l r : C
  %sedge : l ≡ r
f : %sC → C
f l = %s
f r = %s
%s
|}
          quantity argument left right edge
      in
      let reversed = "f (edge i) = edge (primINeg i)" in
      let forward = "f (edge i) = edge i" in
      let reject body = rejects ~options:erased_cubical ~bare:true body in
      accepts ~options:erased_cubical ~bare:true (source "" "" "r" "l" reversed);
      reject (source "" "" "l" "r" reversed) "at the endpoint i0";
      reject (source "" "" "l" "r" "") "incomplete pattern matching";
      let unsupported =
        "unsupported: pattern matching on higher inductive types"
      in
      reject (source "" "@0 " "l" "r" forward) unsupported;
      reject (source "@0 " "" "l" "r" forward) unsupported);
  it "should keep the quantity of an erased payload in a live path branch"
    (fun () ->
      let source target =
        Printf.sprintf
          {|open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Bool using (Bool)
data C : Set where
  pt : C
  edge : (@0 x : Bool) → pt ≡ pt
  next : Bool → pt ≡ pt
f : C → C
f pt = pt
f (edge x i) = %s x i
f (next x i) = next x i
|}
          target
      in
      accepts ~options:erased_cubical ~bare:true (source "edge");
      rejects ~options:erased_cubical ~bare:true (source "next")
        "[VariableIsErased]");
  let options = "{-# OPTIONS --erasure #-}\n" in
  it "should generalize levels on both sides of an erased parameter arrow"
    (fun () ->
      accepts ~options ~bare:true
        {|
open import Agda.Primitive using (Level; _⊔_)

variable
  ℓ ℓ′ : Level

data Family {A : Set ℓ} (P : @0 A → Set ℓ′) : @0 A → Set (ℓ ⊔ ℓ′) where

data Domains (P : @0 (Set ℓ) → Set ℓ′) : Set where
|});
  it "should inherit the quantity of separate type signatures" (fun () ->
      let d = "data @0 D : Set\ndata D where\n  c : D\n" in
      accepts ~options (d ^ "@0 x : D\nx = c\nf : D → D\nf c = c\n");
      rejects ~options (d ^ "x : D\nx = c\n") "[DefinitionIsErased]";
      rejects ~options (d ^ "t : Set\nt = D\n") "[DefinitionIsErased]";
      rejects ~options
        "mutual\n  data @0 D : Set where\n    c : D\n  x : D\n  x = c\n"
        "[DefinitionIsErased]";
      rejects ~options "data D : Set\ndata @0 D where\n  c : D\n"
        "a quantity belongs on the type signature";
      rejects d "[AttributeKindNotEnabled]");
  it "should check erased record literals and projections" (fun () ->
      let r =
        "record @erased R : Set\n\
         record R where\n\
        \  constructor mk\n\
        \  field x : ℕ\n"
      in
      accepts ~options
        (r ^ "@0 v : R\nv = record { x = 1 }\nf : R → ℕ\nf (mk x) = x\n");
      rejects ~options (r ^ "v : R\nv = record { x = 0 }\n") "[RecordIsErased]";
      rejects ~options (r ^ "f : R → ℕ\nf r = R.x r\n") "[DefinitionIsErased]";
      rejects ~options "record R : Set\nrecord @0 R where\n  field x : ℕ\n"
        "a quantity belongs on the type signature");
  let tagged =
    "data T : Set where\n\
    \  live : ℕ → T\n\
    \  @0 dead : ℕ → T\n\
     @0 ghost : ℕ\n\
     ghost = 7\n"
  in
  it "should enter compile-time mode for an explicit erased constructor"
    (fun () ->
      let check body = accepts ~options (tagged ^ body) in
      check "f : T → ℕ\nf (live n) = n\nf (dead n) = ghost\n";
      check "f : T → @0 ℕ → ℕ\nf (dead n) x = x\nf _ _ = 0\n";
      check "f : T → ℕ\nf (dead n) = x where x = ghost\nf _ = 0\n";
      check "f : T → ℕ\nf (dead n) with n\n... | _ = ghost\nf _ = 0\n";
      check
        "data W : Set where\n\
        \  tag : T → W\n\
         f : W → ℕ\n\
         f (tag (dead n)) = ghost\n\
         f _ = 0\n");
  it "should keep a match in an erased position in run-time mode" (fun () ->
      let d = "data D : Set where\n  @0 c : D\n" in
      rejects ~options (d ^ "f : @0 D → D\nf c = c\n") "[DefinitionIsErased]";
      rejects ~options
        (d ^ "data W : Set where\n  w : D → W\nf : @0 W → D\nf (w c) = c\n")
        "[DefinitionIsErased]";
      rejects ~options
        (d ^ "data W : Set where\n  w : @0 D → W\nf : W → D\nf (w c) = c\n")
        "[DefinitionIsErased]";
      accepts ~options (d ^ "f : D → D\nf c = c\n"));
  it "should keep wildcard and live clauses in run-time mode" (fun () ->
      let check body =
        rejects ~options (tagged ^ "f : T → ℕ\n" ^ body) "[DefinitionIsErased]"
      in
      check "f (live n) = n\nf _ = ghost\n";
      check "f (dead n) = ghost\nf (live n) = ghost\n";
      check "f (dead n) = ghost\nf _ = 0\ng : ℕ\ng = ghost\n";
      rejects ~options
        (tagged ^ "f : T → ℕ\nf (dead n) = true\nf _ = 0\n")
        "Bool !=< Nat");
  it "should require every clause splitting an erased argument to permit it"
    (fun () ->
      let start = tagged ^ "f : T → @0 Bool → ℕ\nf (dead n) true = ghost\n" in
      accepts ~options (start ^ "f (dead n) false = 0\nf _ _ = 0\n");
      accepts ~options (start ^ "f _ _ = 0\n");
      rejects ~options
        (start ^ "f _ false = 0\nf _ true = 1\n")
        "SeveralConstructors")
