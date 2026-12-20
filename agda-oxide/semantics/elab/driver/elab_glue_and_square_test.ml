let accepts, rejects, cubical, interval, universe, standing_in =
  Elab_check_support_test.
    (accepts, rejects, cubical, interval, universe, standing_in)

let register it =
  it "should read the numeral at both ends of a composition wall" (fun () ->
      let source endpoint =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
test : (p : 0 ≡ 0) (j : I) →
  primHComp {φ = primIMax j (primINeg j)} (λ _ _ → p j) 0 ≡ %d
test p j i = %d
|}
          endpoint endpoint
      in
      Source_cases.accepts ~options:cubical ~bare:true (source 0);
      Source_cases.rejects ~options:cubical ~bare:true (source 1)
        "at the endpoint i0");
  it "should project a type from a parameterized recursor on a composition"
    (fun () ->
      let options = "{-# OPTIONS --cubical --lossy-unification #-}\n" in
      let source path =
        {|module Demo where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
open import Agda.Builtin.Bool
data S : Set where
  base : S
  loop : base ≡ base
module _ (p q : Bool ≡ Bool) where
  rec : S → Σ Set (λ A → A → A)
  rec base = Bool , (λ z → z)
  rec (loop i) = |}
        ^ path
        ^ {| i , (λ z → z)
  box : I → S
  box i = primHComp {φ = i} (λ j _ → loop j) base
  test : (i : I) →
    fst (rec (box i)) ≡
    primHComp {φ = i} (λ j _ → p j) Bool
  test i k = primHComp {φ = i} (λ j _ → p j) Bool
|}
      in
      Source_cases.accepts ~options ~bare:true (source "p");
      Source_cases.rejects ~options ~bare:true (source "q") "at the endpoint i0");
  it "should check both coordinates of successive and nested line patterns"
    (fun () ->
      let source both inner =
        {|open import Agda.Builtin.Cubical.Path
data D : Set where
  pt : D
  loop : pt ≡ pt
data H (A : Set) : Set where
  p : H A
  edge : A → p ≡ p
two : D → D → D
two pt pt = pt
two pt (loop i) = loop i
two (loop i) pt = pt
two (loop i) (loop j) = |}
        ^ both
        ^ {|
nested : H D → D
nested p = pt
nested (edge pt i) = pt
nested (edge (loop j) i) = |}
        ^ inner ^ "\n"
      in
      Source_cases.accepts ~options:cubical ~bare:true (source "loop j" "pt");
      let reject body =
        Source_cases.rejects ~options:cubical ~bare:true body
          "at the endpoint i0"
      in
      reject (source "loop i" "pt");
      reject (source "loop j" "loop i");
      reject (source "loop j" "loop j"));
  it "should transport through the three edges of a universe composition"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let check ?(proof = true) ?(face = "~ i ∨ i") middle =
        (if proof then "import Agda.Builtin.Cubical.HCompU\n" else "")
        ^ {|
open import Agda.Primitive.Cubical using (primHComp; primTransp; i0; i1)
  renaming (primINeg to ~_; primIMax to _∨_)
open import Agda.Builtin.Cubical.Path using (_≡_)

module _ (A B C D : Set) (p : B ≡ A) (q q′ : B ≡ C) (r : C ≡ D) (x : A) where
  line : A ≡ D
  line i = primHComp {φ = |}
        ^ face
        ^ {|}
             (λ j → λ { (i = i0) → p j ; (i = i1) → r j }) (q i)
  result : D
  result = primTransp (λ i → r i) i0
             (primTransp (λ i → |}
        ^ middle
        ^ {| i) i0 (primTransp (λ i → p (~ i)) i0 x))
  test : primTransp (λ i → line i) i0 x ≡ result
  test _ = result
|}
      in
      Source_cases.accepts ~bare:true ~options (check "q");
      let face = "i ∨ (~ i ∨ (i ∨ ~ i))" in
      Source_cases.accepts ~bare:true ~options (check ~face "q");
      Source_cases.rejects ~bare:true ~options (check ~face "q′")
        "at the endpoint i0";
      Source_cases.rejects ~bare:true ~options (check "q′") "at the endpoint i0";
      Source_cases.rejects ~bare:true ~options (check ~proof:false "q")
        "at the endpoint i0");
  it "should expose a path composition when transport demands its type line"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let check middle =
        {|import Agda.Builtin.Cubical.HCompU

open import Agda.Primitive.Cubical using (primHComp; primTransp; i0; i1)
  renaming (primINeg to ~_; primIMax to _∨_)
open import Agda.Builtin.Cubical.Path using (_≡_)

module _ (A B : Set) (q q′ : A ≡ B) (x : A) where
  line : A ≡ B
  line i = primHComp {A = A ≡ B} {φ = ~ i ∨ i}
             (λ _ _ k → q k) (λ k → q k) i
  result : B
  result = primTransp (λ _ → B) i0
             (primTransp (λ i → |}
        ^ middle
        ^ {| i) i0 (primTransp (λ _ → A) i0 x))
  test : primTransp (λ i → line i) i0 x ≡ result
  test _ = result
|}
      in
      Source_cases.accepts ~bare:true ~options (check "q");
      Source_cases.rejects ~bare:true ~options (check "q′") "at the endpoint i0");
  it "should check the base on each face of a fully applied glueU" (fun () ->
      Source_cases.rejects ~options:cubical ~bare:true
        (universe
       ^ {|
bad : (i : I) → primHComp {φ = i} (λ _ _ → Nat) Nat
bad i = prim^glueU {φ = i} {T = λ _ _ → Nat} {A = inS Nat} (λ _ → 0) 1
|}
        )
        "1 != 0 on the glue face";
      Source_cases.rejects ~options:cubical ~bare:true
        (universe
       ^ {|
bad : (i : I) → Nat → primHComp {φ = i} (λ _ _ → Nat) Nat
bad i = prim^glueU {φ = i} {T = λ _ _ → Nat} {A = inS Nat} (λ _ → 0)
|}
        )
        "must be fully applied";
      standing_in ~name:"Agda.Builtin.Cubical.HCompU"
        (interval ^ "primitive\n  prim^glueU : I\n")
        "declared only by Agda.Builtin.Cubical.HCompU");
  it "should compute glue on the total face and project a glued base" (fun () ->
      Source_cases.accepts ~options:cubical ~bare:true
        {|module Gluing where
open import Agda.Builtin.Cubical.Glue
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

eq : Nat ≃ Nat
eq = pathToEquiv (λ _ → Nat)

G : I → Set
G i = primGlue Nat {φ = i} (λ _ → Nat) (λ _ → eq)

pack : (i : I) → Nat → G i
pack i n = prim^glue {φ = i} {T = λ _ → Nat} {e = λ _ → eq} (λ _ → n) n

unpack : (i : I) → G i → Nat
unpack i = prim^unglue {φ = i} {T = λ _ → Nat} {e = λ _ → eq}

roundtrip : ∀ i n → unpack i (pack i n) ≡ n
roundtrip i n j = n

intro : ∀ n → pack i1 n ≡ n
intro n j = n

elim : ∀ n → unpack i1 n ≡ n
elim n j = n
|});
  it "should transport a glued point on a uniform face" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let common =
        {|open import Agda.Primitive.Cubical using (I; i0; i1; primHComp) renaming
  (primINeg to ~_; primIMax to _∨_; primIMin to _∧_; primTransp to transp)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Cubical.Glue using (primGlue; prim^glue; _≃_; isEquiv)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Bool using (Bool; true; false)

idEquiv : (A : Set) → A ≃ A
idEquiv A .fst x = x
idEquiv A .snd .isEquiv.equiv-proof y =
  (y , λ _ → y) , λ z i → z .snd (~ i) , λ j → z .snd (~ i ∨ j)
|}
      in
      let test ?(extent = "i0") ?(face = "(i ∨ j) ∨ (~ i ∧ ~ j)")
          ?(side = "true") expected =
        common
        ^ Printf.sprintf
            {|
G : I → I → Set
G i j = primGlue Bool {φ = %s} (λ _ → Bool) (λ _ → idEquiv Bool)

start : (i : I) → G i i0
start i = prim^glue {φ = i ∨ ~ i} (λ _ → %s) true

moved : I → Bool
moved i = transp (λ j → G i j) %s (start i)

_ : moved ≡ (λ _ → %s)
_ = λ _ → moved
|}
            face side extent expected
      in
      let check = Source_cases.accepts ~options ~bare:true in
      let reject = Source_cases.rejects ~options ~bare:true in
      check (test "true");
      check (test ~extent:"i" "true");
      check (test ~face:"(~ i ∨ j) ∨ (i ∧ ~ j)" "true");
      reject (test "false") "moved != λ";
      reject (test ~side:"false" "true") "on the glue face";
      reject (test ~side:"_" "true") "unsolved";
      let flipped expected =
        common
        ^ Printf.sprintf
            {|
flip : Bool → Bool
flip true = false
flip false = true

twice : (x : Bool) → flip (flip x) ≡ x
twice true i = true
twice false i = false

Fiber : Bool → Set
Fiber y = Σ Bool (λ x → flip x ≡ y)

first : (y : Bool) (z : Fiber y) → flip y ≡ z .fst
first y (true , p) i = flip (p (~ i))
first y (false , p) i = flip (p (~ i))

open import Agda.Builtin.Cubical.Path using (PathP)
Goal : (y : Bool) (z : Fiber y) → Set
Goal y z = PathP (λ i → flip (first y z i) ≡ y) (twice y) (z .snd)

proof : (y : Bool) (z : Fiber y) → Goal y z
proof y (true , p) =
  transp (λ i → Goal (p i) (true , λ j → p (i ∧ j))) i0 (λ _ _ → false)
proof y (false , p) =
  transp (λ i → Goal (p i) (false , λ j → p (i ∧ j))) i0 (λ _ _ → true)

swap : Bool ≃ Bool
swap .fst = flip
swap .snd .isEquiv.equiv-proof y =
  (flip y , twice y) , λ z i → first y z i , proof y z i

G : I → I → Set
G i j = primGlue Bool {φ = (i ∨ j) ∨ (~ i ∧ ~ j)} (λ _ → Bool)
  (λ { (i = i1) → swap ; (j = i1) → swap ; (~ i ∧ ~ j = i1) → idEquiv Bool })

start : (i : I) → G i i0
start i = prim^glue {φ = i ∨ ~ i} (λ { (i = i1) → false ; (i = i0) → true }) true

moved : I → Bool
moved i = transp (λ j → G i j) i0 (start i)

_ : moved ≡ (λ _ → %s)
_ = λ _ → moved
|}
            expected
      in
      check (flipped "false");
      reject (flipped "true") "moved != λ";
      let circle expected =
        common
        ^ Printf.sprintf
            {|
data Circle : Set where
  base : Circle
  loop : base ≡ base

G : I → I → Set
G i j = primGlue Circle {φ = (i ∨ j) ∨ (~ i ∧ ~ j)} (λ _ → Circle) (λ _ → idEquiv Circle)

start : (i : I) → G i i0
start i = prim^glue {φ = i ∨ ~ i} (λ _ → base) base

moved : I → Circle
moved i = transp (λ j → G i j) i0 (start i)

mid : I → Circle
mid i = primHComp {φ = i ∨ ~ i} (λ _ _ → base) base

end : I → Circle
end i = primHComp {φ = i ∨ ~ i} (λ _ → λ { (i = i1) → base ; (i = i0) → mid i }) (mid i)

_ : moved ≡ %s
_ = λ _ → moved
|}
            expected
      in
      check (circle "end");
      reject (circle "mid") "moved != mid";
      reject (circle "(λ _ → base)") "moved != λ");
  it "should compare both projections of a Glue system on each face" (fun () ->
      let system right =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
open import Agda.Builtin.Sigma
postulate e f : Bool ≃ Bool
G : (i : I) → Set
G i = primGlue Bool {φ = ~ i ∨ i} (λ _ → Bool) (λ _ → e)
H : (i : I) → Set
H i = primGlue Bool {φ = ~ i ∨ i} (λ o → fst (pair o)) (λ o → snd (pair o))
  where
  pair : Partial (~ i ∨ i) (Σ Set (λ T → T ≃ Bool))
  pair (i = i0) = Bool , e
  pair (i = i1) = Bool , |}
        ^ right ^ {|
same : (i : I) → G i ≡p H i
same i j = G i
|}
      in
      accepts ~options:cubical (system "e");
      rejects ~options:cubical (system "f") "at the endpoint i1");
  it "should reconstruct the original Glue element from its image" (fun () ->
      let program =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
postulate e : Bool ≃ Bool
G : I → Set
G i = primGlue Bool {φ = i} (λ _ → Bool) (λ _ → e)
back : (i : I) → G i → Bool
back i = prim^unglue {φ = i} {T = λ _ → Bool} {e = λ _ → e}
round : (i : I) → G i → G i
round i x = prim^glue {φ = i} {T = λ _ → Bool} {e = λ _ → e} (λ { (i = i1) → x }) (back i x)
|}
      in
      accepts ~options:cubical
        (program ^ "test : (i : I) (x : G i) → round i x ≡p x\ntest i x j = x\n");
      rejects ~options:cubical
        (program
       ^ "test : (i : I) (x y : G i) → round i x ≡p y\ntest i x y j = y\n")
        "at the endpoint i0");
  let identity_glue =
    interval
    ^ {|
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
open import Agda.Builtin.Sigma
eq : ℕ ≃ ℕ
fst eq n = n
fst (equiv-proof (snd eq) n) = n , (λ _ → n)
snd (equiv-proof (snd eq) n) (m , p) i = p (~ i) , (λ j → p (~ i ∨ j))
G : I → Set
G i = primGlue ℕ {φ = ~ i ∨ i} (λ _ → ℕ) (λ _ → eq)
|}
  in
  it "should compare the side families of glue and unglue on their faces"
    (fun () ->
      let program =
        identity_glue
        ^ {|
module _ (j : I) where
  φ = ~ j ∨ j
  S : Partial φ (Σ Set (λ X → X ≃ ℕ))
  S = λ { (j = i0) → ℕ , eq ; (j = i1) → ℕ , eq }
  F : Set
  F = primGlue ℕ {φ = φ} (λ o → fst (S o)) (λ o → snd (S o))
  left : ℕ → G j
  left x = prim^glue (λ { (j = i0) → x ; (j = i1) → x }) x
  right : ℕ → F
  right x = prim^glue (λ { (j = i0) → x ; (j = i1) → x }) x
  unL : G j → ℕ
  unL x = prim^unglue {φ = φ} x
  unR : F → ℕ
  unR x = prim^unglue {φ = φ} x
|}
      in
      accepts ~options:cubical
        (program
       ^ {|
  packed : (x : ℕ) → left x ≡p right x
  packed x i = left x
  unpacked : (x : G j) → unL x ≡p unR x
  unpacked x i = unL x
|}
        );
      rejects ~options:cubical
        (program
       ^ {|
  bad : (x y : ℕ) → left x ≡p right y
  bad x y i = left x
|})
        "at the endpoint i1";
      rejects ~options:cubical
        (program
       ^ {|
  bad : (x y : G j) → unL x ≡p unR y
  bad x y i = unL x
|})
        "at the endpoint i1");
  it "should require the side of Glue to determine an omitted face" (fun () ->
      let pack side =
        identity_glue ^ "pack : (i : I) → ℕ → G i\npack i n = prim^glue " ^ side
        ^ "\n"
      in
      accepts ~options:cubical (pack "(λ { (i = i0) → n ; (i = i1) → n }) n");
      accepts ~options:cubical
        (pack "side n\n  where\n  side : Partial (~ i ∨ i) ℕ\n  side _ = n");
      rejects ~options:cubical (pack "(λ _ → n) n")
        "a formula that waits for a metavariable");
  it "should compare the interior of both Glue transport compositions"
    (fun () ->
      let filler outer inner =
        identity_glue
        ^ {|
fill : (i : I) → ℕ → G i
fill i n = primTransp (λ j → G (i ∧ j)) (~ i) n
test : (i : I) (n : ℕ) (p : n ≡p n) → fill i n ≡p fill i n
test i n p _ = prim^glue {φ = ~ i ∨ i} {T = λ _ → ℕ} {e = λ _ → eq} (λ _ → n)
  (primHComp (λ k → λ { (i = i0) → n ; (i = i1) → |}
        ^ outer ^ {| })
    (primHComp (λ k → λ { (i = i0) → |} ^ inner
        ^ " ; (i = i1) → n }) n))\n"
      in
      accepts ~options:cubical (filler "n" "n");
      rejects ~options:cubical (filler "p k" "n") "at the endpoint i0";
      rejects ~options:cubical (filler "n" "p k") "at the endpoint i0");
  it "should transport through the two endpoint equivalences" (fun () ->
      let line =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
eq : ℕ ≃ ℕ
eq = pathToEquiv (λ _ → ℕ)
line : I → Set
line i = primGlue ℕ {φ = ~ i ∨ i} (λ _ → ℕ) (λ _ → eq)
test : (x : ℕ) → primTransp line i0 x ≡p x
|}
      in
      accepts ~options:cubical (line ^ "test x i = x\n");
      let function_path =
        line ^ "test x i = x\n"
        ^ "through : (f : ℕ → ℕ) (n : ℕ) → primTransp (λ i → line i → line i) \
           i0 f n ≡p f n\n"
      in
      accepts ~options:cubical (function_path ^ "through f n i = f n\n");
      rejects ~options:cubical
        (function_path ^ "through f n i = suc (f n)\n")
        "at the endpoint i0";
      rejects ~options:cubical
        (line ^ "test x i = suc x\n")
        "at the endpoint i0");
  it "should check the image of a glued side on its face" (fun () ->
      let prefix =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Glue
eq : ℕ ≃ ℕ
eq = pathToEquiv (λ _ → ℕ)
G : I → Set
G i = primGlue ℕ {φ = i} (λ _ → ℕ) (λ _ → eq)
|}
      in
      rejects ~options:cubical
        (prefix
       ^ {|
bad : (i : I) → ℕ → G i
bad i n = prim^glue {φ = i} {T = λ _ → ℕ} {e = λ _ → eq} (λ _ → n) (suc n)
|}
        )
        "suc n != n on the glue face";
      rejects ~options:cubical
        (prefix
       ^ {|
partial : (i : I) → ℕ → G i
partial i = prim^glue {φ = i} {T = λ _ → ℕ} {e = λ _ → eq} (λ _ → 0)
|}
        )
        "must be fully applied");
  it "should erase Glue operations only in erased cubical consumers" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let program prefix =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Glue
eq : ℕ ≃ ℕ
eq = pathToEquiv (λ _ → ℕ)
|}
        ^ prefix
        ^ {|pack : (i : I) → ℕ → primGlue ℕ {φ = i} (λ _ → ℕ) (λ _ → eq)
pack i n = prim^glue {φ = i} {T = λ _ → ℕ} {e = λ _ → eq} (λ _ → n) n
|}
      in
      rejects ~options (program "") "Identifier prim^glue is declared erased";
      accepts ~options (program "@0 ");
      accepts ~options:cubical (program ""));
  it "should infer a motive domain from an independent path" (fun () ->
      let program body =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
postulate
  substP : {A : Set} {x y : A} → (B : A → Set) → x ≡p y → B x → B y
  p q : true ≡p false
  edge : p ≡p q
test : PathP (λ i → q i ≡p q i) (λ _ → true) (λ _ → false)
test = substP (λ r → PathP (λ i → r i ≡p r i) (λ _ → true) (λ _ → false)) edge (λ i _ → |}
        ^ body ^ ")\n"
      in
      accepts ~options:cubical (program "p i");
      rejects ~options:cubical (program "true") "true != p i");
  it "should preserve projections after neutral path applications" (fun () ->
      let record =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
record R : Set where
  field val : Bool
        fn : Bool → Bool
open R
|}
      in
      let line body =
        record ^ "line : {x y : R} (p : x ≡p y) (i : I) → " ^ body
        ^ " ≡p true\nline p i j = true\n"
      in
      rejects ~options:cubical (line "val (p i)") "at the endpoint i0";
      rejects ~options:cubical (line "fn (p i) true") "at the endpoint i0";
      accepts ~options:cubical
        (record
       ^ "use : {x y : R} (p : x ≡p y) (i : I) → Bool\n\
          use p i = fn (p i) true\n"));
  it "should check a path from a hub to an applied field" (fun () ->
      let data =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
data T (A : Set) : Set where
  hub : (A → T A) → T A
  spoke : (f : A → T A) (a : A) → hub f ≡p f a
  path : ∀ {x y} (p : A → x ≡p y) → x ≡p y
  face : ∀ {x y} (p : A → x ≡p y) (a : A) → path p ≡p p a
|}
      in
      let endpoint side =
        data ^ "test : (A : Set) (f : A → T A) (a : A) → spoke f a " ^ side
        ^ " ≡p f a\ntest A f a i = f a\n"
      in
      accepts ~options:cubical (endpoint "i1");
      rejects ~options:cubical (endpoint "i0") "at the endpoint i0";
      rejects ~options:cubical
        (data ^ "  wrong : ∀ (x y : A) → x ≡p y\n")
        "higher inductive types");
  it "should exclude a nested square only at an impossible index" (fun () ->
      let source index clauses =
        {|
import Agda.Builtin.Cubical.Path as P
data T : ℕ → Set where
  z : T 0
  up : {n : ℕ} → T n → T (suc n)
  line : {n : ℕ} (x : T n) → P._≡_ (up x) (up x)
  square : {n : ℕ} (x : T n) → P._≡_ (line x) (line x)

data Wrapper : Set where
  pack : T |}
        ^ index ^ {| → Wrapper

out : Wrapper → ℕ
|} ^ clauses
      in
      let zero = source "0" "out (pack z) = 0\n" in
      let image n =
        zero ^ "test : P._≡_ (out (pack z)) " ^ n ^ "\ntest i = 0\n"
      in
      accepts ~options:cubical (image "0");
      rejects ~options:cubical (image "1") "at the endpoint i1";
      rejects ~options:cubical
        (source "1" "out (pack (up x)) = 0\nout (pack (line x i)) = 0\n")
        "unsupported: pattern matching on higher inductive types");
  let mapped_square =
    interval
    ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
data T (A : Set) (F : A → A) : Set where
  point : A → T A F
  lift : (g h : A → T A F) (p : (s : A) → g (F s) ≡p h (F s)) (a : A) → g a ≡p h a
  face : (g h : A → T A F) (p : (s : A) → g (F s) ≡p h (F s)) (a : A) → lift g h p (F a) ≡p p a
|}
  in
  it "should check both corners at a mapped field in a square" (fun () ->
      let square side =
        mapped_square
        ^ {|test : (A : Set) (F : A → A) (g h : A → T A F) (p : (s : A) → g (F s) ≡p h (F s)) (a : A) (i : I)
     → face g h p a i |}
        ^ side ^ " ≡p h (F a)\ntest A F g h p a i j = h (F a)\n"
      in
      accepts ~options:cubical (square "i1");
      rejects ~options:cubical (square "i0") "at the endpoint i0");
  it "should descend through applied path fields of the same split" (fun () ->
      let copy lift =
        mapped_square
        ^ {|copy : ∀ {A F} → T A F → T A F
copy (point a) = point a
copy (lift g h p a i) = |}
        ^ lift
        ^ {|
copy (face g h p a i j) = face (λ x → copy (g x)) (λ x → copy (h x)) (λ s k → copy (p s k)) a i j
|}
      in
      accepts ~options:cubical
        (copy
           "lift (λ x → copy (g x)) (λ x → copy (h x)) (λ s j → copy (p s j)) \
            a i");
      rejects ~options:cubical
        (copy "copy (lift g h p a i)")
        "termination checking failed";
      rejects ~options:cubical
        (copy
           "lift (λ x → copy (g x)) (λ x → copy (h x)) (λ s j → copy (p s i)) \
            a i")
        "!=");
  it "should check specialized square corners at a constant constructor"
    (fun () ->
      let copy arg =
        mapped_square
        ^ {|copy : T Bool (λ _ → true) → T Bool (λ _ → true)
copy (point a) = point a
copy (lift g h p a i) = lift (λ x → copy (g x)) (λ x → copy (h x)) (λ s j → copy (p s j)) a i
copy (face g h p a i j) = face (λ x → copy (g x)) (λ x → copy (h x)) (λ s k → copy (p s k)) |}
        ^ arg ^ " i j\n"
      in
      accepts ~options:cubical (copy "a");
      rejects ~options:cubical (copy "true") "at the endpoint i1")
