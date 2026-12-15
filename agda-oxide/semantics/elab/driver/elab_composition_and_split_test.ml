let accepts, rejects, cubical, interval, universe =
  Elab_check_support_test.(accepts, rejects, cubical, interval, universe)

let register it =
  it "should infer the path under a reversed coordinate and check its ends"
    (fun () ->
      let source line =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
rev : {x y : Nat} → x ≡ y → y ≡ x
rev p i = p (primINeg i)
data Wrap {x y : Nat} (p : x ≡ y) : Set where
  wrap : Wrap p
revWrap : {x y : Nat} (p : x ≡ y) → Wrap (rev p)
revWrap p = wrap
test : {x y : Nat} (p : x ≡ y) → Wrap p
|}
        ^ line ^ "\n"
      in
      Source_cases.accepts ~bare:true ~options:cubical
        (source "test p = revWrap _");
      Source_cases.rejects ~bare:true ~options:cubical
        (source "test {x} {y} p = revWrap {x} {y} _")
        "!=<");
  it "should compose paths at a point with both endpoints fixed" (fun () ->
      let source face left right =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
point : (i : I) {x y : Nat} (p : x ≡ y) → x ≡ y
point i {x} {y} p j =
  primHComp (λ k → λ { (i = |}
        ^ face
        ^ {|) → p j
                     ; (j = i0) → x
                     ; (j = i1) → y }) (p j)
test : (i : I) {x y : Nat} (p q : x ≡ y) →
       |}
        ^ left ^ " ≡ " ^ right ^ "\ntest i p q = refl\n"
      in
      let comp = "primHComp {A = x ≡ y} {φ = i} (λ _ _ → p) p" in
      let point = "point i p" in
      Source_cases.accepts ~bare:true ~options:cubical (source "i1" comp point);
      Source_cases.accepts ~bare:true ~options:cubical (source "i1" point comp);
      Source_cases.rejects ~bare:true ~options:cubical (source "i0" comp point)
        "!=<";
      Source_cases.rejects ~bare:true ~options:cubical
        (source "i1" comp "point i q")
        "!=<");
  it "should keep transport levels inferred under the argument of a map"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source body =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
keep : ∀ {a b} {X : Set a} {Y : X → Set b} (u : (x : X) → Y x) (x : X) → Y x
keep u x = u x
box : ∀ {b} {Y : Set b} → Y → Y
box y = primHComp {φ = i0} (λ _ → λ ()) y
through : ∀ {a b} {X : Set a} {Y : Set b} (f : X → Y) (x : X) → box (f x) ≡ box (f x)
through f x i = box (f x)
test : ∀ {a b} {A : Set a} {P : A → Set b} (s : (x : A) → P x)
     → (λ i → box s) ≡ through (λ (k : (x : A) → P x) → keep k) s
test s i j = |}
        ^ body ^ "\n"
      in
      Source_cases.accepts ~bare:true ~options (source "box s");
      Source_cases.rejects ~bare:true ~options (source "s") "at the endpoint i0";
      Source_cases.rejects ~bare:true ~options (source "_")
        "unsolved metavariable");
  it "should apply a projected function after neutral composition" (fun () ->
      let source argument =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
record R : Set where
  field run : ℕ → ℕ
use : I → R → ℕ
use i r = R.run (primHComp {φ = i} (λ _ _ → r) r) 0
test : (i : I) (r : R) → use i r ≡p use i r
test i r _ = R.run (primHComp {φ = i} (λ _ _ → r) r) |}
        ^ argument ^ "\n"
      in
      accepts ~options:cubical (source "0");
      rejects ~options:cubical (source "1") "at the endpoint i0");
  it "should retain scoped hidden levels in a transported arrow" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source argument =
        {|
open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
tr : ∀ {a} {A : Set a} → A → A
tr {A = A} x = primTransp (λ _ → A) i0 x
data W {a b} {A : Set a} {B : Set b} (f : A → B) : Set (a ⊔ b) where
  box : A → W f
test : ∀ {a b} (A : Set a) (B : Set b) (f : A → B) →
      primTransp (λ _ → A → W f) i0 box ≡ (λ x → box (tr (tr x)))
test A B f i x = box |}
        ^ argument ^ "\n"
      in
      Source_cases.accepts ~bare:true ~options (source "(tr (tr x))");
      List.iter
        (fun argument ->
          Source_cases.rejects ~bare:true ~options (source argument)
            "at the endpoint i0")
        [ "x"; "(tr x)" ]);
  it "should compute universe gluing and quantify interval faces" (fun () ->
      Source_cases.accepts ~options:cubical ~bare:true
        (universe
       ^ {|
choose : (i : I) → Nat → Nat
choose i n = prim^unglueU {φ = i} {T = λ _ _ → Nat} {A = inS Nat}
              (prim^glueU {φ = i} {T = λ _ _ → Nat} {A = inS Nat} (λ _ → n) n)

roundtrip : ∀ i n → choose i n ≡ n
roundtrip i n j = n

total : ∀ n → prim^glueU {φ = i1} {T = λ _ _ → Nat} {A = inS Nat} (λ _ → n) n ≡ n
total n j = n

back : ∀ n → prim^unglueU {φ = i1} {T = λ _ _ → Nat} {A = inS Nat} n ≡ n
back n j = n

quantified : (i : I) → IsOne (primFaceForall (λ j → primIMax i (primINeg j))) → IsOne i
quantified i p = p
|}
        ));
  it "should refresh dependent sibling fields on a path constructor face"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source endpoint =
        {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.HCompU
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Bool
data D : Set where
  a b : D
  seg : a ≡ b
E : (p : Bool ≡ Nat) → D → Set
E p a = Bool
E p b = Nat
E p (seg i) = p i
use : (p : Bool ≡ Nat) (cast : (i : I) → p i → Bool) → Σ D (E p) → Bool
use p cast (a , x) = cast i0 x
use p cast (b , x) = cast i1 x
use p cast (seg i , x) = primHComp (λ j → λ { (i = i0) → cast i0 x ; (i = i1) → cast |}
        ^ endpoint ^ {| x }) (cast i x)
|}
      in
      Source_cases.accepts ~options ~bare:true (source "i1");
      Source_cases.rejects ~options ~bare:true (source "i0") "Nat !=< Bool");
  it "should compare record compositions mapped by a parameterized split"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source side base argument =
        {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.HCompU
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
data D : Set where
  pt : D
  loop : pt ≡ pt
P : Set
P = Σ D (λ _ → Nat)
f : Nat → D → P
f n pt = pt , n
f n (loop i) = loop i , n
q : pt ≡ pt
q i = primHComp (λ j → λ { (i = i0) → pt ; (i = i1) → loop j }) (loop i)
r : (n : Nat) → (pt , n) ≡ (pt , n)
r n i = primComp (λ _ → P) (λ j → λ { (i = i0) → pt , n ; (i = i1) → |}
        ^ side ^ {| , n }) (|} ^ base
        ^ {| , n)
test : (n : Nat) (i : I) → f n (q i) ≡ r |} ^ argument
        ^ {| i
test n i k = r |} ^ argument ^ {| i
|}
      in
      Source_cases.accepts ~options ~bare:true (source "loop j" "loop i" "n");
      let reject body =
        Source_cases.rejects ~options ~bare:true body "at the endpoint i0"
      in
      reject (source "pt" "loop i" "n");
      reject (source "loop j" "pt" "n");
      reject (source "loop j" "loop i" "(suc n)"));
  it "should compare compositions mapped back into a parameterized datatype"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source side base argument =
        {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.HCompU
open import Agda.Builtin.Nat
data D (A : Set) : Set where
  pt : D A
  loop : A → pt ≡ pt
f : Nat → D Nat → D Nat
f n pt = pt
f n (loop m i) = loop n i
q : pt {Nat} ≡ pt
q i = primHComp (λ j → λ { (i = i0) → pt ; (i = i1) → loop zero j }) (loop zero i)
r : (n : Nat) → pt {Nat} ≡ pt
r n i = primComp (λ _ → D Nat) (λ j → λ { (i = i0) → pt ; (i = i1) → |}
        ^ side ^ {| }) (|} ^ base ^ {|)
test : (n : Nat) (i : I) → f |}
        ^ argument ^ {| (q i) ≡ r n i
test n i k = r n i
|}
      in
      Source_cases.accepts ~options ~bare:true
        (source "loop n j" "loop n i" "n");
      let reject body =
        Source_cases.rejects ~options ~bare:true body "at the endpoint i0"
      in
      reject (source "loop zero j" "loop n i" "n");
      reject (source "loop n j" "loop zero i" "n");
      reject (source "loop n j" "loop n i" "(suc n)"));
  it "should keep captured slots until a path lambda checks its boundaries"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source left =
        Printf.sprintf
          {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
data D : Set where
  l r : D
  push : l ≡ r
test : D → (x : D) → l ≡ x
test unused = λ { l i → %s ; r i → push i ; (push j) i → push (primIMin i j) }
|}
          left
      in
      Source_cases.accepts ~options ~bare:true (source "l");
      Source_cases.rejects ~options ~bare:true
        (source "push (primIMin i (primINeg i))")
        "!=<");
  it "should compose functions at the generalized codomain level" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source fn =
        Printf.sprintf
          {|open import Agda.Primitive using (Level)
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
variable
  ℓ : Level
  A B : Set ℓ
copy : (f : A → B) → (a : A) → B
copy f = λ x → f x
module _ {l m : Level} {X : Set l} {Y : Set m} (f g : X → Y) (a : X) (i : I) where
  point : Y
  point = primHComp {φ = i} (λ j o → %s a) (%s a)
  p : copy f ≡ copy f
  p j = copy f
  law : primHComp {φ = i} (λ j o → p j) (p i0) a ≡ point
  law j = point
|}
          fn fn
      in
      Source_cases.accepts ~options ~bare:true (source "f");
      Source_cases.rejects ~options ~bare:true (source "g") "at the endpoint i0");
  it "should follow the filler when a higher inductive split returns a path"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let prelude =
        {|module Demo where
open import Agda.Primitive.Cubical using (I; i0; i1; primComp; primHComp; primIMin; primIMax; primINeg; primPOr)
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
data S : Set where
  b : S
  l : b ≡ b
follow : (x : S) → x ≡ x
follow b = λ _ → b
follow (l i) = λ _ → l i
box : I → S
box i = primHComp {φ = i} (λ j o → l j) b
fill : I → I → S
fill i k = primHComp {φ = primIMax i (primINeg k)}
  (λ j → primPOr i (primINeg k) (λ o → l (primIMin k j)) (λ o → b)) b
step : (i : I) → box i ≡ box i
step i = primComp (λ k → fill i k ≡ fill i k) {φ = i} (λ j o → follow (fill i j)) (follow b)
|}
      in
      let accept body =
        Source_cases.accepts ~bare:true ~options (prelude ^ body)
      in
      accept {|
test : (i : I) → follow (box i) ≡ step i
test i j = step i
|};
      accept
        {|
test : (i k : I) → follow (box i) k ≡ step i k
test i k j = step i k
|};
      Source_cases.rejects ~bare:true ~options
        (prelude
       ^ {|
test : (i : I) → follow (box i) ≡ (λ _ → box i)
test i j = λ _ → box i
|}
        )
        "at the endpoint i0";
      Source_cases.rejects ~bare:true ~options
        (prelude
       ^ {|
empty : (i : I) → box i ≡ box i
empty i = primComp (λ k → fill i k ≡ fill i k) {φ = i0} (λ j o → follow (fill i j)) (follow b)
test : (i : I) → follow (box i) ≡ empty i
test i j = empty i
|}
        )
        "!=");

  it
    "should infer a square before eta adds another interval and check both \
     edges" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source left right result equation =
        Printf.sprintf
          {|module Demo where
open import Agda.Primitive.Cubical using (I)
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
data S : Set where
  b : S
  l : b ≡ b
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
family : I → Set
family i = l i ≡ l i
side : b ≡ b
side i = b
extend : PathP family %s %s → %s
extend p i = p i
check : (p : PathP family %s %s) → %s → S
check p q = b
test : S
test = check _ refl
|}
          left right result left right equation
      in
      let path = "PathP family side side" and fn = "(i : I) → family i" in
      let eq = "extend p ≡ (λ i k → l i)" in
      let accept ty equation =
        Source_cases.accepts ~bare:true ~options
          (source "side" "side" ty equation)
      in
      accept path eq;
      accept path "(λ i k → l i) ≡ extend p";
      accept fn eq;
      let reject left right =
        Source_cases.rejects ~bare:true ~options (source left right fn eq)
          "unsolved metavariable"
      in
      reject "l" "side";
      reject "side" "l");

  it "should preserve lossy inference of the first edge of a reoriented cube"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      let source =
        {|module Demo where
open import Agda.Primitive.Cubical using (I; i0; i1)
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
cong : {X Y : Set} (f : X → Y) {x y : X} → x ≡ y → f x ≡ f y
cong f p i = f (p i)
SquareP :
  (A : I → I → Set)
  {a₀₀ : A i0 i0} {a₀₁ : A i0 i1} (a₀₋ : PathP (λ j → A i0 j) a₀₀ a₀₁)
  {a₁₀ : A i1 i0} {a₁₁ : A i1 i1} (a₁₋ : PathP (λ j → A i1 j) a₁₀ a₁₁)
  (a₋₀ : PathP (λ i → A i i0) a₀₀ a₁₀) (a₋₁ : PathP (λ i → A i i1) a₀₁ a₁₁)
  → Set
SquareP A a₀₋ a₁₋ a₋₀ a₋₁ = PathP (λ i → PathP (λ j → A i j) (a₋₀ i) (a₋₁ i)) a₀₋ a₁₋
module _ {A B : Set}{a : A}(f : A → B) where
  goal : {b c : A}{a' b' c' : B}
    (pa : f a ≡ a')(pb : f b ≡ b')(pc : f c ≡ c')
    {p  : a  ≡ b }(q  r  : b  ≡ c )
    {p' : a' ≡ b'}{q' r' : b' ≡ c'}
    (h   : PathP (λ i → pa i ≡ pb i) (cong f p) p')
    (h'  : PathP (λ i → pb i ≡ pc i) (cong f q) q')
    (h'' : PathP (λ i → pb i ≡ pc i) (cong f r) r')
    (sqr  : PathP (λ i → p  i ≡ q  i) p  r)
    (sqr' : PathP (λ i → p' i ≡ q' i) p' r')
    → Set
  goal pa pb pc q r h h' h'' sqr sqr' = B
  make :
    (b : A)(p : a ≡ b)
    (c : A)(q : b ≡ c)
    (a' : B)(pa : f a ≡ a')
    (b' : B)(pb : f b ≡ b')
    (c' : B)(pc : f c ≡ c')
    (r : b ≡ c)(sqr  : PathP (λ i → p  i ≡ q  i) p r)
    (p' : a' ≡ b')(h   : PathP (λ i → pa i ≡ pb i) (cong f p) p')
    (q' : b' ≡ c')(h'  : PathP (λ i → pb i ≡ pc i) (cong f q) q')
    (r' : b' ≡ c')(h'' : PathP (λ i → pb i ≡ pc i) (cong f r) r')
    (sqr' : PathP (λ i → p' i ≡ q' i) p' r')
    (hsqr : SquareP (λ i j → h i j ≡ h' i j) (λ i j → f (sqr i j)) sqr' h h'')
    → goal pa pb pc q r h h' h'' sqr sqr'
  make b p c q a' pa b' pb c' pc r sqr p' h q' h' r' h'' sqr' hsqr = a'
  use :
    ∀ {b c a' b' c' pa pb pc} p q r {p' q' r' h h' h''} sqr {sqr'}
    (hsqr : SquareP (λ i j → f (sqr i j) ≡ sqr' i j)
      (λ i j → h j i) (λ i j → h'' j i) (λ i j → h j i) (λ i j → h' j i))
    → goal {b = b} {c = c} {a' = a'} {b' = b'} {c' = c'}
        pa pb pc q r {p' = p'} {q' = q'} {r' = r'} h h' h'' sqr sqr'
  use {b} {c} {a'} {b'} {c'} {pa} {pb} {pc} p q r {p'} {q'} {r'} {h} {h'} {h''} sqr {sqr'} hsqr =
    make b p c q a' _ b' pb c' pc r sqr p' _ q' h' r' h'' sqr' (λ i j k → hsqr j k i)
|}
      in
      Source_cases.accepts ~bare:true ~options source);

  it "should infer a line on a reconstructed pair only after both faces agree"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let accepts body = Source_cases.accepts ~options ~bare:true body in
      let rejects body =
        Source_cases.rejects ~options ~bare:true body "unsolved metavariable"
      in
      let prelude =
        {|open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Primitive.Cubical using (I)

data S : Set where
  b c : S
  l : b ≡ b
  r : b ≡ c
  t : c ≡ b

Pair : Set
Pair = Σ S (λ _ → S)

refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x

|}
      in
      let line equation =
        prelude
        ^ Printf.sprintf
            {|image : (Pair → b ≡ b) → Pair → I → S
image p x i = p (fst x , snd x) i

check : (p : Pair → b ≡ b) → %s → S
check p _ = b

test : S
test = check _ refl
|}
            equation
      in
      accepts (line "image p ≡ (λ x i → l i)");
      accepts (line "(λ x i → l i) ≡ image p");
      rejects (line "image p ≡ (λ x i → t i)");
      rejects (line "image p ≡ (λ x i → r i)");
      let fields argument rhs =
        prelude
        ^ Printf.sprintf
            {|module _ (f : S → b ≡ b) where
  image : (Pair → b ≡ b) → Pair → Pair → I → S
  image p x y i = p (%s) i

  check : (p : Pair → b ≡ b) → image p ≡ (λ x y i → f (%s) i) → S
  check p _ = b

  test : S
  test = check _ refl
|}
            argument rhs
      in
      accepts (fields "fst x , snd x" "snd x");
      rejects (fields "fst x , fst x" "snd x");
      rejects (fields "fst x , snd y" "snd x");
      rejects (fields "fst x , snd x" "snd y");
      rejects
        (prelude
       ^ {|record No : Set where
  no-eta-equality
  constructor box
  field
    first second : S
open No using (first; second)

module _ (f : No → b ≡ b) where
  image : (No → b ≡ b) → No → I → S
  image p x i = p (box (first x) (second x)) i

  check : (p : No → b ≡ b) → image p ≡ (λ x i → f x i) → S
  check p _ = b

  test : S
  test = check _ refl
|}
        ));

  it "should compose a split in a tagged pair with a fixed second field"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source field composition face wall start =
        Printf.sprintf
          {|open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (I; primComp; primHComp; primINeg)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Bool using (Bool)

data D (A : Set) : Set where
  l r : A → D A
  edge : (a : A) → l a ≡ r a

data Outer (A : Set) : Set where
  tag : A → Outer A

act : {A B : Set} → (A → %s → B) → Outer (Σ (D A) (λ _ → %s)) → D B
act f (tag (l x , y)) = l (f x y)
act f (tag (r x , y)) = r (f x y)
act f (tag (edge x j , y)) = edge (f x y) j

module _ {A B : Set} (f g : A → %s → B) (x : A) (y z : %s) (i : I) where
  left = act f (tag (primHComp {φ = i} (λ j _ → edge x j) (l x) , y))
  test : left ≡ %s {φ = %s} (λ j _ → %s) (l (%s))
  test _ = left
|}
          field field field field composition face wall start
      in
      let comp = "primComp (λ _ → D B)" in
      let mapped = "edge (f x y) j" in
      Source_cases.accepts ~options ~bare:true
        (source "Bool" comp "i" mapped "f x y");
      let reject body =
        Source_cases.rejects ~options ~bare:true body "at the endpoint i1"
      in
      reject (source "Bool" comp "i" "edge (g x y) j" "g x y");
      reject (source "Bool" comp "i" "edge (f x z) j" "f x z");
      reject (source "Bool" comp "i" "l (f x y)" "f x y");
      reject (source "Bool" comp "primINeg i" mapped "f x y");
      reject (source "Bool" "primHComp" "i" mapped "f x y");
      reject (source "A" comp "i" mapped "f x y"));

  it
    "should keep both fixed endpoints when transporting an interval constructor"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source face point result =
        Printf.sprintf
          {|open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using
  (I; i0; i1; primIMax; primINeg; primHComp; primTransp)

data D (A : Set) : Set where
  l r : D A
  edge : (a : A) → l ≡ r

module _ {A : Set} (x y : A) (i k : I) where
  left = primTransp (λ _ → D A) %s (edge x %s)
  test : left ≡ %s
  test _ = left
|}
          face point result
      in
      let forward =
        "primHComp {φ = primIMax (primINeg i) i} (λ _ → λ { (i = i0) → l ; (i \
         = i1) → r }) (edge (primTransp (λ _ → A) i0 x) i)"
      in
      let backward face arg =
        Printf.sprintf
          "primHComp {φ = primIMax i (primINeg i)} (λ _ → λ { (i = i0) → r ; \
           (i = i1) → l }) (edge (primTransp (λ _ → A) %s %s) (primINeg i))"
          face arg
      in
      let accepts body = Source_cases.accepts ~options ~bare:true body in
      let rejects body =
        Source_cases.rejects ~options ~bare:true body "at the endpoint i1"
      in
      accepts (source "i0" "i" forward);
      accepts (source "i" "(primINeg i)" (backward "i" "x"));
      rejects (source "i0" "i" "edge (primTransp (λ _ → A) i0 x) i");
      rejects (source "i0" "i" (backward "i0" "x"));
      rejects (source "i" "(primINeg i)" (backward "i" "y"));
      rejects (source "k" "(primINeg i)" (backward "k" "x")));

  it
    "should use heterogeneous composition before a second higher inductive \
     split" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source wall =
        Printf.sprintf
          {|open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (I; primHComp; primTransp)

data D (A : Set) : Set where
  l r : D A
  edge : (a : A) → l ≡ r

data C : Set where
  b : C
  loop : b ≡ b

act : {A B : Set} → (A → B) → D A → D B
act f l = l
act f r = r
act f (edge x j) = edge (f x) j

observe : {A : Set} → D A → C
observe l = b
observe r = b
observe (edge a i) = loop i

module _ {A B : Set} (f : A → B) (x : A) (i : I) where
  left = observe (act f (primHComp {φ = i} (λ j _ → edge x j) l))
  test : left ≡ primHComp {φ = i} (λ j _ → %s) b
  test _ = left
|}
          wall
      in
      Source_cases.accepts ~options ~bare:true
        (source "observe (primTransp (λ _ → D B) j (edge (f x) j))");
      Source_cases.rejects ~options ~bare:true (source "loop j")
        "at the endpoint i1");

  it "should compare two compositions after the same higher inductive split"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source arg face side base =
        Printf.sprintf
          {|open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data D (A : Set) : Set where
  l r : A → D A
  push : (x : A) → l x ≡ r x
out : {A : Set} → (A → A) → D A → A
out f (l a) = f a
out f (r a) = f a
out f (push a i) = f a
module _ (A : Set) (f g : A → A) (x y : A) (p : x ≡ y) (i k : I) where
  left : A
  left = out f (primHComp {φ = i} (λ j o → l (p j)) (l x))
  test : left ≡ out %s (primHComp {φ = %s} (λ j o → %s) (%s))
  test j = left
|}
          arg face side base
      in
      let accepts body = Source_cases.accepts ~options ~bare:true body in
      accepts (source "f" "i" "r (p j)" "r x");
      accepts (source "f" "i" "push (p j) k" "push x k");
      let reject body =
        Source_cases.rejects ~options ~bare:true body "at the endpoint i1"
      in
      reject (source "g" "i" "r (p j)" "r x");
      reject (source "f" "primINeg i" "r (p j)" "r x");
      reject (source "f" "i" "push x k" "push x k");
      reject (source "f" "i" "r (p j)" "r (p (primINeg i))"))
