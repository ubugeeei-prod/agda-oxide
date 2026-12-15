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
  it "should refine both indices before checking points and path boundaries"
    (fun () ->
      let copy diagonal line =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data T (A : Set) : A → A → Set where
  refl : (x : A) → T A x x
  point : (x y : A) → T A x y
  end : (x y : A) → T A x y
  line : (x y : A) → point x y ≡ end x y
copy : {x y : Bool} → T Bool x y → T Bool x y
copy (refl x) = |}
        ^ diagonal
        ^ {|
copy (point x y) = point x y
copy (end x y) = end x y
copy (line x y i) = |}
        ^ line ^ "\n"
      in
      let good = copy "refl x" in
      accepts ~bare:true (good "line x y i");
      rejects ~bare:true (copy "refl true" "line x y i") "!=<";
      rejects ~bare:true (good "line y x i") "!=<";
      rejects ~bare:true (good "end x y") "at the endpoint i0";
      rejects ~bare:true (good "point x y") "at the endpoint i1");
  it "should preserve fixed successor indices while checking both faces"
    (fun () ->
      let points =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data T : Nat → Set where
  a : (n : Nat) → T (suc (suc n))
  b : (n : Nat) → T (suc (suc n))
|}
      in
      let copy line =
        points
        ^ {|  line : (n : Nat) → a n ≡ b n
copy : {n : Nat} → T n → T n
copy (a n) = a n
copy (b n) = b n
copy (line n i) = |}
        ^ line ^ "\n"
      in
      accepts ~bare:true (copy "line n i");
      rejects ~bare:true (copy "line (suc n) i") "!=<";
      rejects ~bare:true (copy "a n") "at the endpoint i1";
      rejects ~bare:true (copy "b n") "at the endpoint i0";
      rejects ~bare:true
        (points
       ^ {|  line : (n m : Nat) (p : n ≡ m) → PathP (λ i → T (suc (suc (p i)))) (a n) (b m)
|}
        )
        "unsupported: higher inductive types");
  it "should require builtin successor for a compound index" (fun () ->
      rejects ~bare:true
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data Nat : Set where
  zero : Nat
  suc : Nat → Nat
data T : Nat → Set where
  a : (n : Nat) → T (suc (suc n))
  b : (n : Nat) → T (suc (suc n))
  line : (n : Nat) → a n ≡ b n
|}
        "unsupported: higher inductive types");
  it "should check a square whose moving side is under a point constructor"
    (fun () ->
      let family =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical

module Family (X : Set) (x₀ : X) where
  data J : Nat → Set where
    nil : J 0
    add : {n : Nat} → X → J n → J (suc n)
    up : {n : Nat} → J n → J (suc n)
    dist : {n : Nat} → (x : X) (xs : J n) → up (add x xs) ≡ add x (up xs)
    unit : {n : Nat} → (xs : J n) → up xs ≡ add x₀ xs
    coh : {n : Nat} → (xs : J n) → PathP (λ i → up (unit xs i) ≡ add x₀ (up xs)) (unit (up xs)) (dist x₀ xs)
|}
      in
      let copy side =
        family
        ^ {|  copy : {n : Nat} → J n → J n
  copy nil = nil
  copy (add x xs) = add x xs
  copy (up xs) = up xs
  copy (dist x xs i) = dist x xs i
  copy (unit xs i) = unit xs i
  copy (coh xs i j) = |}
        ^ side ^ "\n"
      in
      accepts ~bare:true (copy "coh xs i j");
      rejects ~bare:true (copy "dist x₀ xs j") "at the endpoint i0";
      rejects ~bare:true (copy "unit (up xs) j") "at the endpoint i1";
      let side term =
        family
        ^ {|  side : {n : Nat} → (xs : J n) (i : I) → coh xs i i0 ≡ up (unit xs i)
  side xs i j = |}
        ^ term ^ "\n"
      in
      accepts ~bare:true (side "up (unit xs i)");
      rejects ~bare:true (side "up (up xs)") "at the endpoint i0");
  it "should follow a reversed constructor line under the right point"
    (fun () ->
      accepts ~bare:true
        (cubical
       ^ {|  end : A → T A
  wrap : T A → T A
  line : (x : A) → point x ≡ end x
  start : (x : A) → point x ≡ wrap (point x)
  finish : (x : A) → point x ≡ wrap (end x)
  square : (x : A) → PathP (λ i → point x ≡ wrap (line x (primINeg i))) (finish x) (start x)
|}
        ));
  it "should replay both directions of a loop carried by a point" (fun () ->
      let header =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
import Agda.Builtin.Bool as B
import Agda.Builtin.Cubical.Path as P
import Agda.Primitive.Cubical as I

refl : ∀ {A : Set} {x : A} → P._≡_ x x
refl {x = x} i = x

turn : (x : B.Bool) → P._≡_ x x
turn B.false = refl
turn B.true = refl

data D : Set where
  point : B.Bool → D
|}
      in
      let cell side edges =
        "  cell : (x : B.Bool) → P.PathP (λ i → P._≡_ (point x) (point (" ^ side
        ^ "))) " ^ edges ^ "\n"
      in
      let reversed = "turn x (I.primINeg i)" in
      let copy side clause =
        header ^ cell side "refl refl"
        ^ {|copy : D → D
copy (point x) = point x
|} ^ clause ^ "\n"
      in
      let body expr = "copy (cell x i j) = " ^ expr in
      let same = body "cell x i j" in
      accepts ~bare:true (copy "turn x i" same);
      accepts ~bare:true
        (copy reversed same
       ^ {|side : (x : B.Bool) (i : I.I) → P._≡_ (cell x i I.i1) (point (turn x (I.primINeg i)))
side x i = refl
|}
        );
      rejects ~bare:true (copy reversed (body "point x")) "at the endpoint i1";
      rejects ~bare:true
        (copy reversed (body "cell x (I.primINeg i) j"))
        "at the endpoint i1";
      rejects ~bare:true (copy reversed "") "incomplete pattern matching";
      rejects ~bare:true
        (copy reversed (body "copy (cell x i j)"))
        "termination checking failed";
      let unsupported = "unsupported: higher inductive types" in
      rejects ~bare:true
        (header ^ cell "turn B.false i" "refl refl")
        unsupported;
      rejects ~bare:true
        (header ^ cell "turn x (I.primIMax i (I.primINeg i))" "refl refl")
        unsupported;
      rejects ~bare:true
        (header ^ "  line : (x : B.Bool) → P._≡_ (point x) (point x)\n"
        ^ cell reversed "(line x) refl")
        unsupported);
  it "should transport both the wall and base of a higher inductive box"
    (fun () ->
      let source face coordinate =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
import Agda.Builtin.Cubical.Path as P
import Agda.Primitive.Cubical as I

data D (X : Set) : Set where
  p : X → D X
  l : (x : X) → P._≡_ (p x) (p x)

module _ (X : I.I → Set) (x : X I.i0) where
  box : I.I → D (X I.i0)
  box i = I.primHComp (λ j → λ { (i = I.i0) → l x j }) (p x)
  move : D (X I.i0) → D (X I.i1)
  move t = I.primTransp (λ k → D (X k)) I.i0 t

  mapped : I.I → D (X I.i1)
  mapped i = I.primHComp (λ j → λ { (i = %s) → move (l x %s) }) (p (I.primTransp X I.i0 x))
  same : (i : I.I) → P._≡_ (move (box i)) (mapped i)
  same i j = mapped i
|}
          face coordinate
      in
      accepts ~bare:true (source "I.i0" "j");
      rejects ~bare:true (source "I.i1" "j") "at the endpoint i0";
      rejects ~bare:true (source "I.i0" "(I.primINeg j)") "at the endpoint i0");
  it "should distinguish an arbitrary path field from a constructor line"
    (fun () ->
      rejects ~bare:true
        (cubical
       ^ {|  end : T A
  line : (x : A) → point x ≡ end
  square : (x y : A) (p : x ≡ y) → PathP (λ i → point (p i) ≡ end) (line x) (line y)
|}
        )
        "unsupported: higher inductive types");
  it "should keep two moving arguments outside the supported square fragment"
    (fun () ->
      rejects ~bare:true
        (cubical
       ^ {|  end : A → T A
  pair : T A → T A → T A
  line : (x : A) → point x ≡ end x
  start : (x : A) → pair (point x) (point x) ≡ point x
  finish : (x : A) → pair (end x) (end x) ≡ point x
  square : (x : A) → PathP (λ i → pair (line x i) (line x i) ≡ point x) (start x) (finish x)
|}
        )
        "unsupported: higher inductive types");
  it "should refine a path indexed by a parameter applied to a fixed field"
    (fun () ->
      let header =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
module _ (f : Bool → Bool) where
  data T : Bool → Set where
    a : (x : Bool) → T (f x)
    b : (x : Bool) → T (f x)
|}
      in
      let copy body =
        header
        ^ {|    line : (x : Bool) → a x ≡ b x
  copy : {x : Bool} → T x → T x
  copy (a x) = a x
  copy (b x) = b x
  copy (line x i) = |}
        ^ body ^ "\n"
      in
      accepts ~bare:true (copy "line x i");
      rejects ~bare:true (copy "line true i") "!=<";
      rejects ~bare:true (copy "a x") "at the endpoint i1";
      rejects ~bare:true (copy "b x") "at the endpoint i0";
      rejects ~bare:true
        (header
       ^ {|    line : (x y : Bool) (p : x ≡ y) → PathP (λ i → T (f (p i))) (a x) (b y)
|}
        )
        "unsupported: higher inductive types");
  it "should preserve fixed indices through projections and field applications"
    (fun () ->
      let header =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
open import Agda.Primitive.Cubical
record Patch : Set where
  field object : Bool
record Coverage : Set where
  no-eta-equality
  field covers : Bool → Σ Bool (λ _ → Bool → Σ Bool (λ _ → Bool → Patch))
module _ (J : Coverage) where
  index : Bool → Bool → Bool → Bool
  index c d i = Patch.object (snd (snd (Coverage.covers J c) d) i)
  data T : Bool → Set where
    pt : (x : Bool) → T x
|}
      in
      let line body =
        header
        ^ {|    line : (c d : Bool) (p : Σ ((j : Bool) → T (index c d j)) (λ _ → Bool)) (i : Bool)
         → pt (index c d i) ≡ fst p i
  check : (c d : Bool) (p : Σ ((j : Bool) → T (index c d j)) (λ _ → Bool)) (i : Bool)
        → line c d p i i1 ≡ fst p i
  check c d p i k = |}
        ^ body ^ "\n"
      in
      accepts ~bare:true (line "fst p i");
      rejects ~bare:true (line "pt (index c d i)") "at the endpoint i0";
      rejects ~bare:true
        (header
       ^ {|    line : (c d x y : Bool) (p : x ≡ y)
         → PathP (λ i → T (index c d (p i))) (pt (index c d x)) (pt (index c d y))
|}
        )
        "unsupported: higher inductive types");
  it "should leave paths with moving indices unsupported" (fun () ->
      rejects ~bare:true
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data T (A : Set) : A → A → Set where
  point : (x y : A) → T A x y
  path : (x y z : A) (p : x ≡ y) → PathP (λ i → T A (p i) z) (point x z) (point y z)
|}
        "unsupported: higher inductive types");
  it "should check both faces after applying a function-valued path constructor"
    (fun () ->
      let example body =
        cubical
        ^ {|  end : A → T A
  line : point ≡ end
copy : T Bool → T Bool
copy (point x) = point x
copy (end x) = end x
copy (line i x) = |}
        ^ body ^ "\n"
      in
      accepts ~bare:true
        (example "line i x"
       ^ {|
inside : (x : Bool) (i : I) → copy (line i x) ≡ line i x
inside x i j = line i x
|}
        );
      rejects ~bare:true (example "end x") "at the endpoint i0";
      rejects ~bare:true (example "point x") "at the endpoint i1";
      rejects ~bare:true (example "line i true") "at the endpoint i0");
  it "should check positivity of fields inside named path families" (fun () ->
      rejects ~bare:true
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Primitive.Cubical
bad : Set → I → Set
bad X _ = (X → Nat) → X
data T : Set where
  pt : T
  e : PathP (bad T) (λ _ → pt) (λ _ → pt)
|}
        "not strictly positive");
  it "should compute all four boundaries of a square constructor" (fun () ->
      accepts ~bare:true
        (square
       ^ {|
start : {A : Set} (x y : T A) (p q : x ≡ y) → squash x y p q i0 ≡ p
start x y p q i = p
end : {A : Set} (x y : T A) (p q : x ≡ y) → squash x y p q i1 ≡ q
end x y p q i = q
bottom : {A : Set} (x y : T A) (p q : x ≡ y) (i : I) → squash x y p q i i0 ≡ x
bottom x y p q i j = x
top : {A : Set} (x y : T A) (p q : x ≡ y) (i : I) → squash x y p q i i1 ≡ y
top x y p q i j = y
|}
        );
      rejects ~bare:true
        (square
       ^ {|
bad : {A : Set} (x y : T A) (p q : x ≡ y) → squash x y p q i1 ≡ p
bad x y p q i = p
|}
        )
        "at the endpoint i0");
  it "should check both endpoints of a line inside a dependent pair" (fun () ->
      let example body =
        cubical
        ^ {|  end : A → T A
  line : (a : A) → point a ≡ end a
open import Agda.Builtin.Sigma
copy : Σ Bool (λ _ → T Bool) → T Bool
copy (b , point x) = point x
copy (b , end x) = end x
copy (b , line x i) = |}
        ^ body ^ "\n"
      in
      accepts ~bare:true
        (example "line x i"
       ^ {|
inside : (b x : Bool) (i : I) → copy (b , line x i) ≡ line x i
inside b x i j = line x i
|}
        );
      rejects ~bare:true (example "end x") "at the endpoint i0";
      rejects ~bare:true (example "point x") "at the endpoint i1";
      rejects ~bare:true (example "line b i") "at the endpoint i0");
  it "should use the datatype to disambiguate overloaded path endpoints"
    (fun () ->
      let pair =
        {|{-# OPTIONS --cubical --safe #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool
open import Agda.Builtin.Sigma
variable B : Set
data Pair (A : Set) : Set where
  _,_ : A → A → Pair A
|}
      in
      let swap type_ = pair ^ "  swap : " ^ type_ ^ "\n" in
      accepts ~bare:true (swap "(x y : A) → (x , y) ≡ (y , x)");
      rejects ~bare:true (swap "(x y : Bool) → (x , y) ≡ (y , x)") "Bool !=< A";
      rejects ~bare:true
        (swap "(x y : Bool) → _≡_ {A = Pair Bool} (x , y) (y , x)")
        "applied to the declared parameters";
      rejects ~bare:true
        (swap "(x y : A) → _≡_ {A = B} (x , y) (y , x)")
        "unsupported: higher inductive types";
      rejects ~bare:true
        (pair
       ^ "same : ∀ {A : Set} (x y : A) → (x , y) ≡ (x , y)\n\
          same x y i = x , y\n")
        "ambiguous constructor");
  it "should check the family and parameters beneath both paths" (fun () ->
      let constructor domain =
        cubical ^ "  squash : (x y : " ^ domain ^ ") (p q : x ≡ y) → p ≡ q\n"
      in
      rejects ~bare:true (constructor "T Bool")
        "applied to the declared parameters";
      rejects ~bare:true (constructor "A") "unsupported: higher inductive types");
  it "should check an overloaded line at a parameter and both moving sides"
    (fun () ->
      let source parameter clause =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
import Agda.Primitive.Cubical as I
import Agda.Builtin.Cubical.Path as P
import Agda.Builtin.Nat as N
data Other : Set where
  z : Other
  unit : (x y : Other) → P._≡_ x y
data T (i j : I.I) : Set where
  z : T i j
  a b : T i j → T i j
  unit : (x : T i j) → P._≡_ (a x) (b x)
  rewriteU : (x : T i j) → P._≡_ (unit (b x) i) (b (unit x i))
  square : (x : T i j) →
    P.PathP (λ k → P._≡_ (unit (unit x (I.primIMax i k)) i)
                         (unit (unit x i) (I.primIMax i (I.primIMax j k))))
      (λ k → unit (unit x i) (I.primIMax i (I.primIMin %s k))) (rewriteU x)

toNat : T I.i0 I.i1 → N.Nat
toNat z = 0
toNat (a x) = 1
toNat (b x) = 1
toNat (unit x i) = 1
toNat (rewriteU x i) = 1
%s
|}
          parameter clause
      in
      let clause = "toNat (square x i j) = 1" in
      accepts ~bare:true (source "j" clause);
      rejects ~bare:true (source "i" clause) "higher inductive types";
      rejects ~bare:true (source "j" "") "incomplete pattern matching";
      rejects ~bare:true
        (source "j" "toNat (square x i j) = 0")
        "at the endpoint i0");
  it "should check moving sides of a square with constructor fields" (fun () ->
      let source corner side body =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
module _ (A : Set) (op : A → A → A) where
  data D : Set where
    pt other : D
    line : A → pt ≡ pt
    comp : (a b : A) → PathP (λ j → %s ≡ line b %s) (line a) (line (op a b))
  copy : D → D
  copy pt = pt
  copy other = other
  copy (line a i) = line a i
  copy (comp a b i j) = %s
  test : (a b : A) (i j : I) → copy (comp a b i j) ≡ comp a b i j
  test a b i j k = comp a b i j
|}
          corner side body
      in
      let copy = source "pt" "j" in
      accepts ~bare:true (copy "comp a b i j");
      accepts ~bare:true (source "pt" "(primINeg j)" "comp a b i j");
      rejects ~bare:true
        (source "other" "j" "comp a b i j")
        "unsupported: higher inductive types";
      rejects ~bare:true (copy "comp a b i1 j") "at the endpoint i0";
      rejects ~bare:true (copy "comp a b i0 j") "at the endpoint i1";
      rejects ~bare:true
        (copy "comp a b i (primIMin j (primIMax i (primINeg i)))")
        "at the endpoint i1";
      rejects ~bare:true
        (copy "comp a b i (primIMax j (primIMin i (primINeg i)))")
        "at the endpoint i0";
      rejects ~bare:true
        (copy "copy (comp a b i j)")
        "termination checking failed");
  it "should infer the vertices of a square from its relation parameter"
    (fun () ->
      let cell field corner witness =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)
open import Agda.Primitive.Cubical using (I; i0; i1)
data D (A : Set) {R : A → A → Set} (t : (a b c : A) → R a b → R b c → R a c) : Set where
  pt : (a : A) → D A t
  edge : {a b : A} → R a b → pt a ≡ pt b
  fill : {a b c : A} (r : R a b) (s : R b c) %s→
         PathP (λ j → pt %s ≡ edge %s j) (edge r) (edge (t a b c r s))
|}
          field corner witness
      in
      let moving point =
        cell "" "a" "s"
        ^ Printf.sprintf
            {|module _ (A : Set) {R : A → A → Set} (t : (a b c : A) → R a b → R b c → R a c)
         {a b c : A} (r : R a b) (s : R b c) where
  moving : (i : I) → fill {t = t} r s i i1 ≡ edge s %s
  moving i j = edge s %s
|}
            point point
      in
      accepts ~bare:true (moving "i");
      accepts ~bare:true (cell "" "a" "{t = t} s");
      rejects ~bare:true
        (cell "(u : (a b c : A) → R a b → R b c → R a c) " "a" "{t = u} s")
        "applied to the declared parameters";
      rejects ~bare:true (moving "i0") "at the endpoint i0";
      rejects ~bare:true (cell "" "b" "s") "!=<";
      rejects ~bare:true (cell "" "a" "r") "!=<";
      rejects ~bare:true
        (cell "(f : D A t → A) " "a" "s")
        "not strictly positive");
  let square_edge rhs =
    {|{-# OPTIONS --cubical --safe #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
cong : {A B : Set} {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
cong f p i = f (p i)
{-# INLINE cong #-}
data H (A : Set) : Set where
  η : A → H A
  ε : (a b : A) → a ≡ b → η a ≡ η b
  δ : (a b : A) (p : a ≡ b) → ε a b p ≡ |}
    ^ rhs ^ "\n"
  in
  let delta = square_edge "cong η p" in
  it "should check that the second edge runs in the declared direction"
    (fun () ->
      accepts ~bare:true (square_edge "ε a b p");
      rejects ~bare:true
        (square_edge "cong η (λ i → p (primINeg i))")
        "unsupported: higher inductive types");
  it "should compute a square between an earlier path and a congruence"
    (fun () ->
      accepts ~bare:true
        (delta
       ^ {|
test : {A : Set} (a b : A) (p : a ≡ b) (j : I) → δ a b p i1 j ≡ η (p j)
test a b p j k = η (p j)
west : {A : Set} (a b : A) (p : a ≡ b) (j : I) → δ a b p i0 j ≡ ε a b p j
west a b p j k = ε a b p j
bottom : {A : Set} (a b : A) (p : a ≡ b) (i : I) → δ a b p i i0 ≡ η a
bottom a b p i k = η a
top : {A : Set} (a b : A) (p : a ≡ b) (i : I) → δ a b p i i1 ≡ η b
top a b p i k = η b
|}
        );
      rejects ~bare:true
        (delta
       ^ {|
bad : {A : Set} (a b : A) (p : a ≡ b) (j : I) → δ a b p i0 j ≡ η (p j)
bad a b p j k = η (p j)
|}
        )
        "at the endpoint i0");
  it "should compute all six cube faces and the innermost fourth boundary"
    (fun () ->
      let cells =
        cubical
        ^ {|
  cube : (x y : T A) (p q : x ≡ y) (r s : p ≡ q) → r ≡ s
  cell : (x y : T A) (p q : x ≡ y) (r s : p ≡ q) (t u : r ≡ s) → t ≡ u
module _ {A : Set} (x y : T A) (p q : x ≡ y) (r s : p ≡ q) where
  left : cube x y p q r s i0 ≡ r
  left i = r
  right : cube x y p q r s i1 ≡ s
  right i = s
  front : (i : I) → cube x y p q r s i i0 ≡ p
  front i j = p
  back : (i : I) → cube x y p q r s i i1 ≡ q
  back i j = q
  bottom : (i j : I) → cube x y p q r s i j i0 ≡ x
  bottom i j k = x
  top : (i j : I) → cube x y p q r s i j i1 ≡ y
  top i j k = y
  deep : (t u : r ≡ s) (i j k : I) → cell x y p q r s t u i j k i1 ≡ y
  deep t u i j k l = y
|}
      in
      accepts ~bare:true cells;
      rejects ~bare:true
        (cells
       ^ {|
  wrong : (t u : r ≡ s) (i j k : I) → cell x y p q r s t u i j k i1 ≡ x
  wrong t u i j k l = x
|}
        )
        "at the endpoint i0");
  it "should preserve parameter, positivity and split checks on cubes"
    (fun () ->
      let cube domain =
        cubical ^ "  cube : (x y : " ^ domain
        ^ ") (p q : x ≡ y) (r s : p ≡ q) → r ≡ s\n"
      in
      rejects ~bare:true (cube "T Bool") "applied to the declared parameters";
      rejects ~bare:true (cube "A") "unsupported: higher inductive types";
      rejects ~bare:true
        (cubical
       ^ "  neg : (f : T A → A) (x y : T A) (p q : x ≡ y) (r s : p ≡ q) → r ≡ s\n"
        )
        "not strictly positive";
      rejects ~bare:true
        (cube "T A" ^ "read : T Bool → Bool\nread (point x) = x\n")
        "incomplete pattern matching");
  it "should compute all sides of a square with nested point constructors"
    (fun () ->
      let square =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical

data D : Set where
  pt : D
  s p : D → D
  sp : (z : D) → s (p z) ≡ z
  ps : (z : D) → p (s z) ≡ z
  pair : D → D → D
  edge : (z : D) → pair (s z) (p z) ≡ z
  same : (z : D) → edge z ≡ edge z
  coh : (z : D) → (λ i → s (ps z i)) ≡ |}
      in
      let checked = square ^ "sp (s z)\n" in
      accepts ~bare:true
        (checked
       ^ {|
west : (z : D) (j : I) → coh z i0 j ≡ s (ps z j)
west z j i = s (ps z j)
east : (z : D) (j : I) → coh z i1 j ≡ sp (s z) j
east z j i = sp (s z) j
south : (z : D) (i : I) → coh z i i0 ≡ s (p (s z))
south z i j = s (p (s z))
north : (z : D) (i : I) → coh z i i1 ≡ s z
north z i j = s z
|}
        );
      let wrong proof =
        rejects ~bare:true (checked ^ proof) "at the endpoint i0"
      in
      wrong
        "west : (z : D) (j : I) → coh z i0 j ≡ s (ps z j)\n\
         west z j i = sp (s z) j\n";
      wrong
        "east : (z : D) (j : I) → coh z i1 j ≡ sp (s z) j\n\
         east z j i = s (ps z j)\n";
      wrong
        "south : (z : D) (i : I) → coh z i i0 ≡ s (p (s z))\n\
         south z i j = s z\n";
      wrong
        "north : (z : D) (i : I) → coh z i i1 ≡ s z\n\
         north z i j = s (p (s z))\n";
      rejects ~bare:true (square ^ "sp (p z)\n")
        "unsupported: higher inductive types");
  it "should compute all four sides with a reversed edge" (fun () ->
      let bottle =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data K : Set where
  pt other : K
  h v : pt ≡ pt
  w : other ≡ other
  face : PathP (λ i → h (primINeg i) ≡ h i) v v
west : (j : I) → face i0 j ≡ v j
west j k = v j
east : (j : I) → face i1 j ≡ v j
east j k = v j
south : (i : I) → face i i0 ≡ h (primINeg i)
south i k = h (primINeg i)
north : (i : I) → face i i1 ≡ h i
north i k = h i
|}
      in
      accepts ~bare:true bottle;
      rejects ~bare:true
        (bottle ^ "bad : (i : I) → face i i0 ≡ h i\nbad i j = h i\n")
        "at the endpoint i0");
  it "should allow fixed parameter projections in a square corner" (fun () ->
      let low body =
        {|{-# OPTIONS --cubical --safe #-}
module Demo where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
module _ (A : Set) (B C : Σ Set (λ X → X)) where
  data T : Set where
    base : T
    pair : A → fst B → fst C → T
    left : (a : A) (b : fst B) → pair a b (snd C) ≡ base
    right : (a : A) (c : fst C) → pair a (snd B) c ≡ base
    square : (a : A) → left a (snd B) ≡ right a (snd C)
  low : (a : A) (i : I) → square a i i0 ≡ pair a (snd B) (snd C)
  low a i _ = |}
        ^ body ^ "\n"
      in
      accepts ~bare:true (low "pair a (snd B) (snd C)");
      rejects ~bare:true (low "base") "at the endpoint i0");
  it "should replay earlier squares on the faces of a parameterized cube"
    (fun () ->
      let copy coordinates =
        {|{-# OPTIONS --cubical --safe #-}
module Demo where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
module _ (A : Σ Set (λ X → X)) where
  data T : Set where
    base : T
    pt : fst A → T
    x y z : (a : fst A) → pt a ≡ base
    xy : (a : fst A) → x a ≡ y a
    xz : (a : fst A) → x a ≡ z a
    yz : (a : fst A) → y a ≡ z a
    cell : PathP (λ i → xy (snd A) i ≡ z (snd A)) (xz (snd A)) (yz (snd A))
  copy : T → T
  copy base = base
  copy (pt a) = pt a
  copy (x a i) = x a i
  copy (y a i) = y a i
  copy (z a i) = z a i
  copy (xy a i j) = xy a i j
  copy (xz a i j) = xz a i j
  copy (yz a i j) = yz a i j
  copy (cell i j k) = cell |}
        ^ coordinates ^ "\n"
      in
      accepts ~bare:true (copy "i j k");
      List.iter
        (fun coordinates ->
          rejects ~bare:true (copy coordinates) "at the endpoint")
        [ "i0 j k"; "i1 j k"; "i i0 k"; "i i1 k"; "i j i0"; "i j i1" ]);
  it "should check all six constant faces of a closed cube" (fun () ->
      let flip coordinates =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
data S : Set where
  pt : S
  surf : PathP (λ i → PathP (λ j → pt ≡ pt) refl refl) refl refl
flip : S → S
flip pt = pt
flip (surf i j k) = |}
        ^ coordinates ^ "\n"
      in
      accepts ~bare:true (flip "surf k j i");
      let check lower upper =
        rejects ~bare:true (flip lower) "at the endpoint i0";
        rejects ~bare:true (flip upper) "at the endpoint i1"
      in
      check "surf k j (primIMax i (primIMin j (primINeg j)))"
        "surf k j (primIMin i (primIMax j (primINeg j)))";
      check "surf k (primIMax j (primIMin k (primINeg k))) i"
        "surf k (primIMin j (primIMax k (primINeg k))) i";
      check "surf (primIMax k (primIMin j (primINeg j))) j i"
        "surf (primIMin k (primIMax j (primINeg j))) j i";
      rejects ~bare:true (flip "flip (surf i j k)")
        "termination checking failed for flip");
  it "should keep nonconstant loops outside the constant cube rule" (fun () ->
      (* Agda accepts this cube. Its generic edge is a loop, even though
         both ends of that loop reduce to the same point. *)
      rejects ~bare:true
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
data S : Set where
  pt : S
  loop : pt ≡ pt
  surf : PathP (λ i → PathP (λ j → pt ≡ pt) (λ k → loop k) (λ k → loop k)) refl refl
|}
        "unsupported: higher inductive types");
  it "should infer a local split before checking a square with a constant side"
    (fun () ->
      let lines =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data B : Set where
  pt : B
  loop : pt ≡ pt
  cell : PathP (λ i → pt ≡ loop i) loop (λ j → pt)
copy : B → B
copy = go
  where
  go : _ → _
  go pt = pt
  go (loop i) = loop i
|}
      in
      let square body = lines ^ "  go (cell i j) = " ^ body ^ "\n" in
      accepts ~bare:true (square "cell i j");
      rejects ~bare:true lines "incomplete pattern matching";
      rejects ~bare:true (square "loop j") "at the endpoint i1";
      rejects ~bare:true (square "go (cell i j)") "termination checking failed");
  it "should check a split inside a function path against both sets of faces"
    (fun () ->
      let segment =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool
open import Agda.Primitive.Cubical
data Segment : Set where
  left right : Segment
  edge alt : left ≡ right
id swap : Bool → Segment → Segment
id b x = x
swap b left = left
swap b right = right
swap b (edge i) = alt i
swap b (alt i) = edge i
|}
      in
      let split target coordinate =
        segment ^ "same : " ^ target
        ^ "\n\
           same i b left = left\n\
           same i b right = right\n\
           same i b (edge j) = edge " ^ coordinate ^ "\n"
      in
      let complete target coordinate =
        split target coordinate ^ "same i b (alt j) = alt j\n"
      in
      accepts ~bare:true
        (complete "id ≡ id" "j"
       ^ "interior : (i j : I) → same i true (edge j) ≡ edge j\n\
          interior i j k = edge j\n");
      rejects ~bare:true (complete "swap ≡ id" "j") "at the endpoint i0";
      rejects ~bare:true (complete "id ≡ swap" "j") "at the endpoint i1";
      rejects ~bare:true
        (complete "id ≡ id" "(primIMax j (primIMin i (primINeg i)))")
        "at the endpoint i0";
      rejects ~bare:true
        (complete "id ≡ id" "(primIMin j (primIMax i (primINeg i)))")
        "at the endpoint i1";
      rejects ~bare:true (split "id ≡ id" "j") "incomplete pattern matching");
  it "should require a complete square pattern and compatible faces" (fun () ->
      let read = square ^ "read : T Bool → Bool\nread (point b) = true\n" in
      rejects ~bare:true read "incomplete pattern matching";
      rejects ~bare:true
        (read ^ "read (squash x y p q i) = true\n")
        "too few arguments";
      rejects ~bare:true
        (read ^ "read (squash x y p q i j) = false\n")
        "unsolved constraint");
  it "should check all four faces of a square inside a constructor field"
    (fun () ->
      let points =
        square
        ^ {|data Box : Set where
  wrap : T Bool → Box
copy : Box → T Bool
copy (wrap (point b)) = point b
|}
      in
      let copy = points ^ "copy (wrap (squash x y p q i j)) =\n  " in
      let image =
        "squash (copy (wrap x)) (copy (wrap y)) (λ k → copy (wrap (p k))) (λ k \
         → copy (wrap (q k))) "
      in
      let branch args = copy ^ image ^ args ^ "\n" in
      accepts ~bare:true
        (branch "i j"
       ^ {|inside : (x y : T Bool) (p q : x ≡ y) (i j : I) →
  copy (wrap (squash x y p q i j)) ≡
  |}
       ^ image ^ "i j\ninside x y p q i j l =\n  " ^ image ^ "i j\n");
      rejects ~bare:true points "incomplete pattern matching";
      rejects ~bare:true
        (points ^ "copy (wrap (squash x y p q i)) = " ^ image ^ "i i\n")
        "too few arguments";
      rejects ~bare:true (branch "i1 j") "at the endpoint i0";
      rejects ~bare:true (branch "i0 j") "at the endpoint i1";
      rejects ~bare:true
        (branch "i (primIMax j (primIMin i (primINeg i)))")
        "unsolved constraint";
      rejects ~bare:true
        (branch "i (primIMin j (primIMax i (primINeg i)))")
        "unsolved constraint";
      rejects ~bare:true
        (copy ^ "copy (wrap (squash x y p q i j))\n")
        "termination checking failed");
  it "should check every face of a recursive square and compute inside"
    (fun () ->
      let copy =
        square
        ^ {|
copy : T Bool → T Bool
copy (point b) = point b
copy (squash x y p q i j) = |}
      in
      let branch args =
        copy ^ "squash (copy x) (copy y) (λ k → copy (p k)) (λ k → copy (q k)) "
        ^ args ^ "\n"
      in
      accepts ~bare:true
        (branch "i j"
       ^ {|
inside : (x y : T Bool) (p q : x ≡ y) (i j : I) →
  copy (squash x y p q i j) ≡ squash (copy x) (copy y) (λ k → copy (p k)) (λ k → copy (q k)) i j
inside x y p q i j k = squash (copy x) (copy y) (λ l → copy (p l)) (λ l → copy (q l)) i j
|}
        );
      rejects ~bare:true (branch "i1 j") "at the endpoint i0";
      rejects ~bare:true (branch "i0 j") "at the endpoint i1";
      rejects ~bare:true
        (branch "i (primIMax j (primIMin i (primINeg i)))")
        "unsolved constraint";
      rejects ~bare:true
        (branch "i (primIMin j (primIMax i (primINeg i)))")
        "unsolved constraint";
      rejects ~bare:true
        (copy ^ "copy (squash x y p q i j)\n")
        "termination checking failed");
  it "should reduce earlier point and path clauses on the sides of a square"
    (fun () ->
      let branch body =
        delta
        ^ {|
copy : {A : Set} → H A → H A
copy (η a) = η a
copy (ε a b p i) = ε a b p i
copy (δ a b p i j) = |}
        ^ body ^ "\n"
      in
      accepts ~bare:true
        (branch "δ a b p i j"
       ^ {|
inside : {A : Set} (a b : A) (p : a ≡ b) (i j : I) → copy (δ a b p i j) ≡ δ a b p i j
inside a b p i j k = δ a b p i j
|}
        );
      rejects ~bare:true (branch "ε a b p j") "at the endpoint i1");
  let cube =
    cubical ^ {|
  cube : (x y : T A) (p q : x ≡ y) (r s : p ≡ q) → r ≡ s
|}
  in
  let copy body =
    {|
copy : T Bool → T Bool
copy (point b) = point b
copy (cube x y p q r s i j k) = |}
    ^ body ^ "\n"
  in
  let map_cube =
    {|
  cube (copy x) (copy y)
  (λ u → copy (p u)) (λ u → copy (q u))
  (λ u v → copy (r u v)) (λ u v → copy (s u v)) |}
  in
  it "should reduce a recursive cube clause in the interior" (fun () ->
      accepts ~bare:true
        (cube
        ^ copy (map_cube ^ "i j k")
        ^ {|
inside : (x y : T Bool) (p q : x ≡ y) (r s : p ≡ q) (i j k : I) →
  copy (cube x y p q r s i j k) ≡ cube (copy x) (copy y)
    (λ u → copy (p u)) (λ u → copy (q u))
    (λ u v → copy (r u v)) (λ u v → copy (s u v)) i j k
inside x y p q r s i j k l = cube (copy x) (copy y)
  (λ u → copy (p u)) (λ u → copy (q u))
  (λ u v → copy (r u v)) (λ u v → copy (s u v)) i j k
|}
        ));
  it "should recognize descent in the inferred sides of a cube" (fun () ->
      let inferred =
        "cube _ _ _ _ (λ u v → copy (r u v)) (λ u v → copy (s u v)) "
      in
      accepts ~bare:true (cube ^ copy (inferred ^ "i j k"));
      rejects ~bare:true
        (cube ^ copy (inferred ^ "i1 j k"))
        "at the endpoint i0";
      let keep = cube ^ "keep : T Bool → T Bool → T Bool\nkeep x y = x\n" in
      rejects ~bare:true
        (keep
        ^ copy ("keep (" ^ inferred ^ "i j k) (copy (cube x y p q r s i j k))")
        )
        "termination checking failed");
  it "should check each cube face with two generic coordinates" (fun () ->
      let wrong args message =
        rejects ~bare:true (cube ^ copy (map_cube ^ args)) message
      in
      wrong "i1 j k" "at the endpoint i0";
      wrong "i0 j k" "at the endpoint i1";
      wrong "i (primIMax j (primIMin i (primINeg i))) k" "unsolved constraint";
      wrong "i (primIMin j (primIMax i (primINeg i))) k" "unsolved constraint";
      wrong
        "i j (primIMax k (primIMin (primIMin i (primINeg i)) (primIMin j \
         (primINeg j))))"
        "unsolved constraint";
      wrong
        "i j (primIMin k (primIMax (primIMax i (primINeg i)) (primIMax j \
         (primINeg j))))"
        "unsolved constraint");
  let cell body =
    cubical
    ^ {|
  cell : (x y : T A) (p q : x ≡ y) (r s : p ≡ q) (t u : r ≡ s) → t ≡ u
copy : T Bool → T Bool
copy (point b) = point b
copy (cell x y p q r s t u i j k l) =
  |}
    ^ body ^ "\n"
  in
  let copy_cell args =
    cell
      ("cell _ _ _ _ _ _ (λ a b c → copy (t a b c)) (λ a b c → copy (u a b c)) "
     ^ args)
  in
  it "should compute all coordinates in the interior of a four-dimensional cell"
    (fun () ->
      accepts ~bare:true
        (copy_cell "i j k l"
       ^ {|
inside : (x y : T Bool) (p q : x ≡ y) (r s : p ≡ q) (t u : r ≡ s) (i j k l : I) →
  copy (cell x y p q r s t u i j k l) ≡
  cell (copy x) (copy y) (λ a → copy (p a)) (λ a → copy (q a))
       (λ a b → copy (r a b)) (λ a b → copy (s a b))
       (λ a b c → copy (t a b c)) (λ a b c → copy (u a b c)) i j k l
inside x y p q r s t u i j k l m =
  cell _ _ _ _ _ _ (λ a b c → copy (t a b c)) (λ a b c → copy (u a b c)) i j k l
|}
        );
      rejects ~bare:true
        (cell "copy (cell x y p q r s t u i j k l)")
        "termination checking failed");
  it "should check both faces of each of four independent coordinates"
    (fun () ->
      (* For each later coordinate, mask the change on the preceding
         boundaries so only the selected face can detect it. *)
      let wrong args message = rejects ~bare:true (copy_cell args) message in
      wrong "i1 j k l" "at the endpoint i0";
      wrong "i0 j k l" "at the endpoint i1";
      wrong "i (primIMax j (primIMin i (primINeg i))) k l" "unsolved constraint";
      wrong "i (primIMin j (primIMax i (primINeg i))) k l" "unsolved constraint";
      wrong
        "i j (primIMax k (primIMin (primIMin i (primINeg i)) (primIMin j \
         (primINeg j)))) l"
        "unsolved constraint";
      wrong
        "i j (primIMin k (primIMax (primIMax i (primINeg i)) (primIMax j \
         (primINeg j)))) l"
        "unsolved constraint";
      wrong
        "i j k (primIMax l (primIMin (primIMin (primIMin i (primINeg i)) \
         (primIMin j (primINeg j))) (primIMin k (primINeg k))))"
        "unsolved constraint";
      wrong
        "i j k (primIMin l (primIMax (primIMax (primIMax i (primINeg i)) \
         (primIMax j (primINeg j))) (primIMax k (primINeg k))))"
        "unsolved constraint");
  it "should also descend through the four-dimensional faces of a higher cell"
    (fun () ->
      accepts ~bare:true
        (cubical
       ^ {|
  cell : (x y : T A) (p q : x ≡ y) (r s : p ≡ q) (t u : r ≡ s) (v w : t ≡ u) → v ≡ w
copy : T Bool → T Bool
copy (point b) = point b
copy (cell x y p q r s t u v w i j k l m) =
  cell _ _ _ _ _ _ _ _ (λ a b c d → copy (v a b c d)) (λ a b c d → copy (w a b c d)) i j k l m
|}
        ));
  it "should retain nondecreasing calls even in unused inline arguments"
    (fun () ->
      let whole = "copy (cube x y p q r s i j k)" in
      rejects ~bare:true (cube ^ copy whole) "termination checking failed";
      let keep =
        cube
        ^ {|
keep : T Bool → T Bool → T Bool
keep x y = x
{-# INLINE keep #-}
|}
      in
      let kept arg =
        keep ^ copy ("keep (" ^ map_cube ^ "i j k) (" ^ arg ^ ")")
      in
      accepts ~bare:true (kept "copy x");
      rejects ~bare:true (kept whole) "termination checking failed");
  it "should reconstruct the point enclosing a path field" (fun () ->
      let join branch =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data T (A : Set) : Set where
  up : A → T A
  squash : (x y : T A) → x ≡ y
join : T (T Bool) → T Bool
join (up (up b)) = up b
join (up (squash x y i)) = |}
        ^ branch ^ "\njoin (squash x y i) = squash (join x) (join y) i\n"
      in
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      accepts ~bare:true ~options
        (join "squash (join (up x)) (join (up y)) i"
        ^ {|
inside : (x y : T Bool) (i : I) → join (up (squash x y i)) ≡ squash (join (up x)) (join (up y)) i
inside x y i j = squash (join (up x)) (join (up y)) i
|}
        );
      rejects ~bare:true ~options
        (join "squash (join (up x)) (join (up x)) i")
        "at the endpoint i1";
      rejects ~bare:true ~options
        (join "join (up (squash x y i))")
        "termination checking failed");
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
  let options = "{-# OPTIONS --erasure #-}\n" in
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
        "SeveralConstructors");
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
        "is not a function type");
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
