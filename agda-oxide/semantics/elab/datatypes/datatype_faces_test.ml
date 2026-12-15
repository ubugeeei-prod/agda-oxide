let accepts, rejects = Source_cases.(accepts, rejects)

let register ~cubical ~square it =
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
      rejects ~bare:true (branch "ε a b p j") "at the endpoint i1")
