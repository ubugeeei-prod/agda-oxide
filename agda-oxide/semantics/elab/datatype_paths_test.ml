let accepts, rejects = Source_cases.(accepts, rejects)

let register ~cubical it =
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
        "not strictly positive")
