let accepts, rejects, cubical, interval =
  Elab_check_support_test.(accepts, rejects, cubical, interval)

let register it =
  it "should compare a path constructor with a function under a stuck recursor"
    (fun () ->
      let source body =
        Printf.sprintf
          {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
data T : Set where
  pt : T
  squash : (x y : T) (p q : x ≡p y) → p ≡p q
  other : (x y : T) (p q : x ≡p y) → p ≡p q
S = (x y : T) (p q : x ≡p y) → p ≡p q
copy : S
copy x y p q %s
rec : S → Bool → S
rec h false = h
rec h true = h
test : (b : Bool) → rec squash b ≡p rec copy b
test b i = rec squash b
|}
          body
      in
      accepts ~options:cubical (source "= squash x y p q");
      let reject body =
        rejects ~options:cubical (source body) "at the endpoint i1"
      in
      reject "= other x y p q";
      reject "i = squash x y q p (primINeg i)");
  it "should check recursive path constructors and their boundaries" (fun () ->
      let data =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
data T (A : Set) : Set where
  up : A → T A
  squash : (x y : T A) → x ≡p y
|}
      in
      accepts ~options:cubical
        (data
       ^ {|
p : {A : Set} → (x y : T A) → x ≡p y
p = squash
test : {A : Set} → (x y : T A) → squash x y i0 ≡p x
test x y i = x
|}
        );
      rejects ~options:cubical
        (data ^ "bad : (x y : T Bool) → x ≡p x\nbad x y = squash x y\n")
        "!=";
      rejects ~options:cubical
        (data ^ "only : T Bool → Bool\nonly (up x) = x\n")
        "incomplete pattern matching";
      let recursor =
        data
        ^ {|
rec : {A B : Set} → ((x y : B) → x ≡p y) → (A → B) → T A → B
rec p f (up a) = f a
rec p f (squash x y i) = |}
      in
      accepts ~options:cubical
        (recursor
       ^ {|p (rec p f x) (rec p f y) i
point : {A B : Set} (p : (x y : B) → x ≡p y) (f : A → B) (a : A) → rec p f (up a) ≡p f a
point p f a i = f a
edge : {A B : Set} (p : (x y : B) → x ≡p y) (f : A → B) (x y : T A) (i : I)
     → rec p f (squash x y i) ≡p p (rec p f x) (rec p f y) i
edge p f x y i j = p (rec p f x) (rec p f y) i
|}
        );
      rejects ~options:cubical
        (recursor ^ "p (rec p f x) (rec p f x) i\n")
        "at the endpoint i1";
      rejects ~options:cubical
        (recursor ^ "rec p f (squash x y i)\n")
        "termination checking failed";
      rejects ~options:cubical
        (data ^ "empty : T Bool → Bool\nempty ()\n")
        "unsupported: pattern matching on higher inductive types";
      rejects ~options:cubical
        (data ^ "  neg : (T A → A) → (x y : T A) → x ≡p y\n")
        "not strictly positive";
      rejects ~options:cubical
        (data ^ "  bad : (x y : T Bool) → x ≡p y\n")
        "applied to the declared parameters");
  it "should keep point fields out of recursive path arguments" (fun () ->
      let prefix =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
data T (A : Set) : Set where
  up : A → T A
  squash : (x y : T A) → x ≡p y
module _ {A : Set} where
  rec2 : {B : Set} → ((x y : B) → x ≡p y) → (A → A → B) → T A → T A → B
  rec2 p f (up x) (up y) = f x y
|}
      in
      let outer =
        "  rec2 p f (squash x y i) z = p (rec2 p f x z) (rec2 p f y z) i\n"
      in
      let check a b =
        prefix ^ "  rec2 p f (up x) (squash y z i) = p (rec2 p f (up x) " ^ a
        ^ ") (rec2 p f (up x) " ^ b ^ ") i\n" ^ outer
      in
      accepts ~options:cubical (check "y" "z");
      rejects ~options:cubical (check "y" "y") "at the endpoint i1";
      rejects ~options:cubical (check "z" "z") "at the endpoint i0";
      rejects ~options:cubical (prefix ^ outer) "incomplete pattern matching");
  it "should check path endpoints built from earlier point constructors"
    (fun () ->
      let path =
        interval
        ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n"
      in
      let circle =
        path ^ "data S¹ : Set where\n  base : S¹\n  loop : base ≡p base\n"
      in
      accepts ~options:cubical
        (circle ^ "test : loop i0 ≡p base\ntest i = base\n");
      let join =
        path
        ^ {|
data Join (A : Set) : Set where
  left : A → Join A
  right : Join A
  edge : (a : A) → left a ≡p right
start : {A : Set} (a : A) → edge a i0 ≡p left a
|}
      in
      accepts ~options:cubical
        (join
       ^ "start a i = left a\n\
          end : {A : Set} (a : A) → edge a i1 ≡p right\n\
          end a i = right\n");
      rejects ~options:cubical
        (join ^ "start a i = right\n")
        "at the endpoint i0";
      rejects ~options:cubical
        (circle ^ "only : S¹ → Bool\nonly base = true\n")
        "incomplete pattern matching";
      let recursor =
        join
        ^ {|
start a i = left a
rec : {A B : Set} (f : A → B) (b : B) → ((a : A) → f a ≡p b) → Join A → B
rec f b p (left x) = f x
rec f b p right = b
rec f b p (edge a i) = |}
      in
      accepts ~options:cubical
        (recursor
       ^ {|
  p a i
test : {A B : Set} (f : A → B) (b : B) (p : (a : A) → f a ≡p b) (a : A) (i : I)
     → rec f b p (edge a i) ≡p p a i
test f b p a i j = p a i
|}
        );
      rejects ~options:cubical (recursor ^ "b\n") "at the endpoint i0";
      rejects ~options:cubical (recursor ^ "f a\n") "at the endpoint i1");
  it "should refuse unsupported path constructor targets" (fun () ->
      let path =
        interval
        ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n"
      in
      rejects ~options:cubical
        (path
       ^ "postulate b : Bool\ndata T : Set where\n  t : T\n  p : b ≡p b\n")
        "unsupported: higher inductive types";
      (* Other errors in a constructor type stay errors. *)
      rejects ~options:cubical
        (path ^ "data T : Set where\n  t : T\n  u : missing → T\n")
        "not in scope: missing";
      rejects "data T : Set where\n  t : T\n  u : t → T\n" "not in scope: t");
  it "should compare a system on either side of a constant partial element"
    (fun () ->
      (* Pinned Agda 2.8.0 accepts [back] and rejects it when the system
         is false on the face [i = i1]. *)
      let back value =
        interval
        ^ "open import Agda.Builtin.Cubical.Sub\n\
           back : (i : I) →\n\
          \  Sub Bool (i ∨ ~ i) (λ { (i = i0) → true ; (i = i1) → " ^ value
        ^ " }) →\n  Sub Bool (i ∨ ~ i) (λ _ → true)\nback i x = x\n"
      in
      accepts ~options:cubical (back "true");
      rejects ~options:cubical (back "false") "!=<";
      (* A clause whose face lies inside another face's agrees with it. *)
      accepts ~options:cubical
        (interval
       ^ "open import Agda.Builtin.Cubical.Sub\n\
          two : (i j : I) → Sub Bool (i ∨ (i ∧ j)) (λ _ → true) →\n\
         \  Sub Bool (i ∨ (i ∧ j))\n\
         \    (λ { (i = i1) → true ; (i = i1) (j = i1) → true })\n\
          two i j x = x\n"));
  (* Pinned Agda 2.8.0 gives each verdict below. *)
  it "should compare a partial element on its faces against a variable"
    (fun () ->
      let sub = interval ^ "open import Agda.Builtin.Cubical.Sub\n" in
      let ends left right =
        "(λ { (i = i0) → " ^ left ^ " ; (i = i1) → " ^ right ^ " })"
      in
      let into system =
        "f : (i : I) (u : Partial (i ∨ ~ i) Bool) → Sub Bool (i ∨ ~ i) u →\n\
        \  Sub Bool (i ∨ ~ i) " ^ system ^ "\nf i u x = x\n"
      and from system =
        "g : (i : I) (u : Partial (i ∨ ~ i) Bool) →\n  Sub Bool (i ∨ ~ i) "
        ^ system ^ " → Sub Bool (i ∨ ~ i) u\ng i u x = x\n"
      in
      accepts ~options:cubical
        (sub ^ into (ends "u 1=1" "u 1=1") ^ from (ends "u 1=1" "u 1=1"));
      rejects ~options:cubical (sub ^ into (ends "u 1=1" "true")) "!=<";
      rejects ~options:cubical (sub ^ from (ends "true" "u 1=1")) "!=<");
  (* Pinned Agda 2.8.0 gives each verdict below: upstream compares the
     partial element of [Sub] only where its face holds. *)
  it "should retry every face after installing the local system" (fun () ->
      let system left right =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Primitive.Cubical renaming (primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Sub
open import Agda.Builtin.Bool

module _ (i : I) (extend : (u : Partial (i ∨ ~ i) Bool) → Sub Bool (i ∨ ~ i) u) where
  result : Sub Bool (i ∨ ~ i) (λ _ → true)
  result = inS (primSubOut (extend p))
    where
    p : Partial _ Bool
    p (i = i0) = %s
    p (i = i1) = %s
|}
          left right
      in
      let accepts, rejects = Source_cases.(accepts, rejects) in
      accepts ~bare:true (system "true" "true");
      accepts ~bare:true (system "true" "_");
      rejects ~bare:true (system "false" "true") "false !=< true";
      rejects ~bare:true (system "true" "false") "false !=< true");
  it "should compare the partial element of Sub only on its face" (fun () ->
      let sub =
        interval
        ^ "open import Agda.Builtin.Cubical.Sub\n\
           open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n"
      in
      accepts ~options:cubical
        (sub
       ^ "total : (u : Partial i1 Bool) → Sub Bool i1 u\n\
          total u = inS (u 1=1)\n\
          off : (p : false ≡p true) (i : I) →\n\
         \  Sub Bool i (λ { (i = i1) → true })\n\
          off p i = inS (p i)\n\
          none : (u : Partial i0 Bool) → Sub Bool i0 u\n\
          none u = inS true\n");
      rejects ~options:cubical
        (sub
       ^ "off : (p : false ≡p true) (i : I) →\n\
         \  Sub Bool (~ i) (λ { (i = i0) → true })\n\
          off p i = inS (p i)\n")
        "!=<");
  (* As upstream's [forallFaceMaps], a face atom that is no variable assigns
     nothing, so the system stays stuck there and equals only itself. A
     contradictory conjunction has no face to compare on. *)
  it "should compare a system on a face that is no variable" (fun () ->
      let sub =
        interval ^ "open import Agda.Builtin.Cubical.Sub\npostulate h : I → I\n"
      in
      let system face left right =
        "(primPOr " ^ face ^ " (λ _ → " ^ left ^ ") (λ _ → " ^ right ^ "))"
      in
      let cast formula from into =
        sub ^ "f : (i j : I) → Sub Bool (" ^ formula ^ ") " ^ from
        ^ " →\n  Sub Bool (" ^ formula ^ ") " ^ into ^ "\nf i j x = x\n"
      in
      let stuck = system "(h i) (~ h i)" "true" "true" in
      accepts ~options:cubical (cast "h i ∨ ~ h i" stuck stuck);
      rejects ~options:cubical (cast "h i ∨ ~ h i" "(λ _ → true)" stuck) "!=<";
      rejects ~options:cubical
        (cast "h i ∨ i"
           (system "(h i) i" "true" "true")
           (system "(h i) i" "false" "true"))
        "!=<";
      accepts ~options:cubical
        (cast "(i ∧ i) ∨ j" "(λ _ → true)" (system "(i ∧ i) j" "true" "true"));
      rejects ~options:cubical
        (cast "(i ∧ i) ∨ j" "(λ _ → true)" (system "(i ∧ i) j" "false" "true"))
        "!=<";
      accepts ~options:cubical
        (cast "(i ∧ ~ i) ∨ j" "(λ _ → true)"
           (system "(i ∧ ~ i) j" "false" "true")));
  it "should keep a neutral path application apart from another head" (fun () ->
      let path =
        interval
        ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n\
           postulate\n\
          \  A : Set\n\
          \  a : A\n\
          \  q : I → A\n"
      in
      rejects ~options:cubical
        (path ^ "bad : (p : a ≡p a) (i : I) → p i ≡ q i\nbad p i = refl\n")
        "p i ≡ p i !=< p i ≡ q i";
      rejects ~options:cubical
        (path ^ "bad : (p : a ≡p a) (i : I) → q i ≡ p i\nbad p i = refl\n")
        "q i ≡ q i !=< q i ≡ p i";
      rejects ~options:cubical
        (path
       ^ "bad : (p : a ≡p a) (i : I) (x : A) → x ≡ p i\nbad p i x = refl\n")
        "x ≡ x !=< x ≡ p i";
      rejects ~options:cubical
        (path
       ^ "bad : (p : a ≡p a) (i : I) (x : A) → p i ≡ x\nbad p i x = refl\n")
        "p i ≡ p i !=< p i ≡ x");
  it "should transport an inductive product only at a ready constructor"
    (fun () ->
      let product =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)

same : {A : Set} {x : A} → x ≡p x
same {x = x} _ = x

data Pair (A B : Set) : Set where
  pair : A → B → Pair A B
|}
      in
      accepts ~options:cubical
        (product
       ^ {|
move : (i : I) (n m : ℕ) → primTransp (λ _ → Pair ℕ ℕ) i (pair n m) ≡p pair n m
move i n m = same
|}
        );
      let stuck body = rejects ~options:cubical (product ^ body) "!=" in
      stuck
        {|
neutral : (p : Pair ℕ ℕ) → primTransp (λ _ → Pair ℕ ℕ) i0 p ≡p p
neutral p = same
|};
      stuck
        {|
unknown : (A : Set) (x : A) → primTransp (λ _ → Pair ℕ A) i0 (pair 2 x) ≡p pair 2 x
unknown A x = same
|};
      stuck
        {|
wrong : primTransp (λ _ → Pair ℕ ℕ) i0 (pair 1 2) ≡p pair 2 1
wrong = same
|});

  it "should transport a unary constructor along its own parameter line"
    (fun () ->
      let box =
        interval
        ^ {|
open import Agda.Primitive
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
same : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡p x
same {x = x} _ = x
data Box {ℓ k} (A : Set ℓ) (B : Set k) : Set (ℓ ⊔ k) where
  wrap : A → Box A B
|}
      in
      accepts ~options:cubical
        (box
       ^ {|
move : ∀ {ℓ k} (A : I → Set ℓ) (B : I → Set k) (x : A i0) →
  primTransp (λ i → Box (A i) (B i)) i0 (wrap x) ≡p wrap (primTransp A i0 x)
move A B x = same
nested : (A : Set) (r : I) (x : A) →
  primTransp (λ _ → Box (Box A ℕ) ℕ) r (wrap (wrap x))
  ≡p wrap (wrap (primTransp (λ _ → A) r x))
nested A r x = same
|}
        );
      rejects ~options:cubical
        (box
       ^ {|
wrong : (A : Set) (x : A) → primTransp (λ _ → Box A ℕ) i0 (wrap x) ≡p wrap x
wrong A x = same
|}
        )
        "!=");
  it "should check a dependent field under an interval abstraction" (fun () ->
      let field body =
        {|
{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Cubical.Path using (_≡_)
data S : Set where
  base : S
  loop : base ≡ base

f : S → Σ S (λ x → x ≡ base)
f base = base , (λ j → base)
fst (f (loop i)) = base
snd (f (loop i)) j = |}
        ^ body ^ "\n"
      in
      Source_cases.accepts ~bare:true (field "base");
      Source_cases.rejects ~bare:true (field "loop j") "at the endpoint i0");
  it "should select the endpoint of a path defined by interval clauses"
    (fun () ->
      let boundary rhs =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
data S : Set where
  base : S
  loop : base ≡p base

f : ℕ → Bool
f zero = true
f (suc _) = false

F : S → ℕ → Bool
F base = f
F (loop i) = lemma i
  where
  lemma : f ≡p f
  lemma i zero = true
  lemma i (suc n) = false

G : (s : S) → PathP (λ _ → ℕ → Bool) f (F s) → I → Bool
G base α k = α k 0
G (loop j) α k = α k |}
        ^ rhs ^ "\n"
      in
      (* At j = i0 the coordinate of [lemma j] is substituted after the call
         was opened, so the endpoint must come from the type of [lemma]. *)
      accepts ~options:cubical (boundary "0");
      rejects ~options:cubical (boundary "1") "unsolved constraint");
  it "should move a field under a family stuck on a rigid index" (fun () ->
      let law rhs =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path using () renaming (_≡_ to _≡p_)
same : ∀ {A : Set} {x : A} → x ≡p x
same {x = x} _ = x

data Box (A : Set) (n : ℕ) : Set where
  wrap : A → Box A n

F : ℕ → Set
F zero = ℕ
F (suc _) = Bool

law : (r : I) (n : ℕ) (x y : F n) →
  primTransp (λ _ → Box (F n) n) r (wrap x) ≡p wrap |}
        ^ rhs ^ "\nlaw r n x y = same\n"
      in
      accepts ~options:cubical (law "(primTransp (λ _ → F n) r x)");
      rejects ~options:cubical (law "(primTransp (λ _ → F n) r y)") "!=";
      rejects ~options:cubical (law "x") "!=");
  it "should transport a direct parameter while its index awaits a definition"
    (fun () ->
      let law payload =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path using () renaming (_≡_ to _≡p_)
open import Agda.Builtin.Maybe using (Maybe; just)
same : ∀ {A : Set} {x : A} → x ≡p x
same {x = x} _ = x
F : ℕ → Set
F zero = ℕ
F (suc _) = Bool
index : I → ℕ
law : (x y : F (index i0)) →
  primTransp (λ i → Maybe (F (index i))) i0 (just x) ≡p
  just (primTransp (λ i → F (index i)) i0 |}
        ^ payload ^ {|)
law x y = same
index i = zero
|}
      in
      accepts ~options:cubical (law "x");
      rejects ~options:cubical (law "y") "!=");
  it "should transport a nested point and its projected payload" (fun () ->
      let source transport start finish element =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
import Agda.Primitive.Cubical as I
import Agda.Primitive as L
import Agda.Builtin.Cubical.Path as P
import Agda.Builtin.Sigma as S

module M {ℓ : L.Level} (A : S.Σ (Set ℓ) (λ X → X)) where
  X = S.fst A
  data T (i j : I.I) : Set ℓ where
    z : T i j
    pair : X → T i j → T i j
  data W (i : I.I) : Set ℓ where
    pack : T i (I.primINeg i) → W i

  along : {A B : Set ℓ} → P._≡_ A B → A → B
  along p x = I.primTransp (λ i → p i) I.i0 x
  move : W %s → W %s
  move w = %s w
  base : P._≡_ (move (pack z)) (pack z)
  base i = pack z
  step : (x : X) → P._≡_ (move (pack (pair x z))) (pack (pair %s z))
  step x i = pack (pair %s z)
|}
          start finish transport element element
      in
      let moved = "(I.primTransp (λ _ → X) I.i0 x)" in
      let path = source "along (λ i → W i)" "I.i0" "I.i1" in
      Source_cases.accepts ~bare:true (path moved);
      Source_cases.accepts ~bare:true
        (source "I.primTransp (λ _ → W I.i0) I.i0" "I.i0" "I.i0" moved);
      Source_cases.rejects ~bare:true (path "x") "at the endpoint i0";
      Source_cases.rejects ~bare:true
        (source "I.primTransp (λ i → W i) I.i0" "I.i0" "I.i1" moved)
        "at the endpoint i0");
  it "should transport two independent fields at their own universe levels"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let prelude =
        {|
module Demo where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (I; i0; primTransp)
open import Agda.Builtin.List using (List; []; _∷_)
data Pair {ℓ k : Level} (A : Set ℓ) (B : Set k) : Set (ℓ ⊔ k) where
  pair : A → B → Pair A B
|}
      in
      let accept body =
        Source_cases.accepts ~bare:true ~options (prelude ^ body)
      in
      let reject body =
        Source_cases.rejects ~bare:true ~options (prelude ^ body)
          "at the endpoint i0"
      in
      accept
        {|
move : ∀ {ℓ k} (A : I → Set ℓ) (B : I → Set k) (x : A i0) (y : B i0)
     → primTransp (λ i → Pair (A i) (B i)) i0 (pair x y)
       ≡ pair (primTransp A i0 x) (primTransp B i0 y)
move A B x y i = pair (primTransp A i0 x) (primTransp B i0 y)
list : ∀ {ℓ} (A : I → Set ℓ) (x : A i0) (xs : List (A i0))
     → primTransp (λ i → List (A i)) i0 (x ∷ xs)
       ≡ primTransp A i0 x ∷ primTransp (λ i → List (A i)) i0 xs
list A x xs i = primTransp A i0 x ∷ primTransp (λ j → List (A j)) i0 xs
side : (A : Set) (x : A) (xs : List A) (r : I)
     → primTransp (λ _ → List A) r (x ∷ xs)
       ≡ primTransp (λ _ → A) r x ∷ primTransp (λ _ → List A) r xs
side A x xs r i = primTransp (λ _ → A) r x ∷ primTransp (λ _ → List A) r xs
check : primTransp (λ _ → List (Pair Nat Nat)) i0 (pair 1 2 ∷ []) ≡ pair 1 2 ∷ []
check i = pair 1 2 ∷ []
|};
      reject
        {|
wrong : (A : Set) (x : A) → primTransp (λ _ → Pair A Nat) i0 (pair x 1) ≡ pair x 1
wrong A x i = pair x 1
|};
      reject
        {|
drop : (xs : List Nat) → primTransp (λ _ → List Nat) i0 (1 ∷ xs) ≡ 1 ∷ xs
drop xs i = 1 ∷ xs
|};
      reject
        {|
data Family (A : Set) (B : A → Set) : Set where
  pack : (x : A) → B x → Family A B
drop : (A : Set) (B : A → Set) (x : A) (y : B x)
     → primTransp (λ _ → Family A B) i0 (pack x y) ≡ pack x y
drop A B x y i = pack x y
|};
      reject
        {|
data Flip (A B : Set) : Set where
  link : A → Flip B A → Flip A B
drop : (A B : Set) (x : A) (xs : Flip B A)
     → primTransp (λ _ → Flip A B) i0 (link x xs)
       ≡ link (primTransp (λ _ → A) i0 x) xs
drop A B x xs i = link (primTransp (λ _ → A) i0 x) xs
|});
  it "should transport direct record parameters at the field universe"
    (fun () ->
      let prelude =
        interval
        ^ {|
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to transp)
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
reflp : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡p x
reflp {x = x} = λ i → x
|}
      in
      let box =
        prelude
        ^ {|
record Box {ℓ} (k : Level) (A : Set ℓ) : Set (ℓ ⊔ k) where
  constructor wrap
  field get : A
open Box
|}
      in
      accepts ~options:cubical
        (box
       ^ {|
move : ∀ {ℓ k} (A : I → Set ℓ) (b : Box k (A i0)) →
       get (transp (λ i → Box k (A i)) i0 b) ≡p transp A i0 (get b)
move A b = reflp
constant : ∀ {ℓ k} {A : Set ℓ} (x : A) (r : I) →
       get (transp (λ _ → Box k A) r (wrap x)) ≡p transp (λ _ → A) r x
constant x r = reflp
|}
        );
      accepts ~options:cubical
        (prelude
       ^ {|
record Pair (A B : Set) : Set where
  field first : A
        second : B
open Pair
second-moves : (A B : I → Set) (p : Pair (A i0) (B i0)) →
  second (transp (λ i → Pair (A i) (B i)) i0 p) ≡p transp B i0 (second p)
second-moves A B p = reflp
|}
        );
      accepts ~options:cubical
        (prelude
       ^ {|
open import Agda.Builtin.Sigma
first-moves : (A : I → Set) (B : (i : I) → A i → Set)
              (p : Σ (A i0) (B i0)) →
  fst (transp (λ i → Σ (A i) (B i)) i0 p) ≡p transp A i0 (fst p)
first-moves A B p = reflp
|}
        );
      rejects ~options:cubical
        (box
       ^ {|
wrong : ∀ {ℓ k} {A : Set ℓ} (x : A) →
       get (transp (λ _ → Box k A) i0 (wrap x)) ≡p x
wrong x = reflp
|}
        )
        "!=<";
      rejects ~options:cubical
        (prelude
       ^ {|
record Strict (A : Set) : Set where
  no-eta-equality
  pattern
  field item : A
open Strict
neutral : (A : I → Set) (b : Strict (A i0)) →
  item (transp (λ i → Strict (A i)) i0 b) ≡p transp A i0 (item b)
neutral A b = reflp
|}
        )
        "!=<")
