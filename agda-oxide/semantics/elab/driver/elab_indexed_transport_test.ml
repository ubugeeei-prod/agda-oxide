let register it =
  it "should transport a dependent path pointwise" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source base =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.HCompU
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
module _ (A : I → Set) (x y : (i : I) → A i) (p q : x i0 ≡ y i0) where
  point : x i1 ≡ y i1
  point j = primComp A (λ i → λ { (j = i0) → x i ; (j = i1) → y i }) (|}
        ^ base
        ^ {| j)
  law : primTransp (λ i → x i ≡ y i) i0 p ≡ point
  law = refl
|}
      in
      Source_cases.accepts ~options ~bare:true (source "p");
      Source_cases.rejects ~options ~bare:true (source "q") "!=<");
  it "should read binary comparison tags without forcing unused proofs"
    (fun () ->
      let source apply =
        {|{-# OPTIONS --safe #-}
module Demo where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
data Flag : Set where
  yes no : Nat → Flag
data Box : Set where
  box : Nat → Box
slow : Nat → Nat
slow zero = zero
slow (suc n) = suc (slow n)
choose : Nat → Nat → Flag
choose m n with m < n | n < m
... | true | _ = yes (slow m)
... | false | true = yes (slow n)
... | false | false = no (slow m)
|}
        ^ apply
        ^ {|
relay : Box → Box → Flag
relay (box m) (box n) with choose m n
... | yes x = no (suc x)
... | no x = yes $ suc x
same : Box → Box → Bool
same m n with relay m n
... | yes _ = true
... | no _ = false
|}
      in
      let common = source {|_$_ : {A B : Set} → (A → B) → A → B
f $ a = f a|} in
      let accept goal = Source_cases.accepts ~bare:true (common ^ goal) in
      let reject goal = Source_cases.rejects ~bare:true (common ^ goal) "!=<" in
      accept
        {|test : same (box 80000) (box 80000) ≡ true
test = refl
other : same (box 80000) (box 80001) ≡ false
other = refl
|};
      reject {|test : same (box 80000) (box 80000) ≡ false
test = refl
|};
      reject {|test : (m n : Box) → same m n ≡ true
test m n = refl
|};
      let get =
        {|get : Box → Box → Nat
get m n with relay m n
... | yes k = k
... | no k = k
|}
      in
      accept (get ^ {|test : get (box 50) (box 50) ≡ 51
test = refl
|});
      reject (get ^ {|test : get (box 50) (box 50) ≡ 50
test = refl
|});
      let ignore_argument =
        source {|_$_ : (Nat → Flag) → Nat → Flag
f $ a = no zero|}
      in
      Source_cases.rejects ~bare:true
        (ignore_argument ^ {|test : same (box 50) (box 50) ≡ true
test = refl
|})
        "!=<");
  it "should project a fixed field after casting along transported reflexivity"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let prelude =
        {|
module Demo where
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Cubical.Path using () renaming (_≡_ to Path)
open import Agda.Primitive.Cubical using (I; i0; primTransp)
open import Agda.Builtin.Nat using (Nat; zero; suc)
toEq : {A : Set} {x y : A} → Path x y → x ≡ y
toEq {x = x} p = primTransp (λ i → x ≡ p i) i0 refl
move : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
move P refl b = b
|}
      in
      let accept body =
        Source_cases.accepts ~bare:true ~options (prelude ^ body)
      in
      let reject body =
        Source_cases.rejects ~bare:true ~options (prelude ^ body) "!=<"
      in
      accept
        {|
data Circle : Set where
  base : Circle
  loop : Path base base
test : {A : Set} {x y : A} (p : Path x y) (P : A → Circle → Set) (u : Σ Circle (P x))
     → fst (move (λ z → Σ Circle (P z)) (toEq p) u) ≡ fst u
test p P u = refl
|};
      reject
        {|
data Circle : Set where
  base : Circle
  loop : Path base base
test : {A : Set} {x y : A} (p : Path x y) (P : A → Circle → Set) (u : Σ Circle (P x))
     → fst (move (λ z → Σ Circle (P z)) (toEq p) u) ≡ base
test p P u = refl
|};
      accept
        {|
data Circle : Set where
  base : Circle
  loop : Path base base
test : {A : Set} {x y : A} (p : Path x y) (i : I)
     → fst (move (λ z → Σ Circle (λ _ → Nat)) (toEq p) (loop i , zero)) ≡ loop i
test p i = refl
|};
      accept
        {|
test : {A : Set} {x y : A} (p : Path x y) (P : A → Nat → Set) (u : Σ Nat (P x))
     → fst (move (λ z → Σ Nat (P z)) (toEq p) u) ≡ fst u
test p P u = refl
|};
      accept
        {|
test : {f g : Nat → Nat} (p : Path f g) (n : Nat)
     → fst (move (λ h → Σ Nat (λ k → h k ≡ f n)) (toEq p) (n , refl)) ≡ n
test p n = refl
|};
      accept
        {|
record R (X Y : Set) : Set where
  field get : Y
open R using (get)
test : {A : Set} {x y : A} (p : Path x y) (P : A → Set) (u : R (P x) Nat)
     → get (move (λ z → R (P z) Nat) (toEq p) u) ≡ get u
test p P u = refl
|};
      reject
        {|
test : {A : Set} {x y : A} (p : Path x y) (P : A → Nat → Set) (u : Σ Nat (P x))
     → fst (move (λ z → Σ Nat (P z)) (toEq p) u) ≡ suc (fst u)
test p P u = refl
|};
      reject
        {|
test : {A : Set} {x y : A} (p : x ≡ y) (P : A → Nat → Set) (u : Σ Nat (P x))
     → fst (move (λ z → Σ Nat (P z)) p u) ≡ fst u
test p P u = refl
|};
      reject
        {|
test : {A : Set} {x y : A} (p : Path x y) (q : x ≡ x) (P : A → Nat → Set) (u : Σ Nat (P x))
     → fst (move (λ z → Σ Nat (P z)) {x} {y} (primTransp (λ i → x ≡ p i) i0 q) u) ≡ fst u
test p q P u = refl
|};
      reject
        {|
test : {A B : Set} {x y : A} (p : Path x y) (u : Σ Nat (λ _ → B))
     → snd (move (λ z → Σ Nat (λ _ → B)) (toEq p) u) ≡ snd u
test p u = refl
|};
      reject
        {|
test : {A B : Set} {x y : A} (p : Path x y) (u : Σ B (λ _ → Nat))
     → fst (move (λ z → Σ B (λ _ → Nat)) (toEq p) u) ≡ fst u
test p u = refl
|};
      reject
        {|
record R (X Y : Set) : Set where
  field get : Y
open R using (get)
test : {A B : Set} {x y : A} (p : Path x y) (u : R Nat B)
     → get (move (λ z → R Nat B) (toEq p) u) ≡ get u
test p u = refl
|};
      reject
        {|
twist : {A : Set} (f : (X : Set) → X → X) (P : A → Set) {x y : A} → x ≡ y → P x → P y
twist f P refl b = f _ b
test : {A : Set} {x y : A} (p : Path x y) (P : A → Nat → Set) (u : Σ Nat (P x))
       (f : (X : Set) → X → X) → fst (twist f (λ z → Σ Nat (P z)) (toEq p) u) ≡ fst u
test p P u f = refl
|});

  it "should observe constructor tags through indexed transport" (fun () ->
      let source =
        {|{-# OPTIONS --cubical --safe #-}
module Demo where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

module _ (A : Set) where
  data R : A → A → Set where
    eq : {x y : A} → x ≡ y → R x y
    lt : {x y : A} → R x y
  wrap : {x y : A} → R x y → Bool → R x y
  wrap (eq _) _ = lt
  wrap lt _ = lt
  tag : {x y : A} → R x y → Bool
  tag (eq _) = false
  tag lt = true
  move : (x y : A) → x ≡ y → R x y → R y y
  move x y p r = primTransp (λ i → R (p i) y) i0 r
|}
      in
      let check goal = Source_cases.accepts ~bare:true (source ^ goal) in
      let reject goal =
        Source_cases.rejects ~bare:true (source ^ goal) "at the endpoint i0"
      in
      check
        {|  direct : (x y : A) (p : x ≡ y) → tag (move x y p (eq p)) ≡ false
  direct x y p i = false
  test : (x y : A) (p : x ≡ y) → tag (wrap (move x y p (eq p)) true) ≡ true
  test x y p i = true
|};
      reject
        {|  test : (x y : A) (p : x ≡ y) → tag (wrap (move x y p (eq p)) true) ≡ false
  test x y p i = false
|};
      reject
        {|  test : (x y : A) (p : x ≡ y) → move x y p lt ≡ lt
  test x y p i = lt
|};
      reject
        {|  test : (x y : A) (p : x ≡ y) (r : R x y) → tag (wrap (move x y p r) true) ≡ true
  test x y p r i = true
|});
  it "should split on a point of a transported loop" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source base endpoint =
        Printf.sprintf
          {|
open import Agda.Builtin.Cubical.Glue
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
data C : Set where
  b : C
  loop : b ≡ b
code : C → Set
code b = Nat
code (loop i) = Nat
walk : b ≡ b
walk = primTransp (λ _ → b ≡ b) i0 loop
test : primTransp (λ i → code (walk i)) i0 %s ≡ %s
test = λ _ → zero
|}
          base endpoint
      in
      Source_cases.accepts ~options ~bare:true (source "zero" "zero");
      let reject base endpoint =
        Source_cases.rejects ~options ~bare:true (source base endpoint) "!="
      in
      reject "1" "zero";
      reject "zero" "1");
  it "should infer the edges of a square inside a cube" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source point =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data D : Set where
  a b : D
test : {p q : a ≡ a} {s : PathP (λ i → p i ≡ q i) (λ _ → a) (λ _ → a)}
       → PathP (λ i → PathP (λ j → s i j ≡ s i j) (λ _ → p i) (λ _ → q i))
            (λ _ _ → a) (λ _ _ → a) → D
test _ = a
ok : D
ok = test (λ i j k → |}
        ^ point ^ ")\n"
      in
      Source_cases.accepts ~options ~bare:true (source "a");
      Source_cases.rejects ~options ~bare:true (source "b") "!= λ");
  it "should infer a constant edge and check both vertices" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source vertices =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data D : Set where
  north south : D
select : {x y : D} {p : x ≡ y} → PathP (λ i → p i ≡ p i) (λ _ → x) (λ _ → y) → D
select {x} _ = x
test : D
test = select |}
        ^ vertices ^ {|(λ i j → north)
ok : test ≡ north
ok i = north
|}
      in
      Source_cases.accepts ~options ~bare:true (source "");
      List.iter
        (fun vertices ->
          Source_cases.rejects ~options ~bare:true (source vertices) "!= λ")
        [ "{x = south} "; "{y = south} " ]);
  it "should compare a mapped split after transport of its base reduces"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source side base argument =
        {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.HCompU
open import Agda.Builtin.Nat
data D : Set where
  pt : D
  loop : pt ≡ pt
data E (A : Set) : Set where
  e : E A
  edge : A → e ≡ e
f : Nat → D → E Nat
f n pt = e
f n (loop i) = edge n i
q : pt ≡ pt
q i = primHComp (λ j → λ { (i = i0) → pt ; (i = i1) → loop j }) pt
r : (n : Nat) → e {Nat} ≡ e
r n i = primComp (λ _ → E Nat) (λ j → λ { (i = i0) → e ; (i = i1) → |}
        ^ side ^ {| }) |} ^ base ^ {|
test : (n : Nat) (i : I) → f |} ^ argument
        ^ {| (q i) ≡ r n i
test n i k = r n i
|}
      in
      Source_cases.accepts ~options ~bare:true (source "edge n j" "e" "n");
      let reject body =
        Source_cases.rejects ~options ~bare:true body "at the endpoint i0"
      in
      reject (source "edge zero j" "e" "n");
      reject (source "edge n j" "(edge n i)" "n");
      reject (source "edge n j" "e" "(suc n)"));
  it "should hold recursor parameters fixed over a composition into Set"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source args face side =
        Printf.sprintf
          {|open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data S : Set where
  base : S
  loop : base ≡ base
rec : ∀ {a} {A : Set a} (x : A) → x ≡ x → S → A
rec x p base = x
rec x p (loop i) = p i
test : (A B : Set) (p q : A ≡ A) (r : B ≡ B) (i : I) →
  rec %s (primHComp {φ = %s} (λ j o → %s) base) ≡
  primHComp {φ = i} (λ j o → p j) A
test A B p q r i k = primHComp {φ = i} (λ j o → p j) A
|}
          args face side
      in
      Source_cases.accepts ~options ~bare:true (source "A p" "i" "loop j");
      let reject body =
        Source_cases.rejects ~options ~bare:true body "at the endpoint i0"
      in
      reject (source "A q" "i" "loop j");
      reject (source "B r" "i" "loop j");
      reject (source "A p" "primINeg i" "loop j");
      reject (source "A p" "i" "base"));
  it "should transport the walls and base of a parameterized HIT" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source ?(move = "(λ i → H (A i) n) i0") extent value =
        Printf.sprintf
          {|module Demo where
open import Agda.Primitive.Cubical renaming (primIMax to _∨_; primINeg to ~_; primHComp to hcomp; primTransp to tr)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
data H {ℓ} (A : Set ℓ) (n : Nat) : Set ℓ where
  pt : A → H A n
  hub : (Bool → H A n) → H A n
  spoke : (f : Bool → H A n) (x : Bool) → hub f ≡ f x
module _ (A : I → Set) (n : Nat) (x y : H (A i0) n) (k : I) where
  move = tr %s
  test : move (hcomp {φ = k ∨ ~ k} (λ _ _ → x) x) ≡
         hcomp {φ = %s} (λ _ _ → move %s) (move %s)
  test _ = hcomp {φ = %s} (λ _ _ → move %s) (move %s)
|}
          move extent value value extent value value
      in
      let accept ?move () =
        Source_cases.accepts ~options ~bare:true (source ?move "k ∨ ~ k" "x")
      in
      accept ();
      accept ~move:"(λ _ → H (A i0) n) k" ();
      accept ~move:"(λ _ → H (A i0) n) (~ k)" ();
      let reject source =
        Source_cases.rejects ~options ~bare:true source "at the endpoint i0"
      in
      reject (source "k" "x");
      reject (source "k ∨ ~ k" "y"));
  it "should expose the computed domain of a split over a composition"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      let source path =
        {|open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Bool
data S : Set where
  base : S
  loop : base ≡ base
D : Bool → Set
D true = S
D false = Bool
rec : ∀ {a} {A : Set a} (x : A) → x ≡ x → D true → A
rec x p base = x
rec x p (loop i) = p i
test : (A : Set) (p q : A ≡ A) (i : I) →
  rec A |}
        ^ path
        ^ {| (primHComp {φ = i} (λ j o → loop j) base) ≡
  primHComp {φ = i} (λ j o → p j) A
test A p q i k = primHComp {φ = i} (λ j o → p j) A
|}
      in
      Source_cases.accepts ~options ~bare:true (source "p");
      Source_cases.rejects ~options ~bare:true (source "q") "at the endpoint i0");
  it "should preserve the index fillers of transported identity proofs"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let setup =
        {|open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
open import Agda.Primitive.Cubical
open import Agda.Builtin.Equality
toEq : {A : Set} {x y : A} → x ≡p y → x ≡ y
toEq {x = x} p = primTransp (λ i → x ≡ p i) i0 refl
cast : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
cast P refl a = a
toPath : {A : Set} {x y : A} → x ≡ y → x ≡p y
toPath {x = x} refl i = x
join : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
join refl q = q
invert : {A : Set} {x y : A} → x ≡ y → y ≡ x
invert refl = refl
data S : Set where
  b : S
  l m : b ≡p b
e : b ≡ b
e = toEq l
index : b ≡p b → b ≡p b
index q n = primHComp (λ j → λ { (n = i0) → b ; (n = i1) → q j }) b
|}
      in
      let check source =
        Source_cases.accepts ~options ~bare:true (setup ^ source)
      in
      let reject source =
        Source_cases.rejects ~options ~bare:true (setup ^ source) "!=<"
      in
      let cast line =
        Printf.sprintf
          {|
compute : (P : S → Set) (u : P b) →
  cast P e u ≡ primTransp (λ i → P (%s i)) i0 (primTransp (λ _ → P b) i0 u)
compute P u = refl
|}
          line
      in
      let path line =
        Printf.sprintf
          {|
compute : (i : I) → toPath e i ≡ %s i
compute i = refl
|} line
      in
      let chain result =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool
compute : cast (λ _ → Bool) (join (join (invert e) e) e) true ≡ %s
compute = refl
|}
          result
      in
      check (cast "index l");
      reject (cast "index m");
      reject (cast "l");
      check (path "index (index l)");
      reject (path "index (index m)");
      reject (path "index l");
      check (chain "true");
      reject (chain "false"));
  it "should cast through the corrected index of a path of types" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let setup =
        {|open import Agda.Primitive.Cubical
open import Agda.Primitive using (Level)
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
open import Agda.Builtin.Equality
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Glue using (isEquiv; equiv-proof; primGlue)
open import Agda.Builtin.Sigma using (_,_; snd)

cast : {ℓ : Level} {A B : Set ℓ} → A ≡ B → A → B
cast refl x = x
toEq : {ℓ : Level} {A B : Set ℓ} → A ≡p B → A ≡ B
toEq {A = A} p = primTransp (λ i → A ≡ p i) i0 refl
index : Bool ≡p Bool → Bool ≡p Bool
index p i = primHComp (λ j → λ { (i = i0) → Bool ; (i = i1) → p j }) Bool

idIsEquiv : isEquiv (λ (x : Bool) → x)
equiv-proof idIsEquiv y =
  (y , (λ _ → y)) , λ z i → snd z (primINeg i) , λ j → snd z (primIMax (primINeg i) j)
swap : Bool → Bool
swap true = false
swap false = true
postulate swapIsEquiv : isEquiv swap

swapPath : Bool ≡p Bool
swapPath i = primGlue Bool (λ { (i = i0) → Bool ; (i = i1) → Bool })
  (λ { (i = i0) → swap , swapIsEquiv ; (i = i1) → (λ x → x) , idIsEquiv })
|}
      in
      let neutral line =
        Printf.sprintf
          {|
compute : (p : Bool ≡p Bool) (x : Bool) →
  cast (toEq p) x ≡ primTransp (λ i → %s i) i0 (primTransp (λ _ → Bool) i0 x)
compute p x = refl
|}
          line
      in
      let concrete result =
        Printf.sprintf
          {|
compute : cast (toEq swapPath) true ≡ %s
compute = refl
|} result
      in
      let check source =
        Source_cases.accepts ~options ~bare:true (setup ^ source)
      in
      check (neutral "index p");
      check (concrete "false");
      Source_cases.rejects ~options ~bare:true (setup ^ concrete "true") "!=<");
  it "should enforce the modality of a type transported by an indexed split"
    (fun () ->
      let source prefix motive clause =
        Printf.sprintf
          {|data Eq {A : Set} (x : A) : A → Set where
  reflEq : Eq x x

%scast : {A : Set} {x y : A} (%sP : A → Set) → Eq x y → P x → P y
cast _ reflEq %s
|}
          prefix motive clause
      in
      let options = "{-# OPTIONS --cubical --erasure #-}\n" in
      let reject clause =
        Source_cases.rejects ~options ~bare:true (source "" "@0 " clause)
          "not usable at the required modality"
      in
      reject "p = p";
      reject "= λ p → p";
      Source_cases.accepts ~options ~bare:true (source "" "" "p = p");
      Source_cases.accepts ~options ~bare:true (source "@0 " "@0 " "p = p");
      Source_cases.accepts ~options:"{-# OPTIONS --with-K --erasure #-}\n"
        ~bare:true (source "" "@0 " "p = p"));
  it "should map independent projections over a higher inductive split"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source line argument second =
        Printf.sprintf
          {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
data C : Set where
  b other : C
  loop : b ≡ b
pair : C → Σ C (λ _ → C)
pair b = b , b
pair other = other , b
pair (loop i) = %s , b
walk : I → C
walk i = primHComp (λ j → λ { (i = i0) → b ; (i = i1) → loop j }) b
still : I → C
still i = primHComp (λ j → λ { (i = i0) → b ; (i = i1) → b }) b
left : (i : I) → fst (pair (%s i)) ≡ walk i
left i _ = walk i
right : (i : I) → snd (pair (walk i)) ≡ %s i
right i _ = %s i
|}
          line argument second second
      in
      Source_cases.accepts ~options ~bare:true (source "loop i" "walk" "still");
      let reject program =
        Source_cases.rejects ~options ~bare:true program "at the endpoint i0"
      in
      reject (source "b" "walk" "still");
      reject (source "loop i" "still" "still");
      reject (source "loop i" "walk" "walk"));
  it "should map higher inductive splits over composition on every face"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source side arg term =
        {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.HCompU
open import Agda.Builtin.Nat
data D : Set where
  pt : D
  loop : pt ≡ pt
data H (A : Set) : Set where
  p : H A
  edge : A → p ≡ p
f : H Nat → D
f p = pt
f (edge n i) = loop i
g : D → D → D
g pt x = x
g (loop i) x = x
q : p {Nat} ≡ p
q i = primHComp (λ j → λ { (i = i0) → p ; (i = i1) → edge zero j }) (edge zero i)
r : pt ≡ pt
r i = primHComp (λ j → λ { (i = i1) → |}
        ^ side
        ^ {| ; (i = i0) → pt }) (loop i)
test : (i : I) → f (q i) ≡ r i
test i k = r i
s : pt ≡ pt
s i = primHComp (λ j → λ { (i = i1) → pt ; (i = i0) → pt }) (loop i)
right : (i : I) → g (r i) |}
        ^ arg
        ^ {| ≡ s i
right i k = s i
F : D → Set
F pt = Nat
F (loop i) = Nat
ok : (n : Nat) → primTransp (λ i → F (r i)) i0 n ≡ n
ok n i = |}
        ^ term ^ "\n"
      in
      Source_cases.accepts ~options ~bare:true (source "loop j" "(loop i)" "n");
      let reject body =
        Source_cases.rejects ~options ~bare:true body "at the endpoint i0"
      in
      reject (source "pt" "(loop i)" "n");
      reject (source "loop j" "pt" "n");
      reject (source "loop j" "(loop i)" "suc n"))
