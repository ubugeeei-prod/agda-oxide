let accepts, rejects, cubical, interval, primitive_module =
  Elab_check_support_test.(accepts, rejects, cubical, interval, primitive_module)

let register it =
  it "should compose a recursor returning a function before applying it"
    (fun () ->
      let source arg section =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical renaming (primIMax to _∨_; primINeg to ~_; primHComp to hcomp)
open import Agda.Builtin.Cubical.Path
data H (A : Set) : Set where
  pt : A → H A
  edge : (a : A) → pt a ≡ pt a
rec : (A : Set) → H A → H A → H A
rec A (pt x) = λ v → v
rec A (edge x i) = λ v → v
module _ (A : Set) (x y z : H A) (k : I) where
  box = hcomp {φ = k ∨ ~ k} (λ _ _ → x) x
  image = primComp (λ _ → H A → H A) {φ = k ∨ ~ k} (λ _ _ → rec A x) (rec A x)
  test : rec A box y ≡ image %s
  test _ = image %s
  section : rec A box ≡ image
  section _ = %s
|}
          arg arg section
      in
      Source_cases.accepts ~options:cubical ~bare:true (source "y" "image");
      Source_cases.rejects ~options:cubical ~bare:true (source "z" "image")
        "at the endpoint i0";
      Source_cases.rejects ~options:cubical ~bare:true (source "y" "λ _ → z")
        "at the endpoint i0");
  it "should compose the fields of an inductive product on opposite faces"
    (fun () ->
      let source left right =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical renaming (primIMax to _∨_; primINeg to ~_; primHComp to hcomp)
open import Agda.Builtin.Cubical.Path
data P (A B : Set) : Set where
  pair : A → B → P A B
data S : Set where
  b : S
  loop : b ≡ b
box : I → P S S
box i = hcomp {φ = ~ i ∨ i} (λ j → λ { (i = i0) → pair (loop j) b ; (i = i1) → pair b (loop j) }) (pair b b)
fst : P S S → S
fst (pair a _) = a
expected : I → S
expected i = hcomp {φ = ~ i ∨ i} (λ j → λ { (i = i0) → %s ; (i = i1) → %s }) b
test : (i : I) → fst (box i) ≡ expected i
test i j = expected i
|}
          left right
      in
      Source_cases.accepts ~options:cubical ~bare:true (source "loop j" "b");
      Source_cases.rejects ~options:cubical ~bare:true (source "b" "loop j")
        "at the endpoint i0");
  it "should unglue a composition and a transport at zero" (fun () ->
      let source (element, face) endpoint =
        Elab_check_support_test.universe
        ^ Printf.sprintf
            {|
open import Agda.Builtin.Cubical.Glue
eq : Nat ≃ Nat
eq = pathToEquiv (λ _ → Nat)
G : I → Set
G j = primGlue Nat {φ = j} (λ _ → Nat) (λ _ → eq)
start : (j : I) → G j
start j = prim^glue {φ = j} {T = λ _ → Nat} {e = λ _ → eq} (λ _ → 0) 0
box line : (j k : I) → G j
box j k = primHComp {A = G j} {φ = k} (λ _ _ → start j) (start j)
line j k = primTransp (λ i → G (primIMax j (primINeg i))) i0 0
move : (j : I) → G j → G j
move j = primTransp (λ _ → G j) i0
twice : (j k : I) → G j
twice j k = move j (move j (start j))
down : I → I → Nat
down j k = prim^unglue {φ = j} {T = λ _ → Nat} {e = λ _ → eq} (%s j k)
test : (j k : I) → down %s k ≡ %d
test j k i = %d
|}
            element face endpoint endpoint
      in
      List.iter
        (fun name ->
          Source_cases.accepts ~options:cubical ~bare:true (source name 0);
          Source_cases.rejects ~options:cubical ~bare:true (source name 1)
            "at the endpoint i0")
        [ ("box", "j"); ("line", "j"); ("twice", "(primIMax j (primINeg j))") ]);
  it "should follow a dependent section over a circle box" (fun () ->
      let source endpoint =
        Elab_check_support_test.universe
        ^ Printf.sprintf
            {|
data S : Set where
  b : S
  loop : b ≡ b
D : S → Set
D b = Nat
D (loop i) = Nat
f : (x : S) → D x
f b = 0
f (loop i) = 0
box : I → S
box j = primHComp {φ = j} (λ _ _ → b) b
down : I → Nat
down j = primTransp
  (λ i → D (primHComp {φ = primIMax j i} (λ _ _ → b) b)) i0 (f (box j))
test : (j : I) → down j ≡ %d
test j i = %d
|}
            endpoint endpoint
      in
      Source_cases.accepts ~options:cubical ~bare:true (source 0);
      Source_cases.rejects ~options:cubical ~bare:true (source 1)
        "at the endpoint i0");
  it "should eliminate and transport a box in a partial universe" (fun () ->
      let source direction endpoint =
        Elab_check_support_test.universe
        ^ Printf.sprintf
            {|
U : I → Set
U j = primHComp {φ = j} (λ _ _ → Nat) Nat
start : (j : I) → U j
start j = prim^glueU {φ = j} {T = λ _ _ → Nat} {A = inS Nat} (λ _ → 0) 0
box : (j k : I) → U j
box j k = primHComp {A = U j} {φ = k} (λ _ _ → start j) (start j)
down up side : I → I → Nat
down j k = prim^unglueU {φ = j} {T = λ _ _ → Nat} {A = inS Nat} (box j k)
up j k = primTransp (λ i → U (primIMax j i)) i0 (box j k)
side j k = primTransp (λ i → U (primIMax j i)) j (box j k)
test : (j k : I) → %s j k ≡ %d
test j k i = %d
|}
            direction endpoint endpoint
      in
      List.iter
        (fun direction ->
          Source_cases.accepts ~options:cubical ~bare:true (source direction 0);
          Source_cases.rejects ~options:cubical ~bare:true (source direction 1)
            "at the endpoint i0")
        [ "down"; "up"; "side" ]);
  it "should transport through two partial Glue systems" (fun () ->
      let source ?(extent = "j") input output =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Nat

U : I → Set
U j = primGlue Nat {φ = j} (λ _ → Nat) (λ _ → pathToEquiv (λ _ → Nat))
mid : (j : I) → U (primIMax j (primINeg j))
mid j = primTransp (λ i → U (primIMax (primIMax j (primINeg j)) (primINeg i))) j %d
both : I → Nat
both j = primTransp (λ i → U (primIMax (primIMax i j)
                         (primIMin (primINeg i) (primINeg j)))) %s (mid j)
test : (j : I) → both j ≡ %d
test j i = %d
|}
          input extent output output
      in
      Source_cases.accepts ~options:cubical ~bare:true (source ~extent:"i0" 0 0);
      Source_cases.rejects ~options:cubical ~bare:true (source ~extent:"i0" 0 1)
        "at the endpoint i0";
      Source_cases.accepts ~options:cubical ~bare:true (source 0 0);
      Source_cases.accepts ~options:cubical ~bare:true (source 1 1);
      Source_cases.rejects ~options:cubical ~bare:true (source 0 1)
        "at the endpoint i0");
  it "should observe a composed path at a higher inductive split" (fun () ->
      let source image =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
data C : Set where
  b : C
  loop : b ≡ b
code : C → C
code b = b
code (loop i) = %s
compose : (p : b ≡ b) → (i : I) → b ≡ b
compose p i = primHComp (λ j → λ { (i = i0) → p }) p
walk : (i : I) → b ≡ b
walk i = compose loop i
test : (i j : I) → code (walk i j) ≡ walk i j
test i j _ = walk i j
|}
          image
      in
      List.iter
        (fun options ->
          Source_cases.accepts ~bare:true ~options (source "loop i");
          Source_cases.rejects ~bare:true ~options (source "b") "!=";
          Source_cases.rejects ~bare:true ~options
            (source "loop (primINeg i)")
            "!=")
        [ cubical; "{-# OPTIONS --cubical --lossy-unification #-}\n" ]);
  it "should compare composition through a constant motive argument" (fun () ->
      let source ?(direct = false) applied point =
        {|
open import Agda.Primitive.Cubical using (I; i0; i1; primHComp; primComp)
open import Agda.Builtin.Cubical.Path
data D (A : Set) : Set where
  pt : D A
  loop : A → pt ≡ pt
fold : {A : Set} (B : D A → Set) (b : B pt) → ((a : A) → PathP (λ i → B (loop a i)) b b) → (x : D A) → B x
fold B b p pt = b
fold B b p (loop a i) = p a i
module _ {A : Set} (x y : A) (i : I) where
  t : D A
  t = primHComp (λ j → λ { (i = i0) → loop x j ; (i = i1) → pt }) pt
  m : D A → D A
|}
        ^ (if applied then
             "  m z = fold (λ _ → D A → D A) (λ _ → pt) (λ _ j _ → loop y j) z \
              pt"
           else "  m = fold (λ _ → D A) pt (λ _ → loop y)")
        ^ "\n"
        ^ (if direct then
             "  q : D A → D A\n  q = fold (λ _ → D A) pt (λ _ → loop " ^ point
             ^ ")\n  test : m t ≡ q t"
           else
             "  test : m t ≡ primComp (λ _ → D A) (λ j → λ { (i = i0) → loop "
             ^ point ^ " j ; (i = i1) → pt }) pt")
        ^ {|
  test _ = m t
|}
      in
      List.iter
        (fun applied ->
          Source_cases.accepts ~bare:true ~options:cubical (source applied "y");
          Source_cases.rejects ~bare:true ~options:cubical (source applied "x")
            "!=")
        [ false; true ];
      Source_cases.accepts ~bare:true ~options:cubical
        (source ~direct:true true "y");
      Source_cases.rejects ~bare:true ~options:cubical
        (source ~direct:true true "x")
        "!=");
  it "should project the first field through transport of a path of pairs"
    (fun () ->
      Source_cases.accepts ~bare:true ~options:cubical
        {|
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Sigma using (Σ; fst)
open import Agda.Primitive.Cubical using (primTransp; i0)
open import Agda.Primitive using (lsuc)
module _ {ℓ} {D : Set ℓ → Set (lsuc ℓ)} (A B : Σ (Set ℓ) D) (p : A ≡ B) where
  first : fst A ≡ fst B
  first i = fst (p i)
  test : primTransp (λ _ → fst A ≡ fst B) i0 first
       ≡ (λ i → fst (primTransp (λ _ → A ≡ B) i0 p i))
  test _ i = primTransp (λ _ → fst A ≡ fst B) i0 first i
|});
  it "should distinguish the two walls of a composition of types" (fun () ->
      let source upper =
        Printf.sprintf
          {|
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (I; i0; i1; primHComp; primIMax; primINeg)
module _ (A : Set) (p q : A ≡ A) (i : I) where
  box : (A ≡ A) → (A ≡ A) → Set
  box x y = primHComp {φ = primIMax (primINeg i) i}
    (λ k → λ { (i = i0) → x k ; (i = i1) → y k }) A
  test : box p q ≡ box %s
  test _ = box p q
|}
          upper
      in
      Source_cases.accepts ~bare:true ~options:cubical (source "p q");
      let reject args =
        Source_cases.rejects ~bare:true ~options:cubical (source args) "!="
      in
      reject "p p";
      reject "q q");
  it "should compare local family arguments after inferring a composition level"
    (fun () ->
      let source wall argument =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical using (I; i0; primHComp)
  renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_)
side : ∀ {u} {A : Set u} (i : I) (p : I → A) → A
side i p = primHComp {φ = i} (λ j _ → p j) (p i0)
postulate at : (P : I → Set) → P i0
test : ∀ {u} (A : Set u) (i : I) (p q : I → A) (F : A → Set)
     → F (primHComp {φ = i ∨ ~ i} (λ j _ → p %s) (p i0))
test A i p q F = at (λ _ → F (%s))
|}
          wall argument
      in
      let accepts = Source_cases.accepts ~bare:true ~options:cubical in
      let rejects = Source_cases.rejects ~bare:true ~options:cubical in
      let full = source "(j ∧ (i ∨ ~ i))" in
      accepts (full "side (i ∨ ~ i) p");
      accepts (full "side {A = A} (i ∨ ~ i) p");
      rejects (full "side (i ∨ ~ i) q") "!=<";
      rejects (source "(j ∧ i)" "side (i ∨ ~ i) p") "!=<");
  it "should settle an inferred carrier level before comparing path walls"
    (fun () ->
      let source wall body =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical using (I; i0; primHComp)
  renaming (primIMin to _∧_)
open import Agda.Builtin.Cubical.Path using (_≡_)
side : ∀ {u} {A : Set u} (i : I) (p : I → A) → A
side i p = primHComp {φ = i} (λ j _ → p j) (p i0)
test : ∀ {u} (A : I → Set u) (i : I) (p q : (k : I) → I → A k)
     → primHComp {φ = i} (λ j _ → p i (j ∧ i)) (p i i0) ≡
       primHComp {φ = i} (λ j _ → %s) (p i i0)
test A i p q k = %s
|}
          wall body
      in
      let accepts = Source_cases.accepts ~bare:true ~options:cubical in
      let rejects = Source_cases.rejects ~bare:true ~options:cubical in
      let same = source "p i (j ∧ i)" in
      accepts (same "side i (p i)");
      accepts (same "side {A = A i} i (p i)");
      rejects (same "side i (q i)") "at the endpoint i0";
      rejects (source "p i i0" "side i (p i)") "at the endpoint i1";
      rejects (same "side i _") "unsolved metavariable");
  it "should compare a composition wall over a local type only on its face"
    (fun () ->
      let source face wall base =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical using (I; primHComp)
  renaming (primIMin to _∧_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path using (_≡_)
test : (A : Set) (i : I) (a b : A) (p q : a ≡ a)
     → primHComp {φ = i} (λ j _ → p j) a ≡ primHComp {φ = %s} (λ j _ → %s) %s
test A i a b p q k = primHComp {φ = i} (λ j _ → p j) a
|}
          face wall base
      in
      let accepts = Source_cases.accepts ~bare:true ~options:cubical in
      let rejects = Source_cases.rejects ~bare:true ~options:cubical in
      let side = "p (j ∧ i)" in
      accepts (source "i" side "a");
      accepts (source "i" "p j" "a");
      rejects (source "i" "q (j ∧ i)" "a") "at the endpoint i1";
      rejects (source "i" "p (j ∧ ~ i)" "a") "at the endpoint i1";
      rejects (source "~ i" side "a") "at the endpoint i1";
      rejects (source "i" side "b") "b != a");
  it "should keep a natural index and transport its dependent payload"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source payload =
        {|
open import Agda.Primitive using (Level; lsuc)
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
record Family (ℓ : Level) : Set (lsuc ℓ) where
  field at : Nat → Set ℓ
open Family
data Pack {ℓ : Level} (X : Family ℓ) : Set ℓ where
  inj : {n : Nat} → at X n → Pack X
test : ∀ {ℓ} (X : Family ℓ) (n : Nat) (x : at X n)
     → primTransp (λ _ → Pack X) i0 (inj {n = n} x) ≡ inj {n = n} |}
        ^ payload ^ "\ntest X n x i = inj {n = n} " ^ payload ^ "\n"
      in
      Source_cases.accepts ~bare:true ~options
        (source "(primTransp (λ _ → at X n) i0 x)");
      Source_cases.rejects ~bare:true ~options (source "x") "at the endpoint i0");
  it "should compose the first universe field at its own level" (fun () ->
      let source path =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level; lsuc)
open import Agda.Primitive.Cubical using (I; i0; primHComp)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Nat using (Nat)
record R (ℓ : Level) (n : Nat) : Set (lsuc ℓ) where
  field
    carrier : Set ℓ
    value : carrier
open R
module _ {ℓ} {n} (i : I) (p q : I → R ℓ n) where
  box : R ℓ n
  box = primHComp {φ = i} (λ j _ → p j) (p i0)
  image : (I → R ℓ n) → Set ℓ
  image f = primHComp {φ = i} (λ j _ → carrier (f j)) (carrier (f i0))
  test : carrier box ≡ image %s
  test _ = carrier box
|}
          path
      in
      Source_cases.accepts ~bare:true ~options:cubical (source "p");
      Source_cases.rejects ~bare:true ~options:cubical (source "q")
        "at the endpoint i1");
  it "should compose a dependent pair field over the filler of the first"
    (fun () ->
      let source left right =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical using (I; i0; primHComp; primTransp)
  renaming (primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Bool using (Bool; true; false)
data S¹ : Set where
  base : S¹
  loop : base ≡ base
Fam : S¹ → Set
Fam _ = Bool
pair : S¹ → Σ S¹ Fam
pair base = base , true
pair (loop i) = loop i , true
module _ (i : I) {A : Set} {B : A → Set} (p : I → Σ A B) where
  box : Σ S¹ Fam
  box = primHComp {φ = i ∨ ~ i} (λ _ _ → base , true) (base , true)
  mapped : Fam (pair (primHComp {φ = i ∨ ~ i} (λ _ _ → base) base) .fst)
  mapped = pair (primHComp {φ = i ∨ ~ i} (λ _ _ → base) base) .snd
  neutral : Σ A B
  neutral = primHComp {φ = ~ i} (λ j _ → p j) (p i0)
  test : %s ≡ %s
  test _ = %s
|}
          left right left
      in
      let full b =
        Printf.sprintf "primHComp {φ = i ∨ ~ i} (λ _ _ → %s) %s" b b
      in
      let accepts = Source_cases.accepts ~bare:true ~options:cubical in
      let rejects = Source_cases.rejects ~bare:true ~options:cubical in
      accepts (source "box .snd" (full "true"));
      accepts (source "mapped" (full "true"));
      rejects (source "mapped" (full "false")) "!=";
      (* A constant line of a neutral type does not transport away. *)
      accepts
        (source "neutral .fst"
           "primHComp {φ = ~ i} (λ j _ → primTransp (λ _ → A) j (p j .fst)) \
            (primTransp (λ _ → A) i0 (p i0 .fst))");
      rejects
        (source "neutral .fst"
           "primHComp {φ = ~ i} (λ j _ → p j .fst) (p i0 .fst)")
        "!=");
  it "should compose a split into a parameterised datatype with comp" (fun () ->
      let source right =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical using (I; i0; i1; primHComp; primComp)
  renaming (primINeg to ~_)
open import Agda.Builtin.Cubical.Path using (_≡_)
data Susp (A : Set) : Set where
  north south : Susp A
  merid : A → north ≡ south
module _ {A : Set} (a : A) where
  data D : Set where
    inj : Susp A → D
    hub : D
    spokeN : hub ≡ inj north
    spokeS : hub ≡ inj south
  fwd : D → Susp A
  fwd (inj s) = s
  fwd hub = north
  fwd (spokeN i) = north
  fwd (spokeS i) = merid a i
module _ {A : Set} (a x : A) (i : I) where
  back : D a
  back = primHComp (λ k → λ { (i = i0) → spokeN (~ k) ; (i = i1) → spokeS (~ k) })
    (inj (merid x i))
  test : fwd a back ≡ %s
  test _ = fwd a back
|}
          right
      in
      let walls point =
        Printf.sprintf
          "(λ k → λ { (i = i0) → north ; (i = i1) → merid %s (~ k) })" point
      in
      let accepts = Source_cases.accepts ~bare:true ~options:cubical in
      let rejects = Source_cases.rejects ~bare:true ~options:cubical in
      accepts (source ("primComp (λ _ → Susp A) " ^ walls "a" ^ " (merid x i)"));
      rejects
        (source ("primComp (λ _ → Susp A) " ^ walls "x" ^ " (merid x i)"))
        "!=";
      (* The constant line of a parameterised type stays in the walls. *)
      rejects (source ("primHComp " ^ walls "a" ^ " (merid x i)")) "!=");
  it "should reduce hcomp and check its base against its sides" (fun () ->
      let composition =
        interval
        ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n\
           open import Agda.Primitive.Cubical using ()\n\
          \  renaming (primHComp to hcomp)\n\
           reflp : {A : Set} {x : A} → x ≡p x\n\
           reflp {x = x} = λ i → x\n"
      in
      let accepts_composed body =
        accepts ~options:cubical (composition ^ body)
      in
      let rejects_composed body fragment =
        rejects ~options:cubical (composition ^ body) fragment
      in
      accepts_composed
        "compPath : {A : Set} {x y z : A} → x ≡p y → y ≡p z → x ≡p z\n\
         compPath {x = x} p q i =\n\
        \  hcomp (λ { j (i = i0) → x ; j (i = i1) → q j }) (p i)\n\
         ends : {A : Set} {x y z : A} (p : x ≡p y) (q : y ≡p z) →\n\
        \  compPath p q i0 ≡p x\n\
         ends p q = reflp\n\
         full : {A : Set} (a : A) → hcomp {φ = i1} (λ _ _ → a) a ≡p a\n\
         full a = reflp\n\
         fun : (f : ℕ → ℕ) (n : ℕ) (i : I) →\n\
        \  hcomp {A = ℕ → ℕ} {φ = i} (λ _ _ → f) f n ≡p\n\
        \  hcomp {A = ℕ} {φ = i} (λ _ _ → f n) (f n)\n\
         fun f n i = reflp\n\
         eta : (f : ℕ → ℕ) (i : I) →\n\
        \  hcomp {A = ℕ → ℕ} {φ = i} (λ _ _ → f) f ≡p\n\
        \  (λ n → hcomp {A = ℕ} {φ = i} (λ _ _ → f n) (f n))\n\
         eta f i = reflp\n\
         along : (f : I → ℕ) (k i : I) →\n\
        \  hcomp {A = I → ℕ} {φ = i} (λ _ _ → f) f k ≡p\n\
        \  hcomp {A = ℕ} {φ = i} (λ _ _ → f k) (f k)\n\
         along f k i = reflp\n\
         square : {A : Set} {x : A} (p : x ≡p x) → (i j : I) →\n\
        \  Partial (i ∨ ~ i) A\n\
         square {x = x} p = λ { i j (i = i0) → x ; i j (i = i1) → p j }\n\
         blank : {A : Set} {x : A} (p : x ≡p x) → I → (i : I) →\n\
        \  Partial (i ∨ ~ i) A\n\
         blank {x = x} p = λ { _ i (i = i0) → x ; _ i (i = i1) → p i }\n";
      (* Upstream keeps these stuck: a variable type, and agx keeps a
         function stuck when it cannot see the sort of its domain. *)
      rejects_composed
        "stuck : {A : Set} (a : A) (i : I) → hcomp {φ = i} (λ _ _ → a) a ≡p a\n\
         stuck a i = reflp\n"
        "!=";
      rejects_composed
        "stuck : {A : Set} (f : A → ℕ) (a : A) (i : I) →\n\
        \  hcomp {A = A → ℕ} {φ = i} (λ _ _ → f) f a ≡p f a\n\
         stuck f a i = reflp\n"
        "!=";
      rejects_composed
        "wrong : {A : Set} (a b : A) → hcomp {φ = i1} (λ j _ → a) a ≡p b\n\
         wrong a b = reflp\n"
        "!=";
      (* The base must agree with the sides at i0. *)
      rejects_composed
        "bad : {A : Set} {x y z : A} → x ≡p y → y ≡p z → x ≡p z\n\
         bad {x = x} p q i =\n\
        \  hcomp (λ { j (i = i0) → x ; j (i = i1) → q j }) (q i)\n"
        "y != x of type A";
      rejects_composed
        "part : (u : I → Partial i1 ℕ) → ℕ → ℕ\npart u = hcomp u\n"
        "hcomp must be fully applied";
      (* Leading variables that differ, or name a constructor, stay
         refused, and so does a variable where no function is expected. *)
      rejects_composed
        "bad : {A : Set} {x : A} (p : x ≡p x) → (i : I) → I →\n\
        \  Partial (i ∨ ~ i) A\n\
         bad {x = x} p = λ { j k (j = i0) → x ; k j (k = i1) → p j }\n"
        "unsupported: cubical face constraints";
      rejects_composed
        "bad : Bool → (i : I) → Partial i Bool\n\
         bad = λ { true i (i = i1) → true }\n"
        "unsupported: cubical face constraints";
      accepts_composed
        "blank : {A : Set} {x y : A} (i : I) → I → Partial (i ∨ ~ i) A\n\
         blank {x = x} {y} i = λ { _ (i = i0) → x ; _ (i = i1) → y }\n";
      rejects_composed "bad : Bool\nbad = λ { j (j = i1) → true }\n"
        "unsupported: cubical face constraints";
      rejects_composed "bad : Partial i1 Bool\nbad = λ { j (j = i1) → true }\n"
        "");
  it "should reduce comp to hcomp and check its base against its sides"
    (fun () ->
      let composition =
        interval
        ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n\
           open import Agda.Primitive.Cubical using ()\n\
          \  renaming (primHComp to hcomp; primComp to comp)\n\
           reflp : {A : Set} {x : A} → x ≡p x\n\
           reflp {x = x} = λ i → x\n"
      in
      accepts ~options:cubical
        (composition
       ^ "full : (A : Set) (x : A) → comp (λ _ → A) {i1} (λ _ _ → x) x ≡p x\n\
          full A x = reflp\n\
          fun : (r : I) (f : ℕ → ℕ) (n : ℕ) →\n\
         \  comp (λ _ → ℕ → ℕ) (λ i → λ { (r = i1) → f }) f n ≡p\n\
         \  hcomp {A = ℕ} (λ i → λ { (r = i1) → f n }) (f n)\n\
          fun r f n = reflp\n");
      rejects ~options:cubical
        (composition
       ^ "stuck : (A : I → Set) (a : A i0) →\n\
         \  comp A {i0} (λ _ → isOneEmpty) a ≡p primTransp A i0 a\n\
          stuck A a = reflp\n")
        "!=";
      rejects ~options:cubical
        (composition
       ^ "bad : {A : Set} {x y z : A} → x ≡p y → y ≡p z → x ≡p z\n\
          bad {A = A} {x = x} p q i =\n\
         \  comp (λ _ → A) (λ j → λ { (i = i0) → x ; (i = i1) → q j }) (q i)\n"
        )
        "y != x of type A";
      rejects ~options:cubical
        (composition
       ^ "part : (A : Set) → A → A\n\
          part A = comp (λ _ → A) (λ _ → isOneEmpty)\n")
        "comp must be fully applied");
  it "should let an unannotated binder range over the interval" (fun () ->
      accepts ~options:cubical
        (interval
       ^ "middle : {A : Set} (u : ∀ i → Partial i1 A) (j : I) → A\n\
          middle u j = u (j ∧ ~ j) 1=1\n\
          same : (i : I) (u : Partial i Bool) (v : Partial (~ i) Bool)\n\
         \  (o p : IsOne (i ∨ ~ i)) → Bool → Bool\n\
          same i u v o p b = b\n");
      (* The function type has the sort of its codomain. *)
      rejects ~options:cubical
        (interval ^ "Faces : Set\nFaces = ∀ i → Partial i Bool\n")
        "SSet !=< Set");
  it "should declare the Kan operations only in their module" (fun () ->
      rejects ~options:cubical "primitive\n  primHComp : Set\n"
        "declared only by Agda.Primitive.Cubical";
      rejects ~options:cubical
        "open import Agda.Primitive.Cubical using (I)\n\
         primitive\n\
        \  primPOr : Set\n"
        "declared only by Agda.Primitive.Cubical";
      primitive_module
        "{-# BUILTIN IZERO i0 #-}\n\
         {-# BUILTIN IONE i1 #-}\n\
         {-# BUILTIN ISONE IsOne #-}\n\
         postulate itIsOne : IsOne i0\n\
         {-# BUILTIN ITISONE itIsOne #-}\n"
        "ITISONE does not have the type of the builtin";
      primitive_module
        "{-# BUILTIN ISONE IsOne #-}\n\
         {-# BUILTIN IZERO i0 #-}\n\
         {-# BUILTIN ITISONE i0 #-}\n"
        "ITISONE needs a postulate";
      primitive_module "{-# BUILTIN PARTIAL Partial #-}\n"
        "PARTIAL needs the ISONE builtin";
      (* Without [primComp] and [primTransp], [primHComp] has nothing to
         complete. *)
      primitive_module
        "{-# BUILTIN IZERO i0 #-}\n\
         {-# BUILTIN IONE i1 #-}\n\
         primitive\n\
        \  primIMin primIMax : I → I → I\n\
        \  primINeg : I → I\n\
         {-# BUILTIN ISONE IsOne #-}\n\
         {-# BUILTIN PARTIAL Partial #-}\n\
         primitive\n\
        \  primHComp : I\n\
         postulate bad : primComp\n"
        "primComp";
      primitive_module "primitive\n  primPOr : I\n"
        "primitive needs the ISONE builtin";
      primitive_module
        "{-# BUILTIN ISONE IsOne #-}\nprimitive\n  primHComp : I\n"
        "primitive needs the PARTIAL builtin";
      rejects ~options:cubical "{-# BUILTIN ISONE IsOne #-}\n"
        "Duplicate binding for built-in thing ISONE";
      rejects ~options:cubical
        (interval ^ "postulate p : Set\n{-# BUILTIN PATHP p #-}\n")
        "Duplicate binding for built-in thing PATHP")
