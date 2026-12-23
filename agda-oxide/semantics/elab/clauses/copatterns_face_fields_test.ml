let accepts, rejects = Source_cases.(accepts, rejects)
let pair = Copatterns_sources_test.pair

let register it =
  it "should check each open cell after refining a natural index" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source first rest =
        {|
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Cubical.Path using (_≡_)
data S (A : Set) : Set where
  lo hi : S A
  edge : A → lo ≡ hi
D : Nat → Set
D zero = S Bool
D (suc m) = S Nat

record R (m : Nat) : Set where
  constructor box
  field run : D m → D m
open R using (run)
base : ∀ m → R m
base m = box (λ x → x)
test : ∀ m → base m ≡ base m
test zero i .run lo = lo
test zero i .run hi = hi
test zero i .run (edge a j) = edge |}
        ^ first ^ " j\n" ^ rest
      in
      let points =
        "test (suc m) i .run lo = lo\ntest (suc m) i .run hi = hi\n"
      in
      let next label =
        points ^ "test (suc m) i .run (edge a j) = edge " ^ label ^ " j\n"
      in
      accepts ~options ~bare:true (source "a" (next "a"));
      accepts ~options ~bare:true (source "a" "test (suc m) i .run x = x\n");
      rejects ~options ~bare:true (source "a" points)
        "incomplete pattern matching";
      let changed first second =
        rejects ~options ~bare:true
          (source first (next second))
          "at the endpoint i0"
      in
      changed "false" "a";
      changed "a" "zero");
  it "should check both Boolean branches along each edge of a square" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source left right =
        {|
open import Agda.Primitive.Cubical using (primIMin; primIMax)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Cubical.Path using (_≡_)
record R : Set where
  constructor box
  field run : Bool → Bool
open R using (run)
base : R
base = box (λ b → b)
line : base ≡ base
line i = base
square : (p : true ≡ true) → line ≡ line
square p i j .run false = |}
        ^ left ^ "\nsquare p i j .run true = " ^ right ^ "\n"
      in
      accepts ~bare:true ~options (source "false" "true");
      let reject left right point =
        rejects ~bare:true ~options (source left right)
          ("at the endpoint " ^ point)
      in
      reject "true" "true" "i0";
      reject "false" "false" "i0";
      (* These two loops have the right corners but a wrong open edge. *)
      reject "false" "p (primIMax i j)" "i0";
      reject "false" "p (primIMin i j)" "i1");
  it "should replay the split of a field on any unindexed datatype" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source clauses =
        {|
open import Agda.Builtin.Cubical.Path using (_≡_)
data Two : Set where
  yes no : Two
record R : Set where
  field fn : Two → Two
open R
always : R
fn always _ = yes
flip : Two → Two
flip yes = no
flip no = yes
stay : always ≡ always
stay _ = always
square : R → stay ≡ stay
square r i j .fn yes = yes
|}
        ^ clauses ^ "\n"
      in
      accepts ~bare:true ~options (source "square r i j .fn no = yes");
      (* Upstream checks a catch-all clause after the split expands it. *)
      accepts ~bare:true ~options (source "square r i j .fn x = flip x");
      rejects ~bare:true ~options
        (source "square r i j .fn no = no")
        "at the endpoint i0");
  it "should replay a datatype split in the branch of an outer natural"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source successor =
        {|
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
data One : Set where
  tt : One
Shape : Nat → Set
Shape zero = Bool
Shape (suc n) = One
record R (n : Nat) : Set where
  field fn : Shape n → Bool
open R
always : {n : Nat} → R n
fn always _ = true
loop : {n : Nat} → always {n} ≡ always
fn (loop {zero} i) true = true
fn (loop {zero} i) false = true
fn (loop {suc n} i) tt = |}
        ^ successor ^ "\n"
      in
      accepts ~bare:true ~options (source "true");
      rejects ~bare:true ~options (source "false") "at the endpoint i0");
  it "should refine an outer natural before comparing a function field"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source rhs =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data Empty : Set where
D : Nat → Set
D zero = Empty
D (suc n) = Nat
record R (n : Nat) : Set where
  field run : D n → Nat
open R
test : (n : Nat) (r : R n) → r ≡ r
run (test (suc n) r i) x = |}
        ^ rhs ^ "\n"
      in
      accepts ~bare:true ~options (source "run r x");
      rejects ~bare:true ~options (source "zero") "at the endpoint i0");
  it "should compare a path field at a fresh interval in each natural branch"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source zero successor =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
D : Nat → Set
D zero = Bool
D (suc n) = Nat

record R (n : Nat) : Set where
  field
    fst : D n
    snd : fst ≡ fst
open R
flat : ∀ {n} → R n → R n
fst (flat r) = fst r
snd (flat r) j = fst r
freeze : ∀ n → R n → R n
freeze zero r = r
freeze (suc n) r = r
test : (n : Nat) (r : R n) (p : flat r ≡ freeze n r) → flat r ≡ freeze n r
fst (test n r p i) = fst (p i)
snd (test zero r p i) j = |}
        ^ zero ^ "\nsnd (test (suc n) r p i) = " ^ successor ^ "\n"
      in
      let point = "snd (p i) j" and path = "snd (p i)" in
      accepts ~bare:true ~options (source point path);
      (* A constant path agrees at all corners but loses the loop at i1. *)
      rejects ~bare:true ~options (source "fst (p i)" path) "at the endpoint i1";
      rejects ~bare:true ~options
        (source point "λ j → fst (p i)")
        "at the endpoint i1");

  it "should check every successor branch at both ends of a path field"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source left right zero one many =
        Printf.sprintf
          {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
record R : Set where
  field
    fst : Nat
    snd : fst ≡ fst
open R
flat : R → R
fst (flat r) = fst r
snd (flat r) j = fst r
freeze : Nat → R → R
freeze zero r = r
freeze (suc n) r = r
test : (n : Nat) (r : R) (p : %s ≡ %s) → %s ≡ %s
fst (test n r p i) = fst (p i)
snd (test zero r p i) = %s
snd (test (suc zero) r p i) = %s
snd (test (suc (suc n)) r p i) = %s
|}
          left right left right zero one many
      in
      let check left right endpoint =
        let test = source left right in
        let path = "snd (p i)" and point = "λ j → fst (p i)" in
        accepts ~bare:true ~options (test path path path);
        List.iter
          (fun body -> rejects ~bare:true ~options body endpoint)
          [ test point path path; test path point path; test path path point ]
      in
      check "flat r" "freeze n r" "at the endpoint i1";
      check "freeze n r" "flat r" "at the endpoint i0");

  it "should check both branches of a natural split after projection" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let line zero successor =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
record R : Set where
  field run : Nat → Nat
open R
refresh : R → R
run (refresh r) = λ { zero → run r zero ; (suc n) → run r (suc n) }
test : (r : R) → refresh r ≡ r
run (test r i) zero = |}
        ^ zero ^ "\nrun (test r i) (suc n) = " ^ successor ^ "\n"
      in
      accepts ~bare:true ~options (line "run r zero" "run r (suc n)");
      rejects ~bare:true ~options
        (line "zero" "run r (suc n)")
        "at the endpoint i0";
      rejects ~bare:true ~options
        (line "run r zero" "run r n")
        "at the endpoint i0");
  it "should compare glued field arguments on their whole extent" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let line value =
        {|
open import Agda.Primitive.Cubical renaming (primINeg to ~_ ; primIMax to _∨_)
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Sigma
eq : Bool ≃ Bool
fst eq n = n
fst (equiv-proof (snd eq) n) = n , (λ _ → n)
snd (equiv-proof (snd eq) n) (m , p) i = p (~ i) , (λ j → p (~ i ∨ j))
G : I → Set
G i = primGlue Bool {φ = ~ i ∨ i} (λ _ → Bool) (λ _ → eq)
record Box (i : I) : Set where
  constructor box
  field value : G i
open Box
pack : (i : I) → G i
pack i = prim^glue {φ = ~ i ∨ i} {T = λ o → fst (pair o)} {e = λ o → snd (pair o)}
         (λ { (i = i0) → true ; (i = i1) → true }) true
  where
  pair : Partial (~ i ∨ i) (Σ Set (λ T → T ≃ Bool))
  pair (i = i0) = Bool , eq
  pair (i = i1) = Bool , eq
line : (i : I) → box {i} (pack i) ≡p box {i} (pack i)
line i j .value = prim^glue {φ = ~ i ∨ i} {T = λ _ → Bool} {e = λ _ → eq} (λ _ → |}
        ^ value ^ ") " ^ value ^ "\n"
      in
      accepts ~options (line "true");
      rejects ~options (line "false") "at the endpoint i0");
  it "should compare Glue systems under the map field of a square" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let square image =
        {|
open import Agda.Primitive.Cubical renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_; itIsOne to 1=1)
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
open import Agda.Builtin.Sigma
record R : Set₁ where
  field
    carrier : Set
    map : carrier → carrier
open R
module _ (U : R) (p : (v : carrier U) → map U v ≡p map U v) where
  A = carrier U
  f = map U
  eq : A ≃ A
  fst eq n = n
  fst (equiv-proof (snd eq) n) = n , (λ _ → n)
  snd (equiv-proof (snd eq) n) (m , p) i = p (~ i) , (λ j → p (~ i ∨ j))
  pair : (j : I) → Partial (~ j ∨ j) (Σ Set (λ T → T ≃ A))
  pair j = λ { (j = i0) → A , eq ; (j = i1) → A , eq }
  line : U ≡p U
  carrier (line j) = primGlue A {φ = ~ j ∨ j} (λ o → fst (pair j o)) (λ o → snd (pair j o))
  map (line j) x =
    primHComp (λ k → λ { (j = i0) → f x ; (j = i1) → f x })
      (prim^glue {φ = ~ j ∨ j} (λ { (j = i0) → f x ; (j = i1) → f x })
        |}
        ^ image
        ^ {|)
  square : line ≡p (λ _ → U)
  carrier (square i j) = primGlue A {φ = i ∨ ~ j ∨ j} (λ _ → A) (λ _ → eq)
  map (square i j) x =
    primHComp (λ k → λ { (i = i1) → f x ; (j = i0) → f x ; (j = i1) → f x })
      (prim^glue {φ = j ∨ ~ j ∨ i} (λ { (j = i0) → f x ; (j = i1) → f x ; (i = i1) → f x })
        (f (prim^unglue {φ = j ∨ ~ j ∨ i} x)))
|}
      in
      accepts ~options (square "(f (prim^unglue {φ = ~ j ∨ j} x))");
      rejects ~options
        (square "(p (prim^unglue {φ = ~ j ∨ j} x) j)")
        "at the endpoint i0");
  it "should compare a projected function on every line of its split" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let example payload =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
data S (A : Set) : Set where
  n s : S A
  line : A → n ≡ s
record F : Set where
  field run : S Bool → S Bool
open F
fix : Bool → F
fix b .run n = n
fix b .run s = s
fix b .run (line a j) = line b j
map : (x y : Bool) → x ≡ y → fix x ≡ fix y
map x y p i .run n = n
map x y p i .run s = s
map x y p i .run (line a j) = line |}
        ^ payload ^ " j\n"
      in
      accepts ~bare:true ~options (example "(p i)");
      rejects ~bare:true ~options (example "y") "at the endpoint i0";
      rejects ~bare:true ~options (example "x") "at the endpoint i1";
      rejects ~bare:true ~options (example "a") "at the endpoint i0");
  it "should check projected endpoints without enabling record eta" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let line =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
record R : Set where
  no-eta-equality
  constructor box
  field value : ℕ
open R
line : (r : R) → box (value r) ≡p r
|}
      in
      accepts ~options (line ^ "value (line r i) = value r\n");
      rejects ~options
        (line ^ "value (line r i) = suc (value r)\n")
        "at the endpoint i0";
      rejects ~options (line ^ "line r i = r\n") "at the endpoint i0");
  it "should follow only written nested projections at a path boundary"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let program =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
record Inner : Set where
  no-eta-equality
  constructor box
  field value : Bool
record Outer : Set where
  constructor outer
  field child : Inner
open Inner
open Outer
line : (r : Inner) → outer (box (value r)) ≡p outer r
|}
      in
      accepts ~options (program ^ "line r i .child .value = value r\n");
      rejects ~options
        (program ^ "line r i .child .value = true\n")
        "at the endpoint i0";
      rejects ~options (program ^ "line r i .child = r\n") "at the endpoint i0")
