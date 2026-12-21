let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let run () =
  describe "termination argument shapes" @@ fun it ->
  it "should match an entire rigid dot application inside a refined index"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source call =
        Printf.sprintf
          {|
data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
data Box (A : Set) : Set where
  box : A → Box A
data D : Set
each : D → D
data D where
  leaf : D
  mk : (x : Box D) (y z : D) → x ≡ box (each y) → D
each leaf = leaf
each (mk x y z q) = z
other : D → D
other leaf = leaf
other (mk x y z q) = z
mutual
  go : D → D
  go leaf = leaf
  go (mk x y z q) = step x y z q
  step : (x : Box D) (y z : D) → x ≡ box (each y) → D
  step x y z refl = %s
|}
          call
      in
      accepts ~bare:true ~options (source "go (each y)");
      let reject call =
        rejects ~bare:true ~options (source call) "termination checking failed"
      in
      reject "go (each z)";
      reject "go (each (each y))";
      reject "go (other y)";
      reject "go (mk x y z refl)";
      reject "step x y z refl");
  it "should preserve descent through a projection of an applied variable"
    (fun () ->
      let traversal call =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ)

data D : Set where
  leaf : D
  node : (Nat → Σ Nat (λ _ → Nat → D)) → D

depth : D → Nat
depth leaf = zero
depth (node f) = |}
        ^ call
      in
      accepts ~bare:true (traversal "suc (depth (Σ.snd (f zero) zero))");
      accepts ~bare:true
        (traversal "suc (depth (snd zero))\n  where open Σ (f zero)");
      let reject call =
        rejects ~bare:true
          ({|
open import Agda.Builtin.Nat using (Nat; zero)
record F : Set where
  inductive
  field next : Nat → F
bad : (Nat → F) → Nat
bad f = bad |}
         ^ call)
          "termination checking failed"
      in
      reject "(F.next (f zero))";
      reject "next\n  where open F (f zero)");
  it "should track a split field through a local open in a pattern lambda"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source ?(receiver = "b") argument =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
mutual
  data Tree : Set where
    leaf : Tree
    node : Branch → Tree
  record Branch : Set where
    inductive
    no-eta-equality
    pattern
    constructor branch
    field next : Nat → Tree
          tag : Nat
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
go : Tree → Nat
go leaf = zero
go (node b@(branch f n)) with n
... | zero = zero
... | suc k = case k of λ { zero → zero ; (suc j) → go %s }
  where open Branch %s using (next)
|}
          argument receiver
      in
      accepts ~bare:true ~options (source "(next j)");
      let reject ?receiver argument =
        rejects ~bare:true ~options
          (source ?receiver argument)
          "termination checking failed"
      in
      reject "(node b)";
      reject ~receiver:"(branch (λ _ → node b) n)" "(next j)");
  it "should pass a refined record through a second with-clause" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source ?(argument = "j") call =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
mutual
  data Tree : Set where
    leaf : Tree
    node : Branch → Tree
    up : Tree → Tree
  record Branch : Set where
    inductive
    no-eta-equality
    pattern
    constructor branch
    field next : Nat → Tree
          tag : Nat
          unique : tag ≡ zero
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
same : (b c : Branch) → Branch.tag b ≡ Branch.tag c
same (branch _ .zero refl) (branch _ .zero refl) = refl
mutual
  go : Tree → Tree → Nat
  go leaf _ = zero
  go _ leaf = zero
  go (up a) (up b) = go b a
  go (up _) _ = zero
  go _ (up _) = zero
  go (node b@record{}) (node c) with same b c
  ... | refl = case (Branch.tag c) of λ where
    zero → case (Branch.tag c) of λ { zero → zero ; (suc _) → zero }
    (suc j) → visit b c %s
  visit : Branch → Branch → Nat → Nat
  visit b@record{} c with same b c
  ... | refl = λ j → go %s
    where open Branch b using (next)
|}
          argument call
      in
      let smaller = "(next j) (Branch.next c j)" in
      accepts ~bare:true ~options (source smaller);
      let reject ?argument call =
        rejects ~bare:true ~options (source ?argument call)
          "termination checking failed"
      in
      reject "(node b) (node c)";
      reject ~argument:"(go (node b) (node c))" smaller);
  it "should keep the receiver of a locally opened projection" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source ?(receiver = "b") call =
        {|
open import Agda.Builtin.Nat using (Nat; zero)
mutual
  data Tree : Set where
    leaf : Tree
    node : Branch → Tree
  record Branch : Set where
    inductive
    no-eta-equality
    pattern
    constructor branch
    field next : Nat → Tree

mutual
  go : Tree → Nat
  go leaf = zero
  go (node b) = visit b zero
  visit : Branch → Nat → Nat
  visit b n = go |}
        ^ call ^ "\n    where open Branch " ^ receiver ^ "\n"
      in
      accepts ~bare:true ~options (source "(next n)");
      let reject ?receiver call =
        rejects ~bare:true ~options (source ?receiver call)
          "termination checking failed"
      in
      reject "(node b)";
      reject "(node (branch (λ _ → next n)))";
      reject ~receiver:"(branch (λ _ → node b))" "(next n)");
  it "should follow an unbound projection through nested section copies"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source ?(receiver = "b") call =
        {|
module Nest where
open import Agda.Builtin.Nat using (Nat; zero)
module Base (A : Set) where
  mutual
    data Tree : Set where
      leaf : Tree
      node : Branch → Tree
    record Branch : Set where
      inductive
      no-eta-equality
      pattern
      constructor branch
      field next : A → Tree
module Outer (A : Set) where
  open Base A public
open Outer Nat
mutual
  go : Tree → Nat
  go leaf = zero
  go (node b) = visit b zero
  visit : Branch → Nat → Nat
  visit b n = go |}
        ^ call ^ "\n    where open Branch " ^ receiver ^ "\n"
      in
      accepts ~bare:true ~options (source "(next n)");
      accepts ~bare:true ~options (source "(Branch.next b n)");
      let reject ?receiver call =
        rejects ~bare:true ~options (source ?receiver call)
          "termination checking failed"
      in
      reject "(node b)";
      reject "(node (branch (λ _ → next n)))";
      reject "(node (branch (λ _ → Branch.next b n)))";
      reject "(Branch.next (branch (λ _ → node b)) n)";
      reject ~receiver:"(branch (λ _ → node b))" "(next n)");
  it "should compare the fields of a line at its original coordinate" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source call =
        {|
open import Agda.Builtin.Nat
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
data D : Set where
  pt : Nat → Nat → D
  edge : (m n : Nat) → pt m n ≡ pt (suc m) (suc n)
go : D → Nat
go (pt m n) = zero
go (edge m zero i) = zero
go (edge zero (suc n) i) = zero
go (edge (suc m) (suc n) i) = go (edge |}
        ^ call ^ ")\n"
      in
      accepts ~bare:true ~options (source "m n i");
      accepts ~bare:true ~options (source "(suc m) n i");
      List.iter
        (fun call ->
          rejects ~bare:true ~options (source call)
            "termination checking failed")
        [
          "(suc m) (suc n) i"; "n m i"; "m n (primINeg i)"; "m (suc (suc n)) i";
        ]);
  it "should check descent through a function returning a path" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source argument =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
module _ (S : Set) (s : S) (step : Nat → S) where
  data D : Set where
    pt : D
    hub : {x y : D} → (p : S → x ≡ y) → x ≡ y
  rec : D → Nat
  rec pt = zero
  rec (hub p i) = rec (|}
        ^ argument ^ ")\n"
      in
      accepts ~bare:true ~options (source "p s i");
      accepts ~bare:true ~options (source "p (step (rec (p s i))) i");
      List.iter
        (fun argument ->
          rejects ~bare:true ~options (source argument)
            "termination checking failed for rec")
        [ "hub p i"; "hub (λ _ → hub p) i"; "p (step (rec (hub p i))) i" ]);
  it "should inline an INLINE path applied at an interval" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source clause =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} _ = x
{-# INLINE refl #-}
cong : {A : Set} {B : A → Set} (f : (a : A) → B a) {x y : A} (p : x ≡ y) →
  PathP (λ i → B (p i)) (f x) (f y)
cong f p i = f (p i)
{-# INLINE cong #-}
data F : Set where
  e : F
  loop : (x : F) → x ≡ x
module _ (B : F → Set) (be : B e) (fill : (x : F) (bx : B x)
    (d : PathP (λ i → B x) bx bx) → PathP (λ i → B (loop x i)) bx bx) where
  ind : ∀ g → B g
  ind e = be
|}
        ^ clause ^ "\n"
      in
      (* [cong ind (refl {x = x})] is [λ i → ind (refl {x = x} i)], whose
         argument unfolds to [x] as upstream inlines the applied [refl]. *)
      accepts ~bare:true ~options
        (source
           "  ind (loop x i) = path i where\n\
           \    path : PathP (λ i → B (loop x i)) (ind x) (ind x)\n\
           \    path = fill x (ind x) (cong ind (refl {x = x}))");
      rejects ~bare:true ~options
        (source "  ind (loop x i) = cong ind (refl {x = loop x i}) i0")
        "termination checking failed for ind");
  it "should inherit descent from a path field with applied endpoints"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let tree =
        {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (I)

data Tree : Set where
  leaf : Tree
  node : (f g : Nat → Tree) → f zero ≡ g zero → Tree

|}
      in
      let accept body = accepts ~bare:true ~options (tree ^ body) in
      let reject body =
        rejects ~bare:true ~options (tree ^ body)
          "termination checking failed for fold"
      in
      let direct argument =
        {|fold : Tree → I → Nat
fold leaf i = zero
fold (node f g p) i = fold (|}
        ^ argument ^ ") i\n"
      in
      accept (direct "p i");
      accept
        {|data Wrap : Set where
  box : Tree → Wrap
fold : Wrap → I → Nat
fold (box leaf) i = zero
fold (box (node f g p)) i = fold (box (p i)) i
|};
      reject (direct "node f g p");
      reject (direct "node f g (λ j → p j)");
      reject
        {|fold : Tree → (f g : Nat → Tree) → f zero ≡ g zero → I → Nat
fold t f g p i = fold (p i) f g p i
|};
      let nested argument =
        {|fold : (Nat → I → I) → Tree → I → Nat
fold at leaf i = zero
fold at (node f g p) i = fold at (p (at (fold at (|}
        ^ argument ^ ") i) i)) i\n"
      in
      accept (nested "p i");
      reject (nested "node f g p"));
  it "should check calls inside arguments of a path with constructed endpoints"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let program argument =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data Tree : Set where
  leaf : Tree
  up : Tree → Tree
  box : (x y : Tree) → (Bool → Bool → up x ≡ up y) → Tree
walk : Tree → I → Bool
walk leaf i = true
walk (up t) i = walk t i
walk (box x y p) i = walk (|}
        ^ argument ^ ") i\n"
      in
      accepts ~bare:true ~options (program "p true false i");
      accepts ~bare:true ~options (program "p (walk x i) false i");
      let reject argument =
        rejects ~bare:true ~options (program argument)
          "termination checking failed for walk"
      in
      reject "box x y p";
      reject "p (walk (box x y p) i) false i");
  it "should retain a path field through a local function" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source argument =
        {|open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Primitive.Cubical

module _ (S : Set) (s : S) where
  data D : Set where
    pt : D
    hub : {x y : D} → (p : S → x ≡ y) → x ≡ y

  rec : D → Nat
  rec pt = zero
  rec (hub p i) = local i
    where
    local : (j : I) → Nat
    local j = rec (|}
        ^ argument ^ ")\n"
      in
      accepts ~bare:true ~options (source "p s j");
      rejects ~bare:true ~options (source "hub p j")
        "termination checking failed");
  it "should retain both dimensions of a path parameter in a local helper"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source fill =
        {|open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical

data D : Set where
  pt : D
  cell : (x y : D) (p q : x ≡ y) (r s : p ≡ q) → r ≡ s

copy : D → D
copy pt = pt
copy (cell x y p q r s i j k) = fill i j k
  where
  fill : PathP (λ _ → PathP (λ _ → copy x ≡ copy y)
                     (λ k → copy (p k)) (λ k → copy (q k)))
               (λ j k → copy (r j k)) (λ j k → copy (s j k))
  fill = |}
        ^ fill ^ "\n"
      in
      accepts ~bare:true ~options
        (source
           {|cell (copy x) (copy y) (λ k → copy (p k)) (λ k → copy (q k))
              (λ j k → copy (r j k)) (λ j k → copy (s j k))|});
      rejects ~bare:true ~options
        (source "λ u v w → copy (cell x y p q r s u v w)")
        "termination checking failed for copy";
      rejects ~bare:true ~options (source "fill")
        "termination checking failed for fill");
  it "should refine a local path by the with-split of an earlier point"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source pragma body =
        {|
open import Agda.Builtin.Bool
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
data D : Set where
  nil : D
  c : D → D
  d : (xs : D) → c xs ≡ c xs
sym : {x y : D} → x ≡ y → y ≡ x
sym p i = p (primINeg i)
|}
        ^ pragma
        ^ {|
module _ (f : D → Bool) where
  go : D → D
  go nil = nil
  go (c xs) with f xs
  ... | true = xs
  ... | false = c (go xs)
  go (d xs i) = |}
        ^ body
      in
      let proof =
        {|
    where
      p : go (c xs) ≡ go (c xs)
      p with f xs
      ... | true = λ _ → xs
      ... | false = λ _ → c (go xs)
|}
      in
      accepts ~bare:true ~options (source "" ("p i" ^ proof));
      accepts ~bare:true ~options
        (source "{-# INLINE sym #-}" ("sym p i" ^ proof));
      rejects ~bare:true ~options
        (source "" ("sym p i" ^ proof))
        "termination checking failed";
      let explicit call =
        source ""
          ({|p i
    where
      p : go (c xs) ≡ go (c xs)
      p j = |} ^ call
         ^ "\n")
      in
      List.iter
        (fun call ->
          rejects ~bare:true ~options (explicit call)
            "termination checking failed")
        [ "go (c xs)"; "go (d xs j)" ]);
  it "should preserve descent with a wide enclosing telescope" (fun () ->
      let parameters = List.init 144 (Printf.sprintf "n%d") in
      let source call =
        Printf.sprintf
          "module Wide (%s : ℕ) where\n\
          \  count : ℕ → ℕ\n\
          \  count zero = n0\n\
          \  count (suc n) = count %s\n"
          (String.concat " " parameters)
          call
      in
      accepts (source "n");
      rejects (source "(suc n)") "termination checking failed for count";
      (* Lexicographic descent needs the unchanged argument to be not
         larger in the wide matrix, and the growing one compared too. *)
      let lexicographic call =
        Printf.sprintf
          "module Wide (%s : ℕ) where\n\
          \  f : ℕ → ℕ → ℕ\n\
          \  f (suc a) b = f a (suc b)\n\
          \  f zero (suc b) = %s\n\
          \  f zero zero = n0\n"
          (String.concat " " parameters)
          call
      in
      accepts (lexicographic "f zero b");
      rejects
        (lexicographic "f (suc zero) b")
        "termination checking failed for f");
  it "should use the index shape established by an indexed pattern" (fun () ->
      let options = "{-# OPTIONS --without-K #-}\n" in
      let counter =
        {|
data Counter : ℕ → Set where
  finish : Counter zero
  step : {n : ℕ} → Counter n → Counter (suc n)

copy : {n : ℕ} → Counter n → Counter n
copy x = x

count : {n : ℕ} → Counter n → ℕ
count finish = zero
|}
      in
      accepts ~options
        (counter
       ^ {|
count (step rest) = suc (count (copy rest))

example : count (step (step finish)) ≡ 2
example = refl
|}
        );
      rejects ~options
        (counter ^ "count (step rest) = count (copy (step rest))\n")
        "termination checking failed for count";
      rejects ~options
        (counter ^ "count (step rest) = count (copy (step (step rest)))\n")
        "termination checking failed for count");
  let indexed_steps payload =
    {|
data Steps : ℕ → ℕ → Set where
  empty : ∀ {i} → Steps i i
  step : ∀ {i j k} → |}
    ^ payload
    ^ {| → Steps j k → Steps i k

steps : ∀ {i k} → Steps i k → ℕ
steps empty = zero
steps (step p empty) = zero
|}
  in
  it "should recognize a reconstructed indexed tail at successive splits"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical-compatible #-}\n" in
      let prefix = indexed_steps "i ≡ j" in
      let call argument =
        prefix ^ "steps (step p (step q rest)) = steps " ^ argument ^ "\n"
      in
      accepts ~options (call "(step q rest)");
      accepts ~options
        (prefix
       ^ {|
steps (step p (step q empty)) = zero
steps (step p (step q (step r rest))) = steps (step q (step r rest))
|}
        );
      rejects ~options (call "(step p (step q rest))") "does not decrease";
      rejects ~options
        (call "(step refl (step p (step q rest)))")
        "does not decrease");
  it "should distinguish an indexed tail from one with a different start"
    (fun () ->
      (* Both endpoints are hidden. Rebuilding the same visible fields
         with the outer start does not reproduce the inner pattern. *)
      rejects ~options:"{-# OPTIONS --safe --cubical-compatible #-}\n"
        (indexed_steps "ℕ"
       ^ {|
steps {i = i} (step p (step q rest)) = steps (step {i = i} q rest)
|}
        )
        "does not decrease")
