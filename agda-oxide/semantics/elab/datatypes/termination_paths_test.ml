let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let run () =
  describe "termination paths" @@ fun it ->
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
        "termination checking failed for fill")
