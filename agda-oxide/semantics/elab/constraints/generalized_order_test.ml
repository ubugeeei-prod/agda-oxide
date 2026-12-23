let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should move a later dependency before the variable that needs it"
    (fun () ->
      accepts
        {|
data Cell (n : ℕ) : Set where
  box : Cell n

variable
  A : Set
  x : A
  n : ℕ

swap : x ≡ box {n = n} → box {n = n} ≡ x
swap refl = refl

use : box {n = 0} ≡ box {n = 0}
use = swap {0} {box} refl
|});
  it "should order inherited indices by creation before abstracting a product"
    (fun () ->
      let check_order order =
        {|
module Inherited
  (O : Set) (pair pow : O → O → O) (Hom : O → O → Set)
  (ev : {b a : O} → Hom (pair (pow b a) a) b)
  (curry : {c a b : O} → Hom (pair c a) b → Hom c (pow b a))
  (ident : {a : O} → Hom a a)
  (tensor : {a b c d : O} → Hom a b → Hom c d → Hom (pair a c) (pair b d))
  (compose : {a b c : O} → Hom b c → Hom a b → Hom a c) where
  data Rel {a b : O} (x y : Hom a b) : Set where
    witness : Rel x y

  variable
    X Y : O
    f : Hom X Y

  proof : Rel (compose ev (tensor (curry f) ident)) f
  proof = witness

  ordered : (x y z : O) (g : Hom (pair x y) z) →
            Rel (compose ev (tensor (curry g) ident)) g
  ordered x y z g = proof |}
        ^ order ^ " {g}\n"
      in
      accepts (check_order "{z} {y} {x}");
      rejects (check_order "{z} {x} {y}") "!=<");
  it "should move a late dependency before its user without moving a sibling"
    (fun () ->
      let header =
        {|
data T (m : ℕ) : Set where
data R (v : ℕ) {A : Set} {m : ℕ} (f : A → T m) (u : ℕ) : Set where
  done : R v f u
variable
  u v : ℕ
  U V : Set
  k : U → V
test : R v k u
|}
      in
      accepts (header ^ "test {v = v} {k = k} {u = u} = done\n");
      rejects
        (header ^ "test {v = v} {u = u} {k = k} = done\n")
        "unexpected hidden argument pattern";
      let applied arguments =
        header ^ "test = done\nuse : (g : ℕ → T 3) → R 9 g 11\nuse g = test "
        ^ arguments ^ "\n"
      in
      accepts (applied "{9} {ℕ} {3} {g} {11}");
      rejects (applied "{9} {ℕ} {11} {3} {g}") "!=<");
  it "should insert unnamed dependencies before their owner" (fun () ->
      let use args =
        Generalized_variables_test.indexed
        ^ "postulate thm : P v → V ℕ n\n\
           used : (w : V ℕ 3) → P w → V ℕ 4\n\
           used w = thm " ^ args ^ "\n"
      in
      accepts (use "{ℕ} {3} {w} {4}");
      accepts (use "{v = w} {4}");
      rejects (use "{4} {ℕ} {3} {w}") "Nat !=< Set";
      rejects (use "{ℕ} {2} {w} {4}") "V Nat 3 !=< V Nat 2")
