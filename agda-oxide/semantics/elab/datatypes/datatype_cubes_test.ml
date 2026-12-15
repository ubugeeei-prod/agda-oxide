let accepts, rejects = Source_cases.(accepts, rejects)

let register ~cubical it =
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
        "termination checking failed")
