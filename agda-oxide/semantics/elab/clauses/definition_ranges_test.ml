let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should resolve a partial constructor after installing a recursive split"
    (fun () ->
      let prefix =
        {|
infixr -1 _$_
_$_ : {A : Set} {B : A → Set} → ((x : A) → B x) → (x : A) → B x
f $ x = f x
record Spec : Set₁ where
  field Allowed : Set
data Raw : Set where
  wrap : Bool → Raw → Raw
module M (s : Spec) where
  open Spec s
  data Checked : Set where
    lit : Checked
    wrap : Allowed → Checked → Checked
  opaque
    visit : Checked → Checked
|}
      in
      let clause base call =
        prefix
        ^ Printf.sprintf
            {|
    visit = λ where
      lit → %s
      (wrap ok x) → %s
|}
            base call
      in
      accepts (clause "lit" "wrap ok $ visit x");
      accepts
        (prefix
       ^ {|
    visit lit = lit
    visit (wrap ok x) = wrap ok $ visit x
|});
      rejects (clause "lit" "wrap true $ visit x") "!=<";
      rejects
        (clause "lit" "wrap ok $ visit (wrap ok x)")
        "ambiguous constructor";
      rejects (clause "lit" "wrap ok $ visit _") "ambiguous constructor";
      rejects (clause "lit" "wrap ok $ lit") "ambiguous constructor";
      rejects (clause "_" "wrap ok $ visit x") "unsolved";
      rejects (clause "visit lit" "wrap ok $ visit x") "termination");
  it "should check a type synonym hole with its pending proof" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let source header lhs rhs =
        Printf.sprintf
          {|
module M %s where
  opaque
    @0 Goal : Set
    proof : Goal
    Goal = %s ≡ suc %s
    proof = refl
|}
          header lhs rhs
      in
      accepts ~options (source "" "suc zero" "_");
      accepts ~options (source "(n : ℕ)" "suc n" "_");
      rejects ~options (source "" "suc _" "_") "unsolved";
      rejects ~options (source "(n : ℕ)" "zero" "_") "!=<");
  it "should discharge every earlier body when a mutual alias is solved"
    (fun () ->
      let block =
        {|
data Container {ℓ} (A : Set ℓ) : Set ℓ where
  put : A → Container A
mutual
  First = Container Element
  Second = Container Element
  Element = ℕ
copy : First → Second
copy x = x
|}
      in
      accepts (block ^ "x : Second\nx = copy (put zero)\n");
      rejects (block ^ "x : Second\nx = copy (put true)\n") "!=<");
  it "should reject an open body even when later signatures are solved"
    (fun () ->
      rejects "mutual\n  A = _\n  B = ℕ\n" "unsolved";
      rejects "mutual\n  A = B\n  B = A\n" "unsolved")
