let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should select a hidden parameter by its signature label" (fun () ->
      let tagged label =
        "data D {A : Set} {B : Set} (x : A) : Set\ndata D {" ^ label
        ^ " = Y} x where\n  tag : Y → D x\n"
      in
      let use label =
        tagged "B" ^ "v : D {B = Bool} 1\nv = tag {" ^ label ^ " = Bool} true\n"
      in
      accepts (use "B");
      rejects (use "Y") "unexpected hidden argument";
      rejects (tagged "C") "No parameter of name C");
  it "should erase constructors declared with @0" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let tagged = "data T : Set where\n  live : ℕ → T\n  @0 dead : ℕ → T\n" in
      accepts ~options (tagged ^ "@0 ghost : T\nghost = dead 0\n");
      rejects ~options
        (tagged ^ "make : ℕ → T\nmake n = dead n\n")
        "[DefinitionIsErased]");
  let options = "{-# OPTIONS --erasure #-}\n" in
  it "should generalize levels on both sides of an erased parameter arrow"
    (fun () ->
      accepts ~options ~bare:true
        {|
open import Agda.Primitive using (Level; _⊔_)

variable
  ℓ ℓ′ : Level

data Family {A : Set ℓ} (P : @0 A → Set ℓ′) : @0 A → Set (ℓ ⊔ ℓ′) where

data Domains (P : @0 (Set ℓ) → Set ℓ′) : Set where
|});
  it "should inherit the quantity of separate type signatures" (fun () ->
      let d = "data @0 D : Set\ndata D where\n  c : D\n" in
      accepts ~options (d ^ "@0 x : D\nx = c\nf : D → D\nf c = c\n");
      rejects ~options (d ^ "x : D\nx = c\n") "[DefinitionIsErased]";
      rejects ~options (d ^ "t : Set\nt = D\n") "[DefinitionIsErased]";
      rejects ~options
        "mutual\n  data @0 D : Set where\n    c : D\n  x : D\n  x = c\n"
        "[DefinitionIsErased]";
      rejects ~options "data D : Set\ndata @0 D where\n  c : D\n"
        "a quantity belongs on the type signature";
      rejects d "[AttributeKindNotEnabled]");
  it "should check erased record literals and projections" (fun () ->
      let r =
        "record @erased R : Set\n\
         record R where\n\
        \  constructor mk\n\
        \  field x : ℕ\n"
      in
      accepts ~options
        (r ^ "@0 v : R\nv = record { x = 1 }\nf : R → ℕ\nf (mk x) = x\n");
      rejects ~options (r ^ "v : R\nv = record { x = 0 }\n") "[RecordIsErased]";
      rejects ~options (r ^ "f : R → ℕ\nf r = R.x r\n") "[DefinitionIsErased]";
      rejects ~options "record R : Set\nrecord @0 R where\n  field x : ℕ\n"
        "a quantity belongs on the type signature");
  let tagged =
    "data T : Set where\n\
    \  live : ℕ → T\n\
    \  @0 dead : ℕ → T\n\
     @0 ghost : ℕ\n\
     ghost = 7\n"
  in
  it "should enter compile-time mode for an explicit erased constructor"
    (fun () ->
      let check body = accepts ~options (tagged ^ body) in
      check "f : T → ℕ\nf (live n) = n\nf (dead n) = ghost\n";
      check "f : T → @0 ℕ → ℕ\nf (dead n) x = x\nf _ _ = 0\n";
      check "f : T → ℕ\nf (dead n) = x where x = ghost\nf _ = 0\n";
      check "f : T → ℕ\nf (dead n) with n\n... | _ = ghost\nf _ = 0\n";
      check
        "data W : Set where\n\
        \  tag : T → W\n\
         f : W → ℕ\n\
         f (tag (dead n)) = ghost\n\
         f _ = 0\n");
  it "should keep a match in an erased position in run-time mode" (fun () ->
      let d = "data D : Set where\n  @0 c : D\n" in
      rejects ~options (d ^ "f : @0 D → D\nf c = c\n") "[DefinitionIsErased]";
      rejects ~options
        (d ^ "data W : Set where\n  w : D → W\nf : @0 W → D\nf (w c) = c\n")
        "[DefinitionIsErased]";
      rejects ~options
        (d ^ "data W : Set where\n  w : @0 D → W\nf : W → D\nf (w c) = c\n")
        "[DefinitionIsErased]";
      accepts ~options (d ^ "f : D → D\nf c = c\n"));
  it "should keep wildcard and live clauses in run-time mode" (fun () ->
      let check body =
        rejects ~options (tagged ^ "f : T → ℕ\n" ^ body) "[DefinitionIsErased]"
      in
      check "f (live n) = n\nf _ = ghost\n";
      check "f (dead n) = ghost\nf (live n) = ghost\n";
      check "f (dead n) = ghost\nf _ = 0\ng : ℕ\ng = ghost\n";
      rejects ~options
        (tagged ^ "f : T → ℕ\nf (dead n) = true\nf _ = 0\n")
        "Bool !=< Nat");
  it "should require every clause splitting an erased argument to permit it"
    (fun () ->
      let start = tagged ^ "f : T → @0 Bool → ℕ\nf (dead n) true = ghost\n" in
      accepts ~options (start ^ "f (dead n) false = 0\nf _ _ = 0\n");
      accepts ~options (start ^ "f _ _ = 0\n");
      rejects ~options
        (start ^ "f _ false = 0\nf _ true = 1\n")
        "SeveralConstructors")
