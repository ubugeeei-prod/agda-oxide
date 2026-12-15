let describe, assert_eq = Test.(describe, assert_eq)
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "constructor positivity" @@ fun it ->
  it "should use the supplied function's polarity under INLINE application"
    (fun () ->
      let apply = "apply : {A B : Set₁} → (A → B) → A → B\napply f x = f x\n" in
      let inline = "{-# INLINE apply #-}\n" in
      let declarations =
        {|
data Box (A : Set) : Set where
  box : A → Box A

data Bad (A : Set) : Set where
  bad : (A → ℕ) → Bad A

data Pair (A B : Set) : Set where
  pair : A → B → Pair A B

data D : Set
Ds : Set
data D where
  node : Ds → D
|}
      in
      let through = apply ^ inline ^ declarations in
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      accepts ~options (through ^ "Ds = apply (λ X → Box X) D\n");
      accepts ~options (through ^ "Ds = apply (λ X → Box X) (Box D)\n");
      rejects ~options
        (through ^ "Ds = apply (λ X → Bad X) (Box D)\n")
        "in the first argument of Box in the first argument of Bad";
      rejects ~options
        (through ^ "Ds = apply (λ X → Box X) (Bad D)\n")
        "in the first argument of Bad in the first argument of Box";
      accepts ~options (through ^ "Ds = apply (λ X → ℕ) D\n");
      rejects ~options
        (through ^ "Ds = apply (λ X → Bad X) D\n")
        "in the first argument of Bad";
      rejects ~options
        (through ^ "Ds = apply (λ X → Pair X (Bad X)) D\n")
        "in the first argument of Bad in the second argument of Pair";
      rejects ~options
        (through ^ "Ds = apply (λ X → Pair X) ℕ (Bad D)\n")
        "in the first argument of Bad in the second argument of Pair";
      rejects ~options
        (through ^ "Ds = apply (λ X → X → ℕ) D\n")
        "to the left of an arrow in the definition of Ds";
      accepts (through ^ "Ds = apply Box (apply Box D)\n");
      accepts (through ^ "Ds = apply Pair D ℕ\n");
      rejects
        (through ^ "Ds = apply Box (apply Bad D)\n")
        "in the first argument of Bad";
      let pipe =
        "apply : {A B : Set₁} → A → (A → B) → B\napply x f = f x\n" ^ inline
        ^ declarations
      in
      accepts (pipe ^ "Ds = apply D Box\n");
      accepts ~options (pipe ^ "Ds = apply (Box D) (λ X → Box X)\n");
      rejects (pipe ^ "Ds = apply D Bad\n") "in the first argument of Bad";
      rejects ~options
        (apply ^ declarations ^ "Ds = apply (λ X → Box X) (Box D)\n")
        "in the first argument of Box in the 4th argument of apply";
      let use = declarations ^ "Ds = apply Box D\n" in
      rejects (apply ^ use) "in the 4th argument of apply";
      rejects
        ("abstract\n\
         \  apply : {A B : Set₁} → (A → B) → A → B\n\
         \  apply f x = f x\n\
         \  " ^ inline ^ use)
        "in the 4th argument of apply");
  it "should charge nested INLINE applications to the step budget" (fun () ->
      let depth = 32 in
      let source =
        Source.of_string
          ({|{-# OPTIONS --safe --without-K #-}
module Demo where
data Box (A : Set) : Set where
  box : A → Box A
apply : {A B : Set₁} → (A → B) → A → B
apply f x = f x
{-# INLINE apply #-}
data D : Set
Ds : Set
data D where
  node : Ds → D
Ds = |}
          ^ String.concat ""
              (List.init depth (fun _ -> "apply (λ X → Box X) ("))
          ^ "Box D" ^ String.make depth ')' ^ "\n")
      in
      let check max_steps = Check.run ~max_steps source in
      let steps =
        10_000 - Check.remaining_steps (Result.get_ok (check 10_000))
      in
      ignore (Result.get_ok (check steps));
      assert_eq ~expected:Check.Resource
        (Result.get_error (check (steps - 1))).kind);
  it "should follow occurrences through functions of the group" (fun () ->
      rejects {|
data D : Set
F : Set
data D where
  c : (F → ⊥) → D
F = D
|}
        "D is not strictly positive, because it occurs in the definition of F, \
         which occurs to the left of an arrow in the type of the constructor c \
         in the definition of D";
      rejects
        {|
mutual
  data D : Set where
    c : (F → ⊥) → D
  F : Set
  F = D
|}
        "D is not strictly positive";
      accepts
        {|
mutual
  data U : Set where
    nat : U
    pi : (a : U) → (El a → U) → U
  El : U → Set
  El nat = ℕ
  El (pi a b) = (x : El a) → El (b x)
|});
  it "should keep a group open across a module in its middle" (fun () ->
      rejects
        {|
data D : Set
module M where
  data E : Set where
    e : (D → ⊥) → E
data D where
  d : M.E → D
|}
        "D is not strictly positive";
      rejects
        {|
F : Set
module M where
  data E : Set where
    e : (F → ⊥) → E
F = M.E
|}
        "E is not strictly positive");
  it "should ensure that records are checked like datatypes" (fun () ->
      rejects
        {|
record Bad : Set where
  inductive
  constructor bad
  field
    out : Bad → ℕ
|}
        "Bad is not strictly positive");
  it "should require inductivity of a recursive record" (fun () ->
      rejects
        {|
record Chain : Set where
  field
    next : List Chain
|}
        "Recursive record Chain needs to be declared as either inductive or \
         coinductive";
      rejects
        {|
data Node : Set
record Link : Set
data Node where
  node : Link → Node
record Link where
  field
    target : Node
|}
        "Recursive record Link needs to be declared as either inductive or \
         coinductive";
      accepts
        {|
record Chain : Set where
  inductive
  field
    next : List Chain
record Pair (A B : Set) : Set where
  field
    first : A
    second : B
|});
  it "should read a definition by copatterns through its field functions"
    (fun () ->
      (* Pinned Agda 2.8.0 rejects this module for the same reason. *)
      rejects
        {|
record R : Set₁ where
  field T : Set

mutual
  data D : Set where
    c : R.T r → D

  r : R
  R.T r = D → ℕ
|}
        "D is not strictly positive, because it occurs to the left of an arrow");
  it "should read a stuck projection after its record's parameters" (fun () ->
      (* Each verdict and message is pinned Agda 2.8.0's. The projection
         drops the record's parameter and keeps the record value strictly
         positive. Agda names the projection R.f where agx says f. *)
      let projected pragma field =
        "record R (A : Set) : Set₁ where\n\
        \  field f : Set\n\
         postulate p : Set → R ℕ\n" ^ pragma
        ^ "data D : Set where\n  c : R.f (p " ^ field ^ ") → D\n"
      in
      accepts (projected "{-# POLARITY p ++ #-}\n" "D");
      rejects
        (projected "{-# POLARITY p ++ #-}\n" "(D → ⊥)")
        "D is not strictly positive, because it occurs to the left of an arrow \
         in the first argument of p";
      (* A projection applied to its parameters alone drops them. *)
      accepts
        "record R (A : Set) : Set₁ where\n\
        \  field f : Set\n\
         postulate G : {A : Set} → (R A → Set) → Set\n\
         {-# POLARITY G _ ++ #-}\n\
         data D : Set where\n\
        \  c : G (R.f {D → ⊥}) → D\n";
      rejects (projected "" "D")
        "D is not strictly positive, because it occurs in the first argument \
         of p");
  it "should place a function by a mention in its fallback clause" (fun () ->
      (* [F] is declared before [D], and only its catch-all clause, the
         fallback of a literal split, mentions [D]. Pinned Agda 2.8.0
         rejects this. *)
      rejects
        "open import Agda.Builtin.String\n\
         mutual\n\
        \  F : String → Set\n\
        \  F \"a\" = ℕ\n\
        \  F _ = D → ⊥\n\
        \  data D : Set where\n\
        \    c : F \"b\" → D\n"
        "D is not strictly positive, because it occurs to the left of an arrow \
         in the definition of F, which occurs in the type of the constructor c \
         in the definition of D");
  it "should keep the position of a projected record value" (fun () ->
      (* Upstream reads [unbox W] as an elimination of [W], so [D] stays
         strictly positive through [W]'s field, with either notation. *)
      let source field =
        {|
record Box (A : Set₁) : Set₁ where
  field unbox : A
open Box

data D : Set
W : Box Set

data D where
  c : |}
        ^ field ^ {| → D

unbox W = ℕ → D
|}
      in
      accepts (source "unbox W");
      accepts (source "Box.unbox W");
      (* A projected value left of an arrow is still negative. *)
      rejects
        (source "(unbox W → ⊥)")
        "D is not strictly positive, because it occurs in the definition of \
         W-unbox";
      rejects
        {|
record Box (A : Set₁) : Set₁ where
  field unbox : A
open Box

data D : Set
W : Box Set

data D where
  c : unbox W → D

unbox W = D → ⊥
|}
        "D is not strictly positive, because it occurs to the left of an arrow");
  it "should feed an argument of a group member into its parameter node"
    (fun () ->
      (* Upstream's graph has a node per argument of each member. [D (D ℕ)]
         anywhere in the group makes [D] occur in [D]'s own parameter, which
         occurs negatively, though no value of [D] is ever negative. Pinned
         Agda 2.8.0 rejects each of these. *)
      rejects
        {|
data D (A : Set) : Set
data E : Set
data D A where
  c : (A → ⊥) → D A
data E where
  e : D (D ℕ) → E
|}
        "D is not strictly positive, because it occurs in the first argument \
         of D (in the type of the constructor e in the definition of E), which \
         occurs to the left of an arrow in the type of the constructor c in \
         the definition of D";
      rejects
        {|
mutual
  data D (A : Set) : Set where
    c : (A → ⊥) → D A
  F : Set
  F = D (D ℕ)
|}
        "D is not strictly positive";
      (* Outside the group the stored occurrence of the parameter decides. *)
      rejects
        {|
data D (A : Set) : Set where
  c : (A → ⊥) → D A
data E : Set where
  e : D E → E
|}
        "E is not strictly positive, because it occurs in the first argument \
         of D in the type of the constructor e in the definition of E";
      accepts
        {|
data D (A : Set) : Set where
  c : (A → ⊥) → D A
data E : Set where
  e : D ℕ → E
|});
  it "should ignore an unused argument as upstream does" (fun () ->
      (* An unused parameter, and a function that ignores its argument,
         inside and outside the group. Pinned Agda 2.8.0 accepts each. *)
      accepts "data D (A : Set) : Set where\n  c : D (D A → ℕ) → D A\n";
      accepts "data L (A : Set) : Set where\n  c : L (A → ℕ) → L A\n";
      accepts
        {|
data Box (A : Set) : Set where
  box : A → Box A
Const : Set → Set
Const X = ℕ
data D : Set
G : Set
data D where
  c : List (ℕ → G) → D
G = Const (Box D)
|};
      accepts
        {|
Const : Set → Set
Const X = ℕ
data D : Set where
  c : Const (D → ℕ) → D
|});
  it "should store how each argument of a function occurs" (fun () ->
      (* A function outside the group passes on how it uses its argument:
         strictly positively, negatively, or both, by clause. *)
      let through definition field =
        definition ^ "data D : Set where\n  c : " ^ field ^ " → D\n"
      in
      let positive = "P : Set → Set\nP X = ℕ → X\n" in
      let negative = "N : Set → Set\nN X = X → ℕ\n" in
      let by_clause =
        "S : Bool → Set → Set\nS true X = X\nS false X = X → ℕ\n"
      in
      accepts (through positive "P D");
      rejects (through negative "N D") "D is not strictly positive";
      rejects (through negative "N (N D)") "D is not strictly positive";
      (* A constructor type is normalised, so a closed selector reduces. *)
      accepts (through by_clause "S true D");
      rejects (through by_clause "S false D") "D is not strictly positive";
      rejects
        (through by_clause "((b : Bool) → S b D)")
        "D is not strictly positive, because it occurs in the second argument \
         of S");
  it "should not unfold the functions of the group in constructor types"
    (fun () ->
      (* Upstream checks positivity before the functions of the group are
         known to terminate, so [H true] stays as it is. Pinned Agda 2.8.0
         rejects this. *)
      rejects
        {|
mutual
  data D : Set where
    c : H true → D
  H : Bool → Set
  H true = D
  H false = D → ⊥
|}
        "D is not strictly positive, because it occurs to the left of an arrow \
         in the definition of H, which occurs in the type of the constructor c \
         in the definition of D";
      accepts
        {|
H : Bool → Set
H true = ℕ
H false = ℕ → ⊥
data D : Set where
  c : H false → D
|};
      (* The clauses of [H] are complete before the constructors are
         checked, so elaboration unfolds [H true] in the type it stores.
         The occurrences are read from the type as written. Pinned Agda
         2.8.0 rejects each of these. *)
      let message =
        "D is not strictly positive, because it occurs to the left of an arrow \
         in the definition of H, which occurs in the type of the constructor c \
         in the definition of D"
      in
      rejects
        "data D : Set\n\
         H : Bool → Set\n\
         H true = D\n\
         H false = D → ⊥\n\
         data D where\n\
        \  c : H true → D\n"
        message;
      rejects
        "mutual\n\
        \  H : Bool → Set\n\
        \  H true = D\n\
        \  H false = D → ⊥\n\
        \  data D : Set where\n\
        \    c : H true → D\n"
        message;
      (* A function of the block that mentions none of its types joins it
         through the constructor type that applies it. *)
      rejects
        "data D : Set\n\
         F : Set → Set\n\
         F X = X → ⊥\n\
         data D where\n\
        \  c : F D → D\n"
        "D is not strictly positive, because it occurs in the first argument \
         of F (in the type of the constructor c in the definition of D), which \
         occurs to the left of an arrow in the definition of F, which occurs \
         in the type of the constructor c in the definition of D";
      (* A field that is a function type only after unfolding, and the
         target, are read from the stored type, as upstream's [telView]
         exposes them. *)
      accepts
        "data D : Set\n\
         H : Bool → Set\n\
         H true = D → D\n\
         H false = D → ⊥\n\
         data D where\n\
        \  c : H true\n";
      accepts
        "data D : Set\n\
         H : Bool → Set\n\
         H true = D\n\
         H false = ℕ\n\
         data D where\n\
        \  c : H false → D\n";
      (* A [let] in a constructor type is substituted, as upstream does, so
         the definition elaboration made for it is read as unfolded. *)
      rejects
        "data Bad : Set where\n\
        \  bad : (let F = λ (A : Set) → A → ⊥ in F Bad) → Bad\n"
        "Bad is not strictly positive, because it occurs to the left of an \
         arrow in the type of the constructor bad in the definition of Bad")
