let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "datatype positivity" @@ fun it ->
  it "should track polarity through a closed builder without expanding its tree"
    (fun () ->
      let source carrier =
        Source.of_string
          ({|{-# OPTIONS --safe --cubical --lossy-unification #-}
module Probe where
open import Agda.Builtin.Unit using (⊤)

open import Agda.Builtin.Nat using (Nat; zero; suc)

data Tree : Set where
  leaf : Tree
  fork : Tree → Tree → Tree

grow : Nat → Tree → Tree
grow zero t = t
grow (suc n) t = grow n (fork t t)

data Tagged (A : Set) (t : Tree) : Set where
  tag : A → Tagged A t

record Pack : Set₁ where
  constructor pack
  field
    X : Set
    tree : Tree

make : Set → Pack
make A = pack |}
         ^ carrier
         ^ {| (grow 12 leaf)

read : Pack → Set
read p = Tagged (Pack.X p) (Pack.tree p)

record R (A : Set) : Set where
  field
    a : ⊤
    b : read (make A)

data D : Set where
  wrap : R D → D
|}
          )
      in
      let check eval_mode =
        let run carrier max_steps =
          Check.run ~eval_mode ~max_steps ~path:"Probe.agda" (source carrier)
        in
        (match run "A" 800 with
        | Ok result -> Test.assert_eq ~expected:18 (Check.declarations result)
        | Error diagnostic -> Test.failf "%s" diagnostic.message);
        let negative = Result.get_error (run "(A → ⊤)" 800) in
        Test.assert_eq ~expected:Check.Typing negative.kind;
        Test.require
          (String.starts_with ~prefix:"D is not strictly positive"
             negative.message)
          "a negative parameter escaped through the builder";
        Test.assert_eq ~expected:Check.Resource
          (Result.get_error (run "A" 300)).kind
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should check both endpoints of a higher constructor" (fun () ->
      let source path =
        "{-# OPTIONS --safe --cubical #-}\n\
         open import Agda.Builtin.Cubical.Path\n\
         open import Agda.Builtin.Bool\n\
         data A (f : Set → Bool) : Set where\n\
        \  g : Bool → A f\n\
        \  p : " ^ path ^ "\n"
      in
      accepts ~bare:true (source "g true ≡ g false");
      List.iter
        (fun path ->
          rejects ~bare:true (source path)
            "in an endpoint of the target of the higher constructor p")
        [ "g (f (A f)) ≡ g true"; "g true ≡ g (f (A f))" ]);
  it "should scan the arguments and coordinate of an applied path constructor"
    (fun () ->
      let source application =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Bool

data C : Set where
  pt : C
  loop : Bool → pt ≡ pt

data A (f : Set → Bool) (u : Set → I) : Set where
  box : C → A f u
  q : box (|}
        ^ application ^ ") ≡ box pt\n"
      in
      accepts ~bare:true (source "loop true (u Bool)");
      List.iter
        (fun application ->
          rejects ~bare:true (source application) "A is not strictly positive")
        [ "loop (f (A f u)) (u Bool)"; "loop true (u (A f u))" ]);
  it "should distinguish generated face systems from an explicit partial union"
    (fun () ->
      let source system =
        {|{-# OPTIONS --safe --cubical #-}
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMax to _∨_)
open import Agda.Builtin.Cubical.Path
wall : {A : Set} {a : A} (p r : a ≡ a) (i j : I) → Partial (i ∨ ~ i) A
|}
        ^ system
        ^ {|join : {A : Set} {a : A} (p r : a ≡ a) → a ≡ a
join {a = a} p r i = primHComp (wall (λ _ → a) r i) (p i)
data T : Set where
  pt : T
  a b : pt ≡ pt
  cell : join a b ≡ join b a
|}
      in
      accepts ~bare:true
        (source {|wall p r i j (i = i0) = p (~ j)
wall p r i j (i = i1) = r j
|});
      rejects ~bare:true
        (source
           {|wall {A} p r i j = primPOr (~ i) i {A = λ _ → A} (λ _ → p (~ j)) (λ _ → r j)
|})
        "T is not strictly positive");
  it
    "should normalise an underapplied predicate before checking its record \
     argument" (fun () ->
      let source domain clauses =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
record R : Set₁ where
  no-eta-equality
  field A : Set
        op : A → A
open R
module _ (r : R) where
  Cond : %s → Set
  %s
  Pack : Set
  Pack = Σ (%s) Cond
data D : Set where
  step : D → D
  box : let s : R
            s = record { A = D ; op = step }
        in Pack s → D
|}
          domain clauses domain
      in
      accepts ~bare:true (source "A r" "Cond x = op r x ≡ x");
      rejects ~bare:true
        (source "A r" "Cond x = A r → Bool")
        "to the left of an arrow in the 4th argument of Σ";
      rejects ~bare:true
        (source "Bool" "Cond true = Bool\n  Cond false = A r → Bool")
        "in the first argument of Cond in the 4th argument of Σ");
  it "should open both remaining binders of a record predicate" (fun () ->
      let source clauses fields =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_)
record R : Set₁ where
  field A B : Set
open R using (A; B)
data Pack (P : Bool → Bool → Set) : Set where
  pack : P true false → Pack P
Cond : R → Bool → Bool → Set
%s
data D : Set where
  node : Pack (Cond (record { %s })) → D
|}
          clauses fields
      in
      let body = "Cond r x y = x ≡ y → B r → A r" in
      let positive = "A = D ; B = Bool" in
      accepts ~bare:true (source body positive);
      rejects ~bare:true
        (source body "A = Bool ; B = D")
        "to the left of an arrow in the first argument of Pack";
      rejects ~bare:true
        (source "Cond r x true = B r → A r\nCond r x false = A r → B r" positive)
        "in the first argument of Cond in the first argument of Pack");
  it "should keep a predicate defined before its datatype in the mutual block"
    (fun () ->
      rejects ~bare:true
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
record R : Set₁ where
  field A : Set
        op : A → A
open R
mutual
  Cond : (r : R) → A r → Set
  Cond r x = op r x ≡ x
  data D : Set where
    step : D → D
    box : let s : R
              s = record { A = D ; op = step }
          in Σ D (Cond s) → D
|}
        "in the first argument of Cond");
  it "should keep negative occurrences in a path family negative" (fun () ->
      rejects ~bare:true
        {|{-# OPTIONS --safe --cubical #-}
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool
data Bad : Set where
  bad : PathP (λ _ → Bad → Bool) (λ _ → true) (λ _ → true) → Bad
|}
        "to the left of an arrow in the second argument of PathP");
  it "should treat both path endpoints as mixed even under a positive function"
    (fun () ->
      let source =
        {|{-# OPTIONS --cubical #-}
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool
postulate f : Set → Bool
{-# POLARITY f ++ #-}
data Bad : Set where
  bad : |}
      in
      List.iter
        (fun path ->
          rejects ~bare:true
            (source ^ path ^ " → Bad\n")
            "Bad is not strictly positive")
        [ "f Bad ≡ true"; "true ≡ f Bad" ]);
  it "should count parameters used in cubical index transport" (fun () ->
      let source =
        "data Eq (A : Set) (x : A) : A → Set where\n\
        \  same : Eq A x x\n\
         data Bad : Set where\n\
        \  seg : (x : Bad) → (Eq Bad x x → Bad) → Bad\n"
      in
      accepts ~bare:true source;
      List.iter
        (fun options ->
          rejects ~bare:true ~options source
            "in the first argument of Eq to the left of an arrow")
        [
          "{-# OPTIONS --cubical-compatible #-}\n";
          "{-# OPTIONS --cubical #-}\n";
        ]);
  it "should count a sized index as a parameter as upstream does" (fun () ->
      (* Each verdict and message is pinned Agda 2.8.0's. *)
      let sized body =
        "open import Agda.Builtin.Size\n\
         postulate k : Set → Size\n\
         {-# POLARITY k ++ #-}\n" ^ body
      in
      let options = "{-# OPTIONS --sized-types #-}\n" in
      (* A size index occurs where the datatype does, so a strictly positive
         argument of a size stays strictly positive. *)
      accepts ~options
        (sized
           "data N (j : Size) : Size< j → Set where\n\
           \  z : {i : Size< j} → N j i\n\
            data E : Set where\n\
           \  e : N ∞ (k E) → E\n");
      accepts ~options
        (sized
           "data N : Size → Set where\n\
           \  z : N ∞\n\
            data E : Set where\n\
           \  e : N (k E) → E\n");
      (* When every constructor passes upstream's [sizePolarity] check, the
         size index of type [Size] becomes covariant, and its occurrence
         positive but not strictly. *)
      rejects ~options
        (sized
           "data N : Size → Set where\n\
           \  z : {i : Size} → N (↑ i)\n\
            data E : Set where\n\
           \  e : N (k E) → E\n")
        "E is not strictly positive, because it occurs in the first argument \
         of k in the first argument of N in the type of the constructor e in \
         the definition of E";
      (* The parameters keep their occurrences; the later indices are
         forgotten. *)
      rejects ~options
        (sized
           "data N (A : Set) : Size → ℕ → Set where\n\
           \  z : {i : Size} {n : ℕ} → A → N A (↑ i) n\n\
            data E : Set where\n\
           \  e : N E ∞ 0 → E\n\
            data F : Set where\n\
           \  f : N ℕ (k F) 0 → F\n")
        "F is not strictly positive, because it occurs in the first argument \
         of k in the second argument of N in the type of the constructor f in \
         the definition of F";
      (* The first field of each constructor stands for the size, so its type
         is not read. Pinned Agda accepts this, and the proof of ⊥ below. *)
      accepts ~options
        "open import Agda.Builtin.Size\n\
         data D : Size → Set where\n\
        \  c : (D ∞ → ⊥) → D ∞\n\
         f : D ∞ → ⊥\n\
         f (c g) = g (c g)\n\
         bad : ⊥\n\
         bad = f (c f)\n";
      rejects ~options
        "open import Agda.Builtin.Size\n\
         data D : Size → Set where\n\
        \  c : {i : Size} → (D i → ⊥) → D (↑ i)\n"
        "D is not strictly positive, because it occurs to the left of an arrow \
         in the type of the constructor c in the definition of D";
      (* Another first index is an index. *)
      rejects "data D : ℕ → Set where\n  c : (D 0 → ⊥) → D 0\n"
        "D is not strictly positive");
  it "should ensure that positivity passes through positive parameters"
    (fun () ->
      accepts
        {|
data Pair (A B : Set) : Set where
  _,_ : A → B → Pair A B
data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A
data Term : Set where
  var : ℕ → Term
  app : Pair Term Term → Term
  opt : Maybe (List Term) → Term
|};
      (* The parameter of Neg is used negatively, so nesting through it is bad. *)
      rejects
        {|
data Neg (A : Set) : Set where
  neg : (A → ℕ) → Neg A
data Bad : Set where
  bad : Neg Bad → Bad
|}
        "Bad is not strictly positive");
  it "should find each parameter's own positivity in every field" (fun () ->
      (* Agda 2.8.0 decides each of these the same way. *)
      let nested container argument =
        container ^ "\ndata Bad : Set where\n  b : " ^ argument ^ " → Bad\n"
      in
      let not_positive container argument =
        rejects (nested container argument) "Bad is not strictly positive"
      in
      (* Left of an arrow in a codomain, and after another field. *)
      not_positive "data T (A : Set) : Set where\n  t : (ℕ → (A → ℕ)) → T A"
        "T Bad";
      not_positive "data T (A : Set) : Set where\n  t : ℕ → (A → ℕ) → T A"
        "T Bad";
      accepts
        (nested "data T (A : Set) : Set where\n  t : ((n : ℕ) → A) → T A"
           "T Bad");
      (* Two parameters are told apart. *)
      let pair =
        "data T2 (A B : Set) : Set where\n  t : (A → ℕ) → B → T2 A B"
      in
      accepts (nested pair "T2 ℕ Bad");
      not_positive pair "T2 Bad ℕ";
      (* A recursive occurrence passes each parameter in its own position. *)
      let recursive =
        "data P (A B : Set) : Set where\n\
        \  e : P A B\n\
        \  p : (B → ℕ) → P A B → A → P A B"
      in
      accepts (nested recursive "P Bad ℕ");
      not_positive recursive "P ℕ Bad");
  it "should pass a parameter through the parameters of other datatypes"
    (fun () ->
      let nested container argument =
        container ^ "\ndata Bad : Set where\n  b : " ^ argument ^ " → Bad\n"
      in
      let negative =
        "data Neg (A : Set) : Set where\n  neg : (A → ℕ) → Neg A\n"
      in
      (* Through a negative parameter, or one unknown outside abstract. *)
      rejects
        (nested
           (negative ^ "data T (A : Set) : Set where\n  t : Neg A → T A")
           "T Bad")
        "Bad is not strictly positive";
      rejects
        (nested
           "abstract\n\
           \  data Box (A : Set) : Set where\n\
           \    box : A → Box A\n\
            data T (A : Set) : Set where\n\
           \  t : Box A → T A"
           "T Bad")
        "Bad is not strictly positive";
      (* A negative parameter given a closed argument does not matter. *)
      accepts
        (nested
           (negative ^ "data T (A : Set) : Set where\n  t : Neg ℕ → A → T A")
           "T Bad");
      accepts
        (nested "data T (A : Set) : Set where\n  t : List A → T A" "T Bad");
      (* An occurrence anywhere in an argument of a negative parameter
         counts, also in a codomain, an application, or a lambda. *)
      let families =
        negative
        ^ "data Neg′ (F : ℕ → Set) : Set where\n\
          \  neg : (F 0 → ℕ) → Neg′ F\n\
           data Pos′ (F : ℕ → Set) : Set where\n\
          \  pos : F 0 → Pos′ F\n"
      in
      let field argument =
        nested
          (families ^ "data T (A : Set) : Set where\n  t : " ^ argument
         ^ " → T A")
          "T Bad"
      in
      List.iter
        (fun argument ->
          rejects (field argument) "Bad is not strictly positive")
        [ "Neg (ℕ → A)"; "Neg (List A)"; "Neg′ (λ n → A)" ];
      accepts (field "Pos′ (λ n → A)");
      (* A recursive occurrence in its own position, but at another type. *)
      rejects
        (nested
           "data L (A : Set) : Set where\n  a : A → L A\n  c : L (A → ℕ) → L A"
           "L Bad")
        "Bad is not strictly positive");
  it "should hide the positivity of an abstract datatype outside its scope"
    (fun () ->
      let box =
        "abstract\n  data Box (A : Set) : Set where\n    box : A → Box A\n"
      in
      accepts (box ^ "  data Good : Set where\n    good : Box Good → Good\n");
      rejects
        (box ^ "data Bad : Set where\n  bad : Box Bad → Bad\n")
        "Bad is not strictly positive");
  it "should ensure that mutual datatypes are checked together" (fun () ->
      accepts
        {|
data Even : Set
data Odd : Set
data Even where
  ezero : Even
  esuc : Odd → Even
data Odd where
  osuc : Even → Odd
|};
      rejects
        {|
data A : Set
data B : Set
data A where
  a : (B → ℕ) → A
data B where
  b : A → B
|}
        "is not strictly positive");
  it "should settle the parameters of a mutual group together" (fun () ->
      (* As in [Data.List.Kleene.Base], [A] of [_+] passes through [A *],
         which is defined later in the group. The implicit level argument
         of [A *] in the record field is a solved metavariable. *)
      accepts
        {|
open import Agda.Primitive
record _+ {a} (A : Set a) : Set a
data _* {a} (A : Set a) : Set a
record _+ A where
  inductive
  constructor _&_
  field
    head : A
    tail : A *
data _* A where
  [] : A *
  ∹_ : A + → A *
data T : Set where
  node : T + → T
|};
      (* A parameter may move to another position of a recursive
         occurrence. Agda 2.8.0 accepts this. *)
      accepts
        {|
data D (A B : Set) : Set where
  stop : D A B
  c : A → D B A → D A B
data T : Set where
  t : D T ℕ → T
|};
      (* A negative occurrence anywhere in the group makes the parameter
         negative for every datatype that passes it on. *)
      rejects
        {|
data S (A : Set) : Set
data P (A : Set) : Set
data P A where
  c : S A → P A
data S A where
  d : (A → ⊥) → S A
  e : P A → S A
data T : Set where
  node : P T → T
|}
        "T is not strictly positive, because it occurs in the first argument \
         of P";
      rejects
        {|
data D (A B : Set) : Set where
  stop : D A B
  c : (B → ⊥) → D B A → D A B
data T : Set where
  t : D T T → T
|}
        "T is not strictly positive, because it occurs in the first argument \
         of D");
  it "should reject a negative occurrence through a datatype defined earlier"
    (fun () ->
      rejects
        {|
data Left : Set
data Right : Set
data Left where
  left : Right → Left
data Right where
  right : (Left → ⊥) → Right
|}
        "Left is not strictly positive, because it occurs to the left of an \
         arrow in the type of the constructor right in the definition of \
         Right, which occurs in the type of the constructor left in the \
         definition of Left";
      rejects
        {|
mutual
  data Left : Set where
    left : Right → Left
  data Right : Set where
    right : (Left → ⊥) → Right
|}
        "Left is not strictly positive");
  it "should name the datatype whose cycle reaches the negative occurrence"
    (fun () ->
      rejects
        {|
data A : Set
data B : Set
data A where
  a : (B → ⊥) → A
data B where
  b : A → B
|}
        "A is not strictly positive, because it occurs in the type of the \
         constructor b in the definition of B, which occurs to the left of an \
         arrow in the type of the constructor a in the definition of A";
      rejects
        {|
data A : Set
data B : Set
data C : Set
data A where
  a : B → A
data B where
  b : C → B
data C where
  c : (A → ⊥) → C
|}
        "A is not strictly positive, because it occurs to the left of an arrow \
         in the type of the constructor c in the definition of C, which occurs \
         in the type of the constructor b in the definition of B, which occurs \
         in the type of the constructor a in the definition of A");
  it "should accept a negative occurrence that is on no cycle" (fun () ->
      accepts
        {|
data Ask : Set
data Answer : Set
data Ask where
  ask : (Answer → ⊥) → Ask
data Answer where
  answer : ℕ → Answer
|});
  it "should follow occurrences through records of the group" (fun () ->
      let message =
        "Bad is not strictly positive, because it occurs to the left of an \
         arrow in the definition of Wrap, which occurs in the type of the \
         constructor bad in the definition of Bad"
      in
      rejects
        {|
data Bad : Set
record Wrap : Set
data Bad where
  bad : Wrap → Bad
record Wrap where
  field
    unwrap : Bad → ⊥
|}
        message;
      rejects
        {|
data Bad : Set
record Wrap : Set
record Wrap where
  field
    unwrap : Bad → ⊥
data Bad where
  bad : Wrap → Bad
|}
        message);
  (* Conformance with Decide.Examples in positivity.agda (records 0444 and
     0458): a block is rejected exactly when a negative arc lies on a cycle,
     whatever the order of its declarations. Pinned Agda 2.8.0 gives the
     same answers. *)
  it "should decide mutual blocks as the reachability model" (fun () ->
      let block first second = "mutual\n" ^ first ^ second in
      let d_of_e = "  data D : Set where\n    d : E → D\n" in
      let e_of_d = "  data E : Set where\n    e : (D → ⊥) → E\n" in
      rejects (block d_of_e e_of_d) "not strictly positive";
      rejects (block e_of_d d_of_e) "not strictly positive";
      accepts (block "  data D : Set where\n    d : D → D\n" e_of_d))
