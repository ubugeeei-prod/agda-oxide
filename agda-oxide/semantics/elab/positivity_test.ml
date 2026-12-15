let describe, assert_eq = Test.(describe, assert_eq)
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "positivity" @@ fun it ->
  it "should combine occurrences as upstream's semiring" (fun () ->
      let all =
        Session.[ Mixed; Just_neg; Just_pos; Strict_pos; Guard_pos; Unused ]
      in
      let plus, times = Positivity.(plus, times) in
      List.iter
        (fun a ->
          assert_eq ~expected:a (plus Session.Unused a);
          assert_eq ~expected:a (times Session.Strict_pos a);
          assert_eq ~expected:Session.Unused (times Session.Unused a);
          assert_eq ~expected:a (plus a a);
          List.iter
            (fun b ->
              assert_eq ~expected:(plus a b) (plus b a);
              assert_eq ~expected:(times a b) (times b a);
              List.iter
                (fun c ->
                  assert_eq ~expected:(plus (plus a b) c) (plus a (plus b c));
                  assert_eq
                    ~expected:(times (times a b) c)
                    (times a (times b c));
                  assert_eq
                    ~expected:(plus (times a b) (times a c))
                    (times a (plus b c)))
                all)
            all)
        all;
      (* A negative occurrence under a negative one is positive, but not
         strictly. *)
      assert_eq ~expected:Session.Just_pos
        (times Session.Just_neg Session.Just_neg);
      assert_eq ~expected:Session.Mixed
        (plus Session.Just_neg Session.Strict_pos);
      assert_eq ~expected:Session.Strict_pos
        (plus Session.Guard_pos Session.Strict_pos));
  it "should merge parallel edges as their sum" (fun () ->
      (* Upstream's [mergeEdges] agrees with [oplus] on labels and keeps the
         trail of the edge that decides the label. *)
      let all =
        Session.[ Mixed; Just_neg; Just_pos; Strict_pos; Guard_pos; Unused ]
      in
      List.iter
        (fun existing ->
          List.iter
            (fun added ->
              let edge =
                {
                  Positivity.source = 0;
                  target = 0;
                  label = existing;
                  before = [];
                  after = [ Positivity.Is_index ];
                  site = 1;
                }
              in
              Positivity.merge edge added [] [ Positivity.Matched ] 2;
              assert_eq ~expected:(Positivity.plus existing added) edge.label;
              let decided_by_added =
                edge.site = 2 && edge.after = [ Positivity.Matched ]
              in
              assert_eq
                ~expected:
                  (match (existing, added) with
                  | Session.Mixed, _ | _, Session.Unused -> false
                  | _, Session.Mixed | Session.Unused, _ -> true
                  | Session.Just_neg, Session.Just_neg -> false
                  | _, Session.Just_neg -> true
                  | Session.Just_neg, _ -> false
                  | _, Session.Just_pos -> true
                  | Session.Just_pos, _ -> false
                  | _, Session.Strict_pos -> true
                  | _ -> false)
                decided_by_added)
            all)
        all);
  it "should ensure that strictly positive datatypes are accepted" (fun () ->
      accepts
        {|
data Tree : Set where
  leaf : Tree
  node : (ℕ → Tree) → Tree
data Rose : Set where
  rose : List Rose → Rose
data W (A : Set) (B : A → Set) : Set where
  sup : (a : A) → (B a → W A B) → W A B
|});
  it "should ensure that an occurrence left of an arrow is rejected" (fun () ->
      rejects "data Bad : Set where\n  bad : (Bad → ℕ) → Bad\n"
        "Bad is not strictly positive";
      rejects "data Bad : Set where\n  bad : ((Bad → ℕ) → ℕ) → Bad\n"
        "Bad is not strictly positive";
      rejects "data Bad (A : Set) : Set where\n  bad : (Bad A → A) → Bad A\n"
        "Bad is not strictly positive");
  it "should ensure that an occurrence under an unknown function is rejected"
    (fun () ->
      (* Nothing is known about how a variable uses its argument. *)
      rejects
        "data Bad (F : Set → Set) : Set where\n  bad : F (Bad F) → Bad F\n"
        "Bad is not strictly positive";
      rejects
        {|
Not : Set → Set
Not A = A → ⊥
data Bad : Set where
  bad : Not Bad → Bad
|}
        "Bad is not strictly positive");
  it "should read the occurrences that a POLARITY pragma declares" (fun () ->
      (* Each verdict and message is pinned Agda 2.8.0's. *)
      let with_pragma ?(arguments = "Set → Set") pragma field =
        "postulate F : " ^ arguments ^ "\n{-# POLARITY F " ^ pragma
        ^ " #-}\ndata D : Set where\n  c : " ^ field ^ " → D\n"
      in
      accepts (with_pragma "++" "F D");
      accepts (with_pragma "_" "F (D → ⊥)");
      rejects (with_pragma "+" "F D")
        "D is not strictly positive, because it occurs in the first argument \
         of F in the type of the constructor c in the definition of D";
      rejects
        (with_pragma "-" "F (F D)")
        "D is not strictly positive, because it occurs in the first argument \
         of F in the first argument of F in the type of the constructor c in \
         the definition of D";
      (* An unknown polarity reads as [*]. *)
      rejects (with_pragma "x" "F D") "D is not strictly positive";
      (* An argument without a polarity is used in arbitrary ways. *)
      rejects
        (with_pragma ~arguments:"Set → Set → Set" "++" "F ℕ D")
        "D is not strictly positive, because it occurs in the second argument \
         of F";
      accepts (with_pragma ~arguments:"Set → Set → Set" "++ *" "F D ℕ");
      (* The pragma may follow the datatype that uses the postulate. *)
      accepts
        "postulate F : Set → Set\n\
         data D : Set where\n\
        \  c : F D → D\n\
         {-# POLARITY F ++ #-}\n";
      (* A postulate of a parameterised module takes its parameters first,
         and an application of the module keeps the polarities. *)
      accepts
        "module N (A : Set) where\n\
        \  postulate G : Set → Set\n\
        \  {-# POLARITY G ++ #-}\n\
         open N ℕ\n\
         data D : Set where\n\
        \  c : G D → D\n";
      (* A pragma for a function or a datatype has no effect. *)
      rejects
        "F : Set → Set\n\
         F X = X → ⊥\n\
         {-# POLARITY F ++ #-}\n\
         data D : Set where\n\
        \  c : F D → D\n"
        "D is not strictly positive, because it occurs to the left of an arrow \
         in the type of the constructor c";
      (* Agda.Builtin.IO declares IO strictly positive in both arguments. *)
      accepts
        "open import Agda.Builtin.IO\ndata D : Set where\n  c : IO D → D\n");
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
      accepts (block "  data D : Set where\n    d : D → D\n" e_of_d));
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
         arrow in the type of the constructor bad in the definition of Bad");
  it "should name each position as upstream does" (fun () ->
      (* Each message is pinned Agda 2.8.0's, without the final period. *)
      let guarded = "{-# OPTIONS --guardedness #-}\n" in
      let coinduction = "open import Agda.Builtin.Coinduction\n" in
      accepts ~options:guarded
        (coinduction
       ^ "data Stream (A : Set) : Set where\n\
         \  _∷_ : A → ∞ (Stream A) → Stream A\n");
      rejects ~options:guarded
        (coinduction ^ "data Bad : Set where\n  bad : ∞ (Bad → ⊥) → Bad\n")
        "Bad is not strictly positive, because it occurs to the left of an \
         arrow under ∞ in the type of the constructor bad in the definition of \
         Bad";
      rejects
        "data Bad (F : Set → Set) : Set where\n  bad : F (Bad F) → Bad F\n"
        "Bad is not strictly positive, because it occurs in an argument of a \
         bound variable at position 0 which uses its argument with polarity * \
         in the type of the constructor bad in the definition of Bad";
      (* An index is used in arbitrary ways, and so is a parameter that a
         constructor's target uses as an index. *)
      rejects
        "data I : Set → Set where\n\
        \  i : I ℕ\n\
         data E : Set where\n\
        \  e : I E → E\n"
        "E is not strictly positive, because it occurs in the first argument \
         of I in the type of the constructor e in the definition of E";
      rejects
        {|
data I : Set → Set
data E : Set
data I where
  i : I ℕ
data E where
  e : I E → E
|}
        "I is not strictly positive, because it occurs in the type of the \
         constructor e in the definition of E, which occurs in the first \
         argument of I (in the type of the constructor e in the definition of \
         E), which is an index of I";
      rejects
        {|
data Eq (A : Set₁) (a : A) : A → Set where
  rfl : Eq A a a
data E : Set where
  e : Eq Set E ℕ → E
|}
        "E is not strictly positive, because it occurs in the second argument \
         of Eq in the type of the constructor e in the definition of E";
      rejects
        {|
data D : Set
record R : Set where
  inductive
  field f : D → ⊥
data D where
  c : R → D
|}
        "D is not strictly positive, because it occurs to the left of an arrow \
         in the definition of R, which occurs in the type of the constructor c \
         in the definition of D");
  it "should read a function's arguments through its whole definition"
    (fun () ->
      let through definition =
        definition ^ "data D : Set where\n  c : F D → D\n"
      in
      (* A let binding occurs where its variable does. *)
      rejects
        (through "F : Set → Set\nF X = let Y = X → ℕ in Y\n")
        "D is not strictly positive";
      accepts (through "F : Set → Set\nF X = let Y = ℕ → X in Y\n");
      (* A lambda takes the next argument, and a body that is a function
         takes the rest. *)
      rejects
        (through "F : Set → Set\nF = λ X → X → ℕ\n")
        "D is not strictly positive";
      accepts (through "F : Set → Set\nF = λ X → ℕ → X\n");
      rejects
        (through "N : Set → Set\nN X = X → ℕ\nF : Set → Set\nF = N\n")
        "D is not strictly positive";
      (* Nothing is known of a postulate or of an abstract definition
         outside its scope. *)
      rejects
        (through "postulate F : Set → Set\n")
        "D is not strictly positive, because it occurs in the first argument \
         of F in the type of the constructor c in the definition of D";
      rejects
        (through "abstract\n  F : Set → Set\n  F X = ℕ → X\n")
        "D is not strictly positive, because it occurs in the first argument \
         of F";
      (* Mutually recursive functions are solved together. *)
      let parity odd =
        "mutual\n\
        \  Ev : ℕ → Set → Set\n\
        \  Ev zero X = X\n\
        \  Ev (suc n) X = Od n X\n\
        \  Od : ℕ → Set → Set\n\
        \  Od zero X = " ^ odd
        ^ "\n\
          \  Od (suc n) X = Ev n X\n\
           data D : Set where\n\
          \  c : (n : ℕ) → Ev n D → D\n"
      in
      accepts (parity "ℕ → X");
      rejects (parity "X → ℕ")
        "D is not strictly positive, because it occurs in the second argument \
         of Ev");
  it "should read every form of a function in the group" (fun () ->
      (* Pinned Agda 2.8.0 decides each module the same way. A function
         that the group defines and a constructor type applies is read
         through its case tree. *)
      let in_group clauses field =
        "data D : Set\nF : Char → Set\n" ^ clauses
        ^ "data D where\n  c : (x : Char) → " ^ field ^ " → D\n"
      in
      let char = "open import Agda.Builtin.Char\n" in
      rejects
        (char ^ in_group "F 'a' = List D\nF _ = D → ℕ\n" "F x")
        "D is not strictly positive, because it occurs to the left of an arrow \
         in the definition of F, which occurs in the type of the constructor c \
         in the definition of D";
      accepts (char ^ in_group "F 'a' = List D\nF _ = ℕ → D\n" "F x");
      (* A proper match uses the argument in arbitrary ways; a record
         pattern of an eta record is no proper match. *)
      rejects
        {|
data D : Set
F : List Set → Set
data D where
  c : F (D ∷ []) → D
F [] = ℕ
F (x ∷ xs) = ℕ
|}
        "D is not strictly positive, because it occurs in the first argument \
         of F (in the type of the constructor c in the definition of D), which \
         occurs as matched against in the definition of F, which occurs in the \
         type of the constructor c in the definition of D";
      accepts
        {|
record P : Set₁ where
  constructor _,_
  field
    fst snd : Set
data D : Set
F : P → Set
F (a , b) = ℕ → a
data D where
  c : F (D , ℕ) → D
|};
      (* A definition by copatterns of a record without eta. *)
      let copattern result =
        "record R : Set₁ where\n\
        \  no-eta-equality\n\
        \  field T : Set\n\
         mutual\n\
        \  data D : Set where\n\
        \    c : R.T r → D\n\
        \  r : R\n\
        \  R.T r = " ^ result ^ "\n"
      in
      rejects (copattern "D → ℕ") "D is not strictly positive";
      accepts (copattern "ℕ → D"));
  it "should solve the functions an occurrence passes through" (fun () ->
      (* [W] is in the group, so its body is not normalised and the stored
         occurrences of the functions it applies decide. They form a
         diamond, and the type of [F] unfolds to a function type. *)
      let through definitions body =
        definitions ^ "data D : Set\nW : Set\ndata D where\n  c : W → D\nW = "
        ^ body ^ "\n"
      in
      let diamond =
        "K : Set → Set\n\
         K X = ℕ → X\n\
         G : Set → Set\n\
         G X = K X\n\
         H : Set → Set\n\
         H X = K X\n\
         F : Set → Set\n\
         F X = G (H (G X))\n"
      in
      accepts (through diamond "F D");
      let alias = "Op : Set₁ → Set₁\nOp A = A → A\nF : Op Set\nF X = X → ℕ\n" in
      rejects (through alias "F D") "D is not strictly positive";
      (* An argument that the outer [Const] ignores is never asked for. *)
      accepts
        (through "Const : Set → Set\nConst X = ℕ\n" "Const (Const (D → ℕ))"));
  it "should count arguments in upstream's words" (fun () ->
      let at position =
        "data T (A B C E : Set) : Set where\n\
        \  t : (C → ⊥) → (E → ⊥) → T A B C E\n\
         data E : Set where\n\
        \  e : T ℕ ℕ " ^ position ^ " → E\n"
      in
      rejects (at "E ℕ")
        "E is not strictly positive, because it occurs in the third argument \
         of T in the type of the constructor e in the definition of E";
      rejects (at "ℕ E")
        "E is not strictly positive, because it occurs in the 4th argument of \
         T in the type of the constructor e in the definition of E";
      (* A parameter that a constructor's target uses as an index. *)
      rejects
        {|
data I (A : Set) : Set → Set
data E : Set
data I A where
  i : I A A
data E where
  e : I E ℕ → E
|}
        "I is not strictly positive, because it occurs in the type of the \
         constructor e in the definition of E, which occurs in the first \
         argument of I (in the type of the constructor e in the definition of \
         E), which occurs in an index of the target type of the constructor i \
         in the definition of I");
  it "should keep an earlier selector in the indexed datatype's mutual block"
    (fun () ->
      let source body =
        Source.of_string
          ({|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Bool using (Bool; true; false)
data ⊥ : Set where
|}
         ^ body)
      in
      let mutual choice branch =
        source
          (Printf.sprintf
             {|mutual
  F : Bool → Set → Set
  F true X = X
  F false X = %s
  data D : Bool → Set where
    c : F %s (D false) → D true
|}
             branch choice)
      in
      let negative = mutual "true" "X → ⊥" in
      let selected_negative = mutual "false" "X → ⊥" in
      let positive = mutual "true" "Bool → X" in
      let closed =
        source
          {|F : Bool → Set → Set
F true X = X
F false X = X → ⊥
data D : Bool → Set where
  c : F true (D false) → D true
|}
      in
      List.iter
        (fun eval_mode ->
          let check max_steps = Check.run ~eval_mode ~max_steps in
          let reject source =
            let diagnostic = Result.get_error (check 1_000 source) in
            assert_eq ~expected:Check.Typing diagnostic.kind;
            assert_eq
              ~expected:
                "D is not strictly positive, because it occurs in the second \
                 argument of F (in the type of the constructor c in the \
                 definition of D), which occurs to the left of an arrow in the \
                 definition of F, which occurs in the type of the constructor \
                 c in the definition of D"
              diagnostic.message
          in
          reject negative;
          reject selected_negative;
          ignore (Result.get_ok (check 1_000 closed));
          let steps =
            1_000 - Check.remaining_steps (Result.get_ok (check 1_000 positive))
          in
          ignore (Result.get_ok (check steps positive));
          assert_eq ~expected:Check.Resource
            (Result.get_error (check (steps - 1) positive)).kind)
        Core.[ Reference; Cached; Native; Projection ]);
  it "should substitute constructor lets while keeping mutual selectors opaque"
    (fun () ->
      let input body =
        Source.of_string
          ({|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Bool using (Bool; true; false)
data ⊥ : Set where
|}
         ^ body)
      in
      let source branch domain =
        input
          (Printf.sprintf
             {|mutual
  F : Bool → Set → Set
  F true X = X
  F false X = %s
  data D : Bool → Set where
    c : (%s) → D true
|}
             branch domain)
      in
      let selected b = "let b = " ^ b ^ " in F b (D false)" in
      let aliases count =
        let name i = if i = 0 then "F true" else "alias" ^ string_of_int i in
        String.concat ""
          (List.init count (fun i ->
               "let " ^ name (i + 1) ^ " = " ^ name i ^ " in "))
        ^ name count ^ " (D false)"
      in
      let negative = source "X → ⊥" in
      let cases =
        [
          negative (selected "true");
          negative (selected "false");
          negative "let G = F true in let H = G in H (D false)";
          negative "let A = F true (D false) in A";
          negative (aliases 32);
          source "let K = X → ⊥ in K" "F true (D false)";
          input
            {|mutual
  data D : Bool → Set where
    c : (let b = true in F b (D false)) → D true
  F : Bool → Set → Set
  F true X = X
  F false X = X → ⊥
|};
        ]
      in
      let positive = source "Bool → X" (selected "true") in
      let local_body = source "let K = Bool → X in K" "F true (D false)" in
      let short = source "Bool → X" (aliases 8) in
      let long = source "Bool → X" (aliases 32) in
      let closed =
        input
          {|F : Bool → Set → Set
F true X = X
F false X = X → ⊥
data D : Bool → Set where
  c : (let G = F true in G (D false)) → D true
|}
      in
      let discarded =
        negative "let K : Set → Set; K X = Bool in K (F false (D false))"
      in
      List.iter
        (fun eval_mode ->
          let check max_steps = Check.run ~eval_mode ~max_steps in
          List.iter
            (fun input ->
              let diagnostic = Result.get_error (check 1_000 input) in
              assert_eq ~expected:Check.Typing diagnostic.kind;
              Test.require
                (Test.contains diagnostic.message "in the second argument of F")
                diagnostic.message)
            cases;
          ignore (Result.get_ok (check 1_000 discarded));
          ignore (Result.get_ok (check 1_000 closed));
          ignore (Result.get_ok (check 1_000 local_body));
          let steps input =
            10_000 - Check.remaining_steps (Result.get_ok (check 10_000 input))
          in
          let boundary input budget =
            ignore (Result.get_ok (check budget input));
            assert_eq ~expected:Check.Resource
              (Result.get_error (check (budget - 1) input)).kind
          in
          boundary positive (steps positive);
          let cost = steps long in
          Test.require
            (cost <= 4 * steps short)
            "quadrupling let aliases should cost at most four times as much";
          boundary long cost)
        Core.[ Reference; Cached; Native; Projection ]);
  it "should retain a mutual selector's variance in a later nested use"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source branch =
        Printf.sprintf
          {|mutual
  F : Bool → Set → Set
  F true X = X
  F false X = %s
  data T (A : Set) : Set where
    t : F true A → T A
data D : Set where
  c : T D → D
|}
          branch
      in
      accepts ~options (source "Bool → X");
      rejects ~options (source "X → ⊥")
        "D is not strictly positive, because it occurs in the first argument \
         of T");
  it "should unfold a selector copied before the datatype block" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source choice =
        Printf.sprintf
          {|F : Bool → Set → Set
F true X = X
F false X = X → ⊥
module S (b : Bool) where
  G : Set → Set
  G X = F b X
module T = S %s
data D : Bool → Set where
  c : T.G (D false) → D true
|}
          choice
      in
      accepts ~options (source "true");
      rejects ~options (source "false") "to the left of an arrow");
  it "should place a forward declared function in the group" (fun () ->
      (* [F] is declared before [D] and defined after it, so it belongs to
         [D]'s group, as in upstream's interleaved mutual block. Pinned Agda
         2.8.0 rejects this. *)
      rejects "F : Set\ndata D : Set\ndata D where\n  c : (F → ⊥) → D\nF = D\n"
        "D is not strictly positive, because it occurs in the definition of F, \
         which occurs to the left of an arrow in the type of the constructor c \
         in the definition of D";
      (* A record pattern binds the argument it matches; the fields stand
         for that argument. *)
      let paired body =
        "record P : Set₁ where\n\
        \  constructor _,_\n\
        \  field\n\
        \    fst snd : Set\n\
         data D : Set\n\
         F : P → Set\n\
         data D where\n\
        \  c : F (D , ℕ) → D\n\
         F (a , b) = " ^ body ^ "\n"
      in
      rejects (paired "a → ℕ")
        "D is not strictly positive, because it occurs in the first argument \
         of F (in the type of the constructor c in the definition of D), which \
         occurs to the left of an arrow in the definition of F";
      accepts (paired "ℕ → a");
      (* A parameter in a constructor's target is no index occurrence. *)
      accepts
        {|
data Vec (A : Set) : ℕ → Set where
  [] : Vec A 0
  _∷_ : {n : ℕ} → A → Vec A n → Vec A (suc n)
data T : Set where
  t : Vec T 2 → T
|};
      rejects "data Bad : Set where\n  bad : ((Bad → ℕ) → ℕ) → Bad\n"
        "Bad is not strictly positive, because it occurs to the left of an \
         arrow in the type of the constructor bad in the definition of Bad");
  it "should take the arguments a body leaves to its lambdas and type"
    (fun () ->
      (* Pinned Agda 2.8.0 decides each the same way. *)
      let through definitions body =
        definitions ^ "data D : Set\nW : Set\ndata D where\n  c : W → D\nW = "
        ^ body ^ "\n"
      in
      let lambda = "F : Set → Set → Set\nF X = λ Y → Y → X\n" in
      accepts (through lambda "F D ℕ");
      rejects (through lambda "F ℕ D")
        "D is not strictly positive, because it occurs in the second argument \
         of F in the definition of W";
      let eta =
        "N : Set → Set → Set\nN X Y = Y → X\nK : Set → Set → Set\nK = N\n"
      in
      accepts (through eta "K D ℕ");
      rejects (through eta "K ℕ D")
        "D is not strictly positive, because it occurs in the second argument \
         of K in the definition of W";
      (* An argument beyond a function's arity is used in arbitrary ways. *)
      rejects
        (through
           "Id : (A : Set₁) → A → A\nId A x = x\nG : Set → Set\nG X = ℕ → X\n"
           "Id (Set → Set) G D")
        "D is not strictly positive, because it occurs in the third argument \
         of Id in the definition of W");
  it "should follow occurrences through every kind of clause" (fun () ->
      (* Literal patterns, a missing absurd case, and an absurd clause of a
         function in the same mutual block. Agda agrees on each. *)
      let through clauses =
        "data D : Set\n" ^ clauses
        ^ "data D where\n  c : (b : Bool) (p : b ≡ true) → H b p → D\n"
      in
      let signature = "H : (b : Bool) → b ≡ true → Set\n" in
      accepts (through (signature ^ "H true refl = List D\n"));
      accepts (through (signature ^ "H true refl = List D\nH false ()\n"));
      rejects
        (through (signature ^ "H true refl = D → ℕ\nH false ()\n"))
        "D is not strictly positive, because it occurs to the left of an arrow \
         in the definition of H";
      let literal result =
        "data D : Set\nF : ℕ → Set\nF 0 = ℕ\nF _ = " ^ result
        ^ "\ndata D where\n  c : (n : ℕ) → F n → D\n"
      in
      accepts (literal "List D");
      rejects (literal "D → ℕ")
        "D is not strictly positive, because it occurs to the left of an arrow \
         in the definition of F")

(* Generated mutual blocks compared with pinned Agda 2.8.0. *)
let () =
  describe "positivity differential" @@ fun it ->
  (* A linear congruential generator, so the cases do not depend on the
     standard library's [Random]. *)
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let helpers =
    {|data Box (A : Set) : Set where
  box : A → Box A
data Neg (A : Set) : Set where
  neg : (A → ℕ) → Neg A
data Fn (A B : Set) : Set where
  fn : (A → B) → Fn A B
record Wrap (A : Set) : Set where
  field unwrap : A
Id : Set → Set
Id X = X
Not : Set → Set
Not X = X → ⊥
Const : Set → Set
Const X = ℕ
Sel : Bool → Set → Set
Sel true X = X
Sel false X = X → ℕ
|}
  in
  (* A mutual block of one to three types D0…, each a data type or an
     inductive record, some with a parameter A, possibly with a type G0 and
     a type family H0 : Bool → Set defined in the block, and possibly a data
     type E after the block that uses the group. With [early], the block
     may define G0 and H0 before the types, so their clauses are complete
     when the constructor types are checked. *)
  let generate ~early state =
    let early = early && pick state 2 = 0 in
    let types = 1 + pick state 3 in
    let parameter = Array.init types (fun _ -> pick state 3 = 0) in
    let record = Array.init types (fun _ -> pick state 5 = 0) in
    let synonym = pick state 3 = 0 in
    let family = pick state 4 = 0 in
    let outer = pick state 3 = 0 in
    (* [local] is the extra atom in scope: the parameter A or E. The bodies
       of G0 and H0 mention neither. *)
    let rec ty ~local ~defined depth =
      let atom () =
        match pick state 7 with
        | 0 -> "ℕ"
        | 1 when defined && synonym -> "G0"
        | 2 when defined && family -> (
            match pick state 3 with
            | 0 -> "((b : Bool) → H0 b)"
            | 1 -> "(H0 true)"
            | _ -> "(H0 false)")
        | (3 | 4) when local <> "" -> local
        | _ ->
            let j = pick state types in
            if parameter.(j) then
              Printf.sprintf "(D%d %s)" j
                (ty ~local ~defined (max 0 (depth - 1)))
            else Printf.sprintf "D%d" j
      in
      if depth = 0 then atom ()
      else
        let sub () = ty ~local ~defined (depth - 1) in
        match pick state 14 with
        | 0 | 1 | 2 -> atom ()
        | 3 -> Printf.sprintf "(%s → %s)" (sub ()) (sub ())
        | 4 -> Printf.sprintf "(ℕ → %s)" (sub ())
        | 5 -> Printf.sprintf "(List %s)" (sub ())
        | 6 -> Printf.sprintf "(Box %s)" (sub ())
        | 7 -> Printf.sprintf "(Neg %s)" (sub ())
        | 8 -> Printf.sprintf "(Fn %s %s)" (sub ()) (sub ())
        | 9 -> Printf.sprintf "(Wrap %s)" (sub ())
        | 10 -> Printf.sprintf "(Id %s)" (sub ())
        | 11 -> Printf.sprintf "(Not %s)" (sub ())
        | 12 -> Printf.sprintf "(Const %s)" (sub ())
        | _ -> (
            match pick state 3 with
            | 0 -> Printf.sprintf "((b : Bool) → Sel b %s)" (sub ())
            | 1 -> Printf.sprintf "(Sel true %s)" (sub ())
            | _ -> Printf.sprintf "(Sel false %s)" (sub ()))
    in
    let field i =
      ty ~local:(if parameter.(i) then "A" else "") ~defined:true (pick state 4)
    in
    let keyword i = if record.(i) then "record" else "data" in
    let header i =
      Printf.sprintf "%s D%d%s : Set" (keyword i) i
        (if parameter.(i) then " (A : Set)" else "")
    in
    let result i =
      if parameter.(i) then Printf.sprintf "D%d A" i else Printf.sprintf "D%d" i
    in
    let body i indent =
      let buffer = Buffer.create 128 in
      if record.(i) then (
        Buffer.add_string buffer (indent ^ "inductive\n" ^ indent ^ "field\n");
        for k = 0 to pick state 2 do
          Buffer.add_string buffer
            (Printf.sprintf "%s  f%d%d : %s\n" indent i k (field i))
        done)
      else
        for k = 0 to pick state 3 do
          Buffer.add_string buffer (Printf.sprintf "%sc%d%d : " indent i k);
          for _ = 1 to pick state 3 do
            Buffer.add_string buffer (field i);
            Buffer.add_string buffer " → "
          done;
          Buffer.add_string buffer (result i);
          Buffer.add_char buffer '\n'
        done;
      Buffer.contents buffer
    in
    let closed () = ty ~local:"" ~defined:false (1 + pick state 3) in
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    if pick state 2 = 0 then (
      add "mutual\n";
      let functions () =
        if synonym then add ("  G0 : Set\n  G0 = " ^ closed () ^ "\n");
        if family then
          add
            ("  H0 : Bool → Set\n  H0 true = " ^ closed () ^ "\n  H0 false = "
           ^ closed () ^ "\n")
      in
      if early then functions ();
      for i = 0 to types - 1 do
        add ("  " ^ header i ^ " where\n");
        add (body i "    ")
      done;
      if not early then functions ())
    else (
      for i = 0 to types - 1 do
        add (header i ^ "\n")
      done;
      if synonym then add "G0 : Set\n";
      if family then add "H0 : Bool → Set\n";
      let functions () =
        if synonym then add ("G0 = " ^ closed () ^ "\n");
        if family then
          add ("H0 true = " ^ closed () ^ "\nH0 false = " ^ closed () ^ "\n")
      in
      if early then functions ();
      for i = 0 to types - 1 do
        add
          (Printf.sprintf "%s D%d%s where\n" (keyword i) i
             (if parameter.(i) then " A" else ""));
        add (body i "  ")
      done;
      if not early then functions ());
    if outer then (
      add "data E : Set where\n";
      for k = 0 to pick state 2 do
        add (Printf.sprintf "  e%d : " k);
        for _ = 0 to pick state 2 do
          add (ty ~local:"E" ~defined:true (1 + pick state 3));
          add " → "
        done;
        add "E\n"
      done);
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude ^ helpers ^ body
  in
  (* [A]ccepted, rejected for [P]ositivity, or rejected for an [O]ther
     reason. *)
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error (diagnostic : Check.diagnostic) ->
        if Test.contains diagnostic.message "not strictly positive" then 'P'
        else 'O'
  in
  let cases ?(early = false) seed count =
    let state = ref seed in
    List.init count (fun i ->
        let name = Printf.sprintf "P%d" i in
        (name, generate ~early state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 1,500 cases from seed 2, in order:
     [A]ccepted or rejected for [P]ositivity. No case is rejected for another
     reason. *)
  let agda =
    "PAPPPAPAPPAAAPAPAPPPPAPPAAPAAPPAPAPPPPAAAPPPPPPAAAAAPPPPAPPPPAPPPPPPPPPPPAAPAPPPAPPPAAPAPPPPPAPPPAPAAAAAPPAAPPPPPPPPPPAAAAPAPAAAPPPAAAAAAPAAAAPPPAAAAAPPAAPPPPAPAPAPPPPPPPAAAPAPPPPPAPPPAPPAPPPAPPPPAAPAPPAPPPPAPAPPPPPAPPPAPPPPAPPAAAAAAPPPPPAAPPPAAAAPPAPAPPAPAAPAAPAAAPPPPAAPPPPPAAPPPPAPPPPPAAPAAPAPPPPPPPPPPAPAAPPAPPAAPAPAPPPPPPPPPPAAAPPAPPAAAAPAAPPAAAPPAPPPPAPAPPAPAPAAPAAPAAPPPAAAAPPAAAAPPAPPAAPPPPAPAAAPPPPPAAAPAPAPAPPPAAAAPPPPPAPPPPPPAPPPPPAPPAPPPPAPAPPPPAPPPPAPPAAAPPAPAPPAPAPPAPPAAAAPPPPAAPAPPPPPAPPAPPPAPPPAPPPPPAPAPPPPAAPPAPPPPPPPPAAAAPAAAPPAPPAPPPPPPAAPAAAPAAAAPPPPPAPPAPPAPPAAPAAPAPAPAAAAPPPPAPAPPPPPAPPPAPAPPAPAPPAPPPPPAPAAPPAAAAPAAPPPPPPAPPPAPPAPPAPPAPAAPPPPPPAPPAPPAAPPPAPAAPPPPPPPAPAPAPPAAPPAPPAPPPPAPAPPPPAPPAAPAPPPPPAAAPAPPAAAPPAPPPAPAPPAPAPAPPPAAPAAAPPAPAPPAAPAPPPAAPAPPAAPAAPPAAPPPPAAPPPPPAPAAAPPPPPAPAPAAPAPPPAPAAPPAPPPPPPAPPAPAPPPAPPAPPAAAAPAPPPAPPPPPPPPAPAAPPAAPPAPAAPPPAAPAPAAPAPAAAPPPPPPAAPPAPPAAAAPPPPPPPPPPPPPAPPAAAAAPPPPPAPAPPPPPAPPAPPPPPPPAAPPPAAPPPPPPAAPPPPAPPAPPAPAPPPPPAAAPPPAPPAPPPAPPPPPPPPAPPPPAPPPAPAAPAAPAPAPPAAAAPAPAPPAPPAPPPAPPPPPPAPAPPAPPPAPAAAAAAPPAPPPAAPPAPPPPPPAPAPAPPPAPPAAAPAAAPPAAAPAPAAPPAPPPPPAPPPAPPPPAPAAPAAAAAPPAAAPAPAPAPPPPAAPPAAPAAAPAPPPPAPPPAPPPPAPPPPPAPAAPPAAPAPPPPPPAAPAAAPAPPPPPPPPAPAPPAPPPAAPPAPPPPPAPPPPPPAPPAPPPPAAPPAAAPPAPAPAAAPPPAPPPPAAPPPAPPPPPPAPAPPPPPPPPPPAAPPPPAPAAAPAPPAAPPAAAPPPPPPAPAPAPPPPPAPAAPPPPPPPAPAPAPPAAPAPPPPAAPAAAPAAPPAAAAPPPPPPAPAAPPAPPPPPPPPAPPPAAAAAPAAPPAAPAPAPAAAAAAAPPAAPAPAPAPPPPPAPAPPPPAAAAAAPPAAPAAPPAPAPAAPPPAAAAAPPPPPA"
  in
  let differential ?early seed digest agda =
    let cases = cases ?early seed (String.length agda) in
    Test.equal_string ~expected:digest
      (Digest.to_hex
         (Digest.string (String.concat "\000" (List.map snd cases))));
    let disagree = ref [] in
    List.iteri
      (fun i (name, body) ->
        let actual = verdict name body in
        if actual <> agda.[i] then
          disagree :=
            Printf.sprintf "P%d: agx %c, Agda %c\n%s" i actual agda.[i] body
            :: !disagree)
      cases;
    match List.rev !disagree with
    | [] -> ()
    | first :: _ as all ->
        Test.failf "%d cases disagree; the first:\n%s" (List.length all) first
  in
  it "should decide generated mutual blocks as pinned Agda does" (fun () ->
      differential 2 "8642e220b849d62eb495b1dff3acea6d" agda);
  it "should decide blocks that define their functions first as Agda does"
    (fun () ->
      (* Pinned Agda 2.8.0's verdicts on the first 1,000 cases from seed 6
         with [early]. Before agx read constructor types as written, it
         accepted five of them that Agda rejects. *)
      differential ~early:true 6 "d840bb8ac0cdd99423bf6aaa46e381d2"
        "PPAPAPAAPPPPAAPPPPAPPPPPPPAAAAAPAPPAPPPAAPAPPPAAPPAPAPAPAPPAAPPPPPPPAPPPPAAPPPPAPPAPAAPPPAPPAPAAPPAAPAPAPPPPPPAAPAPPPAPPPPAAAAAPPPAAPPPPPPPPAPPAPAPAPPAPPPPAPPAAAPPPPPAAPPAAAPAAPPAAAPPPAAAAPPPAAPAAPPAPPPPPAPPPAPPPPPPAPAPPAPAAPAAPPPAPPPAPPPAPPAPAAPAAPPPPAPPPPAPAPPPAPAPAPAPPAPAAPPAAPPPPPAAAAPPPPAPPAPPPPAPAPAPAPPPPPAAPPPPPPPPAAPAPPAAPAPPAPAAPPPAAPPAPPPPAPPAPAAAPPPPPAAPPAAPAPPAPAAPPPPAAAPPPPAPAAAAAAPPPPPPPPAPAPAPPAAAAPAAPPAAPPPPPAAPPPPPAPPPPPPPPAPAPPAPAAPPAAPPPPAAPAAPPPAPAAAAPPPPAPAAAPPPAPPAAPPAAPPAAPPPAAAAAPAAPPAAAPPPPPPAPPAAAPAAAAPPAPAPAPAPPAPAPAAAAAPPPPPPAAAAPPAAPAPPPAAAAPPAAPPAAAAPPPAPAPPAAPPPAPAPPAAPPAPAAPAAPPAAPPAAAPAPPPPAPAPPPAPPPPPAPAPPAPPAPPAPAPPAPAAAAPAAPPPPAPPPPPAAPAAPAPAPPAPPPPPAAAPPPAPPAPAAPPPAPPAAPAPAPPPPAAPAAAPAAPAAPPAPAPPAPPPAAAPAAAPAPPAAPAAAAPPPPPAPPPAAPAPAPPPPAAAAPAPPAPAAAPAPAPAPAPAAAAPAPPAAPAPAAPAAPPPPPPPPPAAPPAPAPPAAAPPAPPAAAPAPPPPAPPPAPAAPPAAAPAPAPPPPPPPPPPPPPPAAPPAPAPPAAPPAPPAAPAPPPPPPPAPAPPAPPPPAPPPPAAPAPPPPPPPAPPPPAPAPPPPAAPPAPPPAPPPPAPPPAAPAAAPAAPPAPAPPAAPAAPPPAPPPA");
  match Sys.getenv_opt "AGX_POSITIVITY_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_POSITIVITY_SEED") in
          let count = int_of_string (Sys.getenv "AGX_POSITIVITY_COUNT") in
          let early = Sys.getenv_opt "AGX_POSITIVITY_EARLY" = Some "1" in
          List.iter
            (fun (name, body) ->
              let text = source name body in
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel text;
              close_out channel;
              Printf.printf "%s %c\n" name (verdict name body))
            (cases ~early seed count))
  | None -> ()
