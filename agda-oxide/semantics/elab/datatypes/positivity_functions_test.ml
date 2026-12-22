let describe, assert_eq = Test.(describe, assert_eq)
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "function positivity" @@ fun it ->
  it "should close a dependency cycle through an inferred argument" (fun () ->
      (* The implicit type passed to unbox is G n X. Its back edge to F
       must participate in the same occurrence calculation. *)
      let input result =
        Source.of_string
          (Printf.sprintf
             {|module Demo where
data Nat : Set where
  zero : Nat
  suc : Nat → Nat
data Box (X : Set) : Set₁ where
  box : Box X

unbox : {X : Set} → Box X → Set
unbox {X} _ = X

mutual
  F : Nat → Set → Set
  F zero X = X
  F (suc n) X = unbox (step n X)
  G : Nat → Set → Set
  G zero X = %s
  G (suc n) X = F n X
  postulate step : (n : Nat) (X : Set) → Box (G n X)

data D : Set
W : Set
data D where
  c : W → D
W = F (suc (suc zero)) D
|}
             result)
      in
      let positive = input "X" and negative = input "X → Nat" in
      List.iter
        (fun eval_mode ->
          let check max_steps = Check.run ~eval_mode ~max_steps in
          let checked = Result.get_ok (check 9_000 positive) in
          let steps = 9_000 - Check.remaining_steps checked in
          ignore (Result.get_ok (check steps positive));
          assert_eq ~expected:Check.Resource
            (Result.get_error (check (steps - 1) positive)).kind;
          let diagnostic = Result.get_error (check 9_000 negative) in
          assert_eq ~expected:Check.Typing diagnostic.kind;
          assert_eq
            ~expected:
              "D is not strictly positive, because it occurs in the second \
               argument of F in the definition of W, which occurs in the type \
               of the constructor c in the definition of D"
            diagnostic.message)
        Term.[ Reference; Cached; Native; Projection ]);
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
        Term.[ Reference; Cached; Native; Projection ]);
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
        Term.[ Reference; Cached; Native; Projection ]);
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
         in the definition of F");
  it "should reject an argument that a mutual function hides in its type"
    (fun () ->
      (* Agda issue 8564: the type of P names one argument, and its body
         takes a second one through a type that computes. *)
      let hidden result =
        "data One : Set where\n\
        \  one : One\n\
         pick : ∀ {ℓ} {A : Set ℓ} → One → A → A\n\
         pick one x = x\n\
         Use : (x : One) → pick x (Set → Set)\n\
         Use one X = " ^ result
        ^ "\n\
           mutual\n\
          \  P : (x : One) → pick x (Set → Set)\n\
          \  P = Use\n\
          \  data Fix : Set where\n\
          \    wrap : P one Fix → Fix\n"
      in
      rejects (hidden "X → ⊥")
        "Fix is not strictly positive, because it occurs in the second \
         argument of P";
      rejects (hidden "X")
        "Fix is not strictly positive, because it occurs in the second \
         argument of P")
