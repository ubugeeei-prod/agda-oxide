let describe, assert_eq = Test.(describe, assert_eq)
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "positivity links" @@ fun it ->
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
         arrow in the type of the constructor bad in the definition of Bad")
