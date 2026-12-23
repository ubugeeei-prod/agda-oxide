let describe, require, equal_string, fail =
  Test.(describe, require, equal_string, fail)

let fixity, notations, show = Mixfix_fixture_test.(fixity, notations, show)
let resolve, level = Mixfix_fixture_test.(resolve, level)

let () =
  describe "mixfix grammar" @@ fun it ->
  it "should ensure that precedence and associativity group operands" (fun () ->
      equal_string ~expected:"[_+_ a [_*_ b c]]" (resolve "a + b * c");
      equal_string ~expected:"[_+_ [_*_ a b] c]" (resolve "a * b + c");
      equal_string ~expected:"[_+_ [_+_ a b] c]" (resolve "a + b + c");
      equal_string ~expected:"[_∷_ a [_∷_ b c]]" (resolve "a ∷ b ∷ c");
      equal_string ~expected:"[_≡_ [_+_ a b] [_∷_ c d]]"
        (resolve "a + b ≡ c ∷ d");
      equal_string ~expected:"[_+_ [_*_ a b] [_*_ c d]]"
        (resolve "a * b + c * d"));
  it "should ensure that application binds tighter than operators" (fun () ->
      equal_string ~expected:"[_+_ (f a b) (g c)]" (resolve "f a b + g c");
      equal_string ~expected:"(f a)" (resolve "f a");
      equal_string ~expected:"a" (resolve "a"));
  it "should consume one token in an inner binding hole" (fun () ->
      let notation =
        Option.get (Mixfix.notation "_take_in_" Mixfix.default_fixity)
      in
      let competing = Option.get (Mixfix.notation "x_" Mixfix.default_fixity) in
      let resolve notation =
        Mixfix.resolve
          [|
            Mixfix.Atom "head";
            Mixfix.Part ("take", "take", [ notation ]);
            Mixfix.Part ("x", "x", [ competing ]);
            Mixfix.Part ("in", "in", [ notation ]);
            Mixfix.Atom "body";
          |]
      in
      require
        (Result.is_error (resolve notation))
        "an operator became an operand";
      match resolve (Mixfix.with_binding_holes notation [ 1 ]) with
      | Ok tree -> equal_string ~expected:"[_take_in_ head x body]" (show tree)
      | Error _ -> fail "a binding hole did not consume the name part");
  it "should ensure that prefix, postfix, and closed operators resolve"
    (fun () ->
      equal_string ~expected:"[¬_ [_≡_ a b]]" (resolve "¬ a ≡ b");
      equal_string ~expected:"[_+_ [-_ a] b]" (resolve "- a + b");
      equal_string ~expected:"[_+_ [_! a] b]" (resolve "a ! + b");
      equal_string ~expected:"(f [[_] [_+_ a b]] c)" (resolve "f [ a + b ] c");
      equal_string ~expected:"([[_] f] a)" (resolve "[ f ] a");
      equal_string ~expected:"[⟨_,_⟩ [_+_ a b] c]" (resolve "⟨ a + b , c ⟩"));
  it "should try the next operator when one would leave an atom behind"
    (fun () ->
      (* [Data.List.Kleene] exports a postfix [_+] next to an infix [_+_].
         Only an application consumes an atom, so the postfix reading of
         [x + y] cannot be completed. *)
      let shared =
        List.filter_map
          (fun (name, fixity) -> Mixfix.notation name fixity)
          [
            ("_+", fixity Mixfix.Left 4.0);
            ("_+_", fixity Mixfix.Left 6.0);
            ("_*_", fixity Mixfix.Left 3.0);
          ]
      in
      let parse candidates text =
        let token word =
          match
            List.filter
              (fun (notation : Mixfix.notation) ->
                Array.exists (String.equal word) notation.parts)
              candidates
          with
          | [] -> Mixfix.Atom word
          | found -> Mixfix.Part (word, word, found)
        in
        match
          Mixfix.resolve
            (Array.of_list (List.map token (String.split_on_char ' ' text)))
        with
        | Ok tree -> show tree
        | Error position -> "error at " ^ string_of_int position
      in
      equal_string ~expected:"[_+_ x y]" (parse shared "x + y");
      equal_string ~expected:"[_+ x]" (parse shared "x +");
      (* An operator after the postfix form keeps it. *)
      equal_string ~expected:"[_*_ [_+ x] y]" (parse shared "x + * y");
      let postfix =
        List.filter
          (fun (notation : Mixfix.notation) -> notation.name = "_+")
          shared
      in
      equal_string ~expected:"error at 2" (parse postfix "x + y"));
  it "should ensure that general mixfix operators resolve" (fun () ->
      equal_string ~expected:"[if_then_else_ c [_+_ a b] d]"
        (resolve "if c then a + b else d");
      equal_string ~expected:"[if_then_ c a]" (resolve "if c then a");
      equal_string ~expected:"[if_then_else_ c [if_then_else_ d a b] e]"
        (resolve "if c then if d then a else b else e");
      equal_string ~expected:"[_[_]≔_ xs i [_*_ v w]]"
        (resolve "xs [ i ]≔ v * w");
      equal_string ~expected:"[_+_ [_[_]≔_ xs i v] w]"
        (resolve "xs [ i ]≔ v + w"));
  it "should ensure that one level needs one associativity" (fun () ->
      (* Non-associative operators do not chain. *)
      require
        (String.starts_with ~prefix:"error" (resolve "a ≡ b ≡ c"))
        "a non-associative chain parsed";
      (* Left and right associativity do not mix at one level. *)
      let mixed =
        notations
        @ List.filter_map
            (fun (name, fixity) -> Mixfix.notation name fixity)
            [ ("_⊕_", fixity Mixfix.Left 5.0) ]
      in
      let resolve_mixed text =
        let tokens =
          Array.of_list
            (List.map
               (fun word ->
                 match
                   List.filter
                     (fun (notation : Mixfix.notation) ->
                       Array.exists (String.equal word) notation.parts)
                     mixed
                 with
                 | [] -> Mixfix.Atom word
                 | candidates -> Mixfix.Part (word, word, candidates))
               (String.split_on_char ' ' text))
        in
        match Mixfix.resolve tokens with
        | Ok tree -> show tree
        | Error _ -> "error"
      in
      equal_string ~expected:"error" (resolve_mixed "a ∷ b ⊕ c");
      equal_string ~expected:"error" (resolve_mixed "a ⊕ b ∷ c");
      equal_string ~expected:"[_⊕_ [_⊕_ a b] c]" (resolve_mixed "a ⊕ b ⊕ c");
      (* Postfix operators chain: there is only one way to group them. *)
      equal_string ~expected:"[_! [_! a]]" (resolve "a ! !");
      equal_string ~expected:"[_[_]≔_ [_[_]≔_ xs i v] j w]"
        (resolve "xs [ i ]≔ v [ j ]≔ w"));
  it "should ensure that prefix operators join the right form of their level"
    (fun () ->
      equal_string ~expected:"[⊖_ [⊖_ a]]" (level "⊖ ⊖ a");
      (* A prefix operator reaches over right-associative operators of its level… *)
      equal_string ~expected:"[⊖_ [_⊗_ a b]]" (level "⊖ a ⊗ b");
      equal_string ~expected:"[_⊗_ a [⊖_ b]]" (level "a ⊗ ⊖ b");
      (* … and is no operand of a left-associative or non-associative one. *)
      equal_string ~expected:"error" (level "⊖ a ⊕ b");
      equal_string ~expected:"error" (level "a ⊕ ⊖ b");
      equal_string ~expected:"error" (level "⊖ a ≈ b");
      (* Under a tighter operator it needs parentheses; over one it does not. *)
      equal_string ~expected:"error" (level "a * ⊖ b");
      equal_string ~expected:"[⊖_ [_*_ a b]]" (level "⊖ a * b"));
  it "should ensure that postfix operators join the left form of their level"
    (fun () ->
      equal_string ~expected:"[_‼ [_‼ a]]" (level "a ‼ ‼");
      equal_string ~expected:"[_⊕_ [_‼ a] b]" (level "a ‼ ⊕ b");
      equal_string ~expected:"[_‼ [_⊕_ a b]]" (level "a ⊕ b ‼");
      equal_string ~expected:"error" (level "a ‼ ⊗ b");
      equal_string ~expected:"error" (level "a ⊗ b ‼");
      equal_string ~expected:"error" (level "a ‼ * b");
      equal_string ~expected:"[_‼ [_*_ a b]]" (level "a * b ‼");
      (* The right form and the left form of one level do not combine. *)
      equal_string ~expected:"error" (level "⊖ a ‼"));
  it
    "should ensure that a section is the prefix or postfix operator that \
     remains" (fun () ->
      equal_string ~expected:"<before _⊕_ a>" (level "_⊕ a");
      equal_string ~expected:"<after _⊕_ a>" (level "a ⊕_");
      (* The open side follows the rule of a prefix or postfix operator, the
     other side the rule of the operator itself. *)
      equal_string ~expected:"<before _∘_ [_∘_ f g]>" (level "_∘ f ∘ g");
      equal_string ~expected:"error" (level "_⊕ a ⊕ b");
      equal_string ~expected:"<after _⊕_ [_⊕_ a b]>" (level "a ⊕ b ⊕_");
      equal_string ~expected:"error" (level "f ∘ g ∘_");
      equal_string ~expected:"error" (level "f ∘_ ∘ g");
      equal_string ~expected:"<before _⊕_ [_*_ a b]>" (level "_⊕ a * b");
      equal_string ~expected:"<after _⊕_ [_*_ a b]>" (level "a * b ⊕_");
      equal_string ~expected:"error" (level "a ⊕_ * b");
      (* A section of an operator with several parts keeps its inner holes. *)
      equal_string ~expected:"<before _⟨_⟩_ f b>" (level "_⟨ f ⟩ b");
      equal_string ~expected:"<after _⟨_⟩_ a f>" (level "a ⟨ f ⟩_");
      equal_string ~expected:"<after if_then_else_ c a>"
        (level "if c then a else_");
      (* A hole can only be left open where the operator has one. *)
      equal_string ~expected:"error" (level "_⊖ a");
      equal_string ~expected:"error" (level "a ‼_");
      equal_string ~expected:"error" (level "⊕_"));
  (* An infix operator of another level is no part of a right form. *)
  it "should ensure that right forms take operators of their own level"
    (fun () ->
      equal_string ~expected:"[_∷_ [-_ a] b]" (resolve "- a ∷ b");
      equal_string ~expected:"error" (level "a * _⊕ b");
      equal_string ~expected:"<before _‼>" (level "_‼");
      (* A section with no hole after its part is closed: it is applied. *)
      equal_string ~expected:"(<before _‼> a)" (level "_‼ a"))
