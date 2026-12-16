let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, raises = Test.(equal_string, raises)
let invalid_argument, fail, failf = Test.(invalid_argument, fail, failf)
let fixity, notations, tokens = Mixfix_fixture_test.(fixity, notations, tokens)
let show, resolve, level = Mixfix_fixture_test.(show, resolve, level)

let () =
  describe "mixfix" @@ fun it ->
  it "should group a section with two open ends as a single argument" (fun () ->
      equal_string ~expected:"(f <_⟨_⟩_ _⟨ ⟩_ i> x)" (level "f _⟨ i ⟩_ x"));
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
  it "should leave the first part of a step for the enclosing reasoning chain"
    (fun () ->
      equal_string
        ~expected:"[_≡_by_ [_≡_by_ [begin_ [_+_ a b]] [_+_ c d] (f p)] e q]"
        (resolve "begin a + b ≡ c + d by f p ≡ e by q");
      equal_string ~expected:"[begin_ [_≡_ a b]]" (resolve "begin a ≡ b");
      equal_string ~expected:"[_≡_by_ a [begin_ [_≡_ b c]] p]"
        (resolve "a ≡ begin b ≡ c by p");
      require
        (Result.is_error
           (Mixfix.resolve (tokens [ "begin"; "a"; "≡"; "b"; "by" ])))
        "a step without a proof parsed");
  it "should parse a full infix expression in a reasoning step's inner hole"
    (fun () ->
      equal_string
        ~expected:"[_≡_by_ [_≡_by_ [begin_ a] [_∨_ b c] p] [_∩_ d e] q]"
        (resolve "begin a ≡ b ∨ c by p ≡ d ∩ e by q");
      equal_string ~expected:"[begin_ [_∩_ [_≡_ a b] c]]"
        (resolve "begin a ≡ b ∩ c");
      equal_string ~expected:"[_≡_by_ a [begin_ [_∩_ [_≡_ b c] d]] p]"
        (resolve "a ≡ begin b ≡ c ∩ d by p");
      let chain =
        tokens
          ([ "begin"; "a" ]
          @ List.concat
              (List.init 100 (fun _ -> [ "≡"; "b"; "∨"; "c"; "by"; "p" ])))
      in
      raises ~expected:"Mixfix.Resource_exhausted"
        ~matches:(function Mixfix.Resource_exhausted -> true | _ -> false)
        (fun () -> ignore (Mixfix.resolve ~max_steps:100 chain));
      require
        (Result.is_ok (Mixfix.resolve ~max_steps:10_000 chain))
        "a complete reasoning chain did not parse");
  it "should keep ordinary applications in source order within their budget"
    (fun () ->
      require (Mixfix.resolve [||] = Error (-1)) "the empty token array parsed";
      let tokens = Array.init 1024 (fun index -> Mixfix.Atom index) in
      raises ~expected:"Mixfix.Resource_exhausted"
        ~matches:(function Mixfix.Resource_exhausted -> true | _ -> false)
        (fun () -> ignore (Mixfix.resolve ~max_steps:0 tokens));
      invalid_argument (fun () ->
          ignore (Mixfix.resolve ~max_steps:(-1) tokens));
      match Mixfix.resolve ~max_steps:1 tokens with
      | Ok (Mixfix.Apply (Mixfix.Leaf 0, arguments)) ->
          equal_int ~expected:1023 (List.length arguments);
          List.iteri
            (fun index -> function
              | Mixfix.Leaf value -> equal_int ~expected:(index + 1) value
              | _ -> fail "an argument changed shape")
            arguments
      | _ -> fail "the head of an ordinary application changed");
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
  it "should ensure that a part shared with an inner operator ends the hole"
    (fun () ->
      (* [↦] is both the second part of [_,_↦_] and the operator [_↦_]. *)
      equal_string ~expected:"[_,_↦_ Γ k v]" (resolve "Γ , k ↦ v");
      equal_string ~expected:"[_↦_ k v]" (resolve "k ↦ v");
      equal_string ~expected:"[_,_↦_ Γ [_+_ a k] v]" (resolve "Γ , a + k ↦ v");
      equal_string ~expected:"[_,_↦_ Γ [[_] [_↦_ k w]] v]"
        (resolve "Γ , [ k ↦ w ] ↦ v");
      equal_string ~expected:"[_∷_ [_↦_ k v] Γ]" (resolve "k ↦ v ∷ Γ"));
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
  it "should ensure that unparsable sequences report how far they got"
    (fun () ->
      equal_string ~expected:"error at 1" (resolve "a +");
      equal_string ~expected:"error at 0" (resolve "+ a");
      equal_string ~expected:"error at 2" (resolve "a + +");
      equal_string ~expected:"error at 3" (resolve "⟨ a , b");
      match Mixfix.resolve [||] with
      | Error 0 | Error -1 -> ()
      | _ -> fail "an empty sequence parsed");
  (* An operator continues only with its own parts, in order, each spelled as
   the operator spells it and naming the operator among its candidates. *)
  it "should ensure that operators continue only with their own parts"
    (fun () ->
      equal_string ~expected:"error at 0" (resolve "then c then a else b");
      equal_string ~expected:"error" (level "if c then a then");
      equal_string ~expected:"error" (level "if c then a then_");
      (* Only an operator of one part is a section [e ∙_] of its first part. *)
      equal_string ~expected:"error" (level "a ⟨_");
      equal_string ~expected:"error" (level "_⟩ f ⟩ b");
      let if_then =
        List.filter
          (fun (notation : Mixfix.notation) -> notation.name = "if_then_")
          notations
      in
      let stranger =
        [|
          Mixfix.Part ("if", "if", if_then);
          Mixfix.Atom "c";
          Mixfix.Part ("then", "then", []);
          Mixfix.Atom "a";
        |]
      in
      require
        (Result.is_error (Mixfix.resolve stranger))
        "a part that does not name the operator continued it");
  it "should let a qualified first part select its plain delimiters" (fun () ->
      let choices =
        [ Option.get (Mixfix.notation "if_then_" Mixfix.default_fixity) ]
      in
      let first = Mixfix.Qualified_part ("M.if", "if", choices) in
      let phrase delimiter =
        [| first; Mixfix.Atom "c"; delimiter; Mixfix.Atom "a" |]
      in
      assert (
        Mixfix.resolve (phrase (Mixfix.Part ("then", "then", [])))
        = Ok
            (Mixfix.Operator
               ("if_then_", "M.if", [ Mixfix.Leaf "c"; Mixfix.Leaf "a" ])));
      assert (
        Result.is_error
          (Mixfix.resolve
             (phrase (Mixfix.Qualified_part ("M.then", "then", choices))))));
  it "should retry a closed form when an equal-level prefix strands a delimiter"
    (fun () ->
      let op name associativity level =
        Option.get (Mixfix.notation name (fixity associativity level))
      in
      let power = op "_^_" Mixfix.Right 8.0 in
      let prefix = op "pos_" Mixfix.Non 8.0 in
      let closed = op "pos_less_end" Mixfix.Non 20.0 in
      let choices = [ prefix; closed ] in
      let atom x = Mixfix.Atom x and part x ops = Mixfix.Part (x, x, ops) in
      let start = [ atom "x"; part "^" [ power ] ] in
      let left = Mixfix.Qualified_part ("M.pos", "pos", choices) in
      let parse head tail =
        Mixfix.resolve (Array.of_list (start @ [ head; atom "m" ] @ tail))
      in
      let check head delimiters =
        match
          parse head [ part "less" delimiters; atom "n"; part "end" delimiters ]
        with
        | Ok tree ->
            equal_string ~expected:"[_^_ x [pos_less_end m n]]" (show tree)
        | Error _ -> fail "a short prefix consumed the first closed part"
      in
      check left [];
      check (part "pos" choices) [ closed ];
      require
        (Result.is_error (parse left [ part "less" []; atom "n" ]))
        "accepted a missing closing delimiter";
      require
        (Result.is_error
           (parse (part "pos" choices)
              [ part "less" []; atom "n"; part "end" [] ]))
        "an unqualified prefix borrowed a foreign delimiter";
      let wrapper = op "begin_less_" Mixfix.Non 2.0 in
      let wrapped =
        Array.of_list
          ((part "begin" [ wrapper ] :: start)
          @ [ left; atom "m"; part "less" [ wrapper ]; atom "n" ])
      in
      (match Mixfix.resolve wrapped with
      | Ok tree ->
          equal_string ~expected:"[begin_less_ [_^_ x [pos_ m]] n]" (show tree)
      | Error _ -> fail "the enclosing delimiter was consumed");
      let less = op "_less_" Mixfix.Non 3.0 in
      match parse left [ part "less" [ less ]; atom "n" ] with
      | Ok tree ->
          equal_string ~expected:"[_less_ [_^_ x [pos_ m]] n]" (show tree)
      | Error _ -> fail "an infix was mistaken for a delimiter");
  (* An infix operator of another level is no part of a right form. *)
  it "should ensure that right forms take operators of their own level"
    (fun () ->
      equal_string ~expected:"[_∷_ [-_ a] b]" (resolve "- a ∷ b");
      equal_string ~expected:"error" (level "a * _⊕ b");
      equal_string ~expected:"<before _‼>" (level "_‼");
      (* A section with no hole after its part is closed: it is applied. *)
      equal_string ~expected:"(<before _‼> a)" (level "_‼ a"));
  (* One step for the atom, then one for each attempt at an operator and each
   operand: [a + b] costs three. *)
  it "should ensure that every attempt costs a step" (fun () ->
      let exhausted max_steps words =
        match Mixfix.resolve ~max_steps (tokens words) with
        | _ -> false
        | exception Mixfix.Resource_exhausted -> true
      in
      require (not (exhausted 1 [ "a" ])) "one atom needs one step";
      require (exhausted 0 [ "a" ]) "no step resolved an atom";
      require (not (exhausted 3 [ "a"; "+"; "b" ])) "an infix needs three steps";
      require (exhausted 2 [ "a"; "+"; "b" ]) "an attempt cost no step");
  it "should bound names are never operator parts" (fun () ->
      equal_string ~expected:"(a + b)" (resolve ~bound:[ "+" ] "a + b"));
  it "should allow a nested operator to begin with an enclosing delimiter"
    (fun () ->
      equal_string ~expected:"[_step_more_ a b c]" (resolve "a step b more c");
      equal_string ~expected:"[_step_more_ a [_more_ok_ b f c] d]"
        (resolve "a step b more f ok c more d");
      require
        (Result.is_error
           (Mixfix.resolve
              (tokens [ "a"; "step"; "b"; "more"; "f"; "ok"; "c" ])))
        "the nested operator consumed the only enclosing delimiter");
  it "should retry a shorter judgement when a delimiter would be stranded"
    (fun () ->
      equal_string ~expected:"[_×_ [_⊢_≃_ g a b] [_∶_∈_ x t d]]"
        (resolve "g ⊢ a ≃ b × x ∶ t ∈ d");
      equal_string ~expected:"[_⊢_≃_∶_ g a b t]" (resolve "g ⊢ a ≃ b ∶ t");
      equal_string ~expected:"[[_] [_⊢_≃_∶_ g a b t]]"
        (resolve "[ g ⊢ a ≃ b ∶ t ]");
      require
        (String.starts_with ~prefix:"error" (resolve "g ⊢ a ≃ b × x ∶ t ∈"))
        "a missing final operand was accepted");
  it "should reserve the last repeated delimiter for the enclosing operator"
    (fun () ->
      equal_string ~expected:"[_∙∙_∙∙_ a [_∙∙_∙∙_ b c d] e]"
        (resolve "a ∙∙ b ∙∙ c ∙∙ d ∙∙ e");
      equal_string ~expected:"[_∙∙_∙∙_ a [_∙∙_∙∙_ b [_∙∙_∙∙_ c d e] f] g]"
        (resolve "a ∙∙ b ∙∙ c ∙∙ d ∙∙ e ∙∙ f ∙∙ g");
      equal_string
        ~expected:"[_∙∙_∙∙_ a [_∙∙_∙∙_ (b x y) [_∙∙_∙∙_ c d e] f] (g z)]"
        (resolve "a ∙∙ b x y ∙∙ c ∙∙ d ∙∙ e ∙∙ f ∙∙ g z");
      require
        (String.starts_with ~prefix:"error"
           (resolve "a ∙∙ b ∙∙ c ∙∙ d ∙∙ e ∙∙ f"))
        "an unpaired delimiter closed a ternary chain";
      require
        (Result.is_error
           (Mixfix.resolve (tokens [ "a"; "∙∙"; "b"; "∙∙"; "c"; "∙∙"; "d" ])))
        "an incomplete ternary chain parsed");
  it "should charge the retry for a nested chain to the original budget"
    (fun () ->
      let chain =
        tokens (List.init 401 (fun i -> if i mod 2 = 0 then "a" else "∙∙"))
      in
      raises ~expected:"Mixfix.Resource_exhausted"
        ~matches:(function Mixfix.Resource_exhausted -> true | _ -> false)
        (fun () -> ignore (Mixfix.resolve ~max_steps:100 chain));
      require
        (Result.is_ok (Mixfix.resolve ~max_steps:10_000 chain))
        "a chain of 100 nested ternary operators did not parse");
  it "should ensure that backtracking is bounded" (fun () ->
      let words =
        List.init 200 (fun index -> if index mod 2 = 0 then "a" else "+")
      in
      raises ~expected:"Mixfix.Resource_exhausted"
        ~matches:(function Mixfix.Resource_exhausted -> true | _ -> false)
        (fun () -> ignore (Mixfix.resolve ~max_steps:10 (tokens words)));
      invalid_argument (fun () -> ignore (Mixfix.resolve ~max_steps:(-1) [||]));
      (* A long chain stays linear in practice. *)
      match Mixfix.resolve ~max_steps:10_000 (tokens (words @ [ "a" ])) with
      | Ok _ -> ()
      | Error _ -> fail "a long left-associative chain did not parse");
  it "should parse each hole once in chains whose operators share a part"
    (fun () ->
      (* Equational reasoning: both step forms begin with [≈⟨], so the hole
         of a step that ends with [⟨] is first tried up to a [⟩]. Without
         remembering parsed holes, [⟨] then opens [_⟨_⟩_] over the rest of
         the chain, and the attempts grow exponentially with its length. *)
      let chain =
        List.filter_map
          (fun (name, fixity) -> Mixfix.notation name fixity)
          [
            ("begin_", fixity Mixfix.Non 1.0);
            ("_≈⟨_⟩_", fixity Mixfix.Right 2.0);
            ("_≈⟨_⟨_", fixity Mixfix.Right 2.0);
            ("_∎", fixity Mixfix.Non 3.0);
            ("_⟨_⟩_", fixity Mixfix.Left 0.0);
            ("_$_", fixity Mixfix.Right (-1.0));
          ]
      in
      let token word =
        match
          List.filter
            (fun (notation : Mixfix.notation) ->
              Array.exists (String.equal word) notation.parts)
            chain
        with
        | [] -> Mixfix.Atom word
        | candidates -> Mixfix.Part (word, word, candidates)
      in
      let steps = 16 in
      let words =
        "begin" :: "x0"
        :: List.concat
             (List.init steps (fun index ->
                  let close = if index mod 3 = 0 then "⟩" else "⟨" in
                  [
                    "≈⟨"; "p"; "$"; "q"; close; "x" ^ string_of_int (index + 1);
                  ]))
        @ [ "∎" ]
      in
      let rec expected index =
        if index = steps then "[_∎ x" ^ string_of_int index ^ "]"
        else
          Printf.sprintf "[%s x%d [_$_ p q] %s]"
            (if index mod 3 = 0 then "_≈⟨_⟩_" else "_≈⟨_⟨_")
            index
            (expected (index + 1))
      in
      match
        Mixfix.resolve ~max_steps:5_000 (Array.of_list (List.map token words))
      with
      | Ok tree ->
          equal_string ~expected:("[begin_ " ^ expected 0 ^ "]") (show tree)
      | Error position -> failf "the chain stopped at token %d" position)
