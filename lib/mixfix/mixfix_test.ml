let describe, require, equal_int, equal_string =
  Test.(describe, require, equal_int, equal_string)

let raises, invalid_argument, fail = Test.(raises, invalid_argument, fail)

let fixity, tokens, show, resolve =
  Mixfix_fixture_test.(fixity, tokens, show, resolve)

let level = Mixfix_fixture_test.level

let () =
  describe "mixfix" @@ fun it ->
  it "should group a section with two open ends as a single argument" (fun () ->
      equal_string ~expected:"(f <_⟨_⟩_ _⟨ ⟩_ i> x)" (level "f _⟨ i ⟩_ x"));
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
  it "should ensure that a part shared with an inner operator ends the hole"
    (fun () ->
      (* [↦] is both the second part of [_,_↦_] and the operator [_↦_]. *)
      equal_string ~expected:"[_,_↦_ Γ k v]" (resolve "Γ , k ↦ v");
      equal_string ~expected:"[_↦_ k v]" (resolve "k ↦ v");
      equal_string ~expected:"[_,_↦_ Γ [_+_ a k] v]" (resolve "Γ , a + k ↦ v");
      equal_string ~expected:"[_,_↦_ Γ [[_] [_↦_ k w]] v]"
        (resolve "Γ , [ k ↦ w ] ↦ v");
      equal_string ~expected:"[_∷_ [_↦_ k v] Γ]" (resolve "k ↦ v ∷ Γ"));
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
        "a chain of 100 nested ternary operators did not parse")
