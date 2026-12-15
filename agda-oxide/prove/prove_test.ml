let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, same, fail = Test.(equal_string, same, fail)
let assert_eq, invalid_argument = Test.(assert_eq, invalid_argument)

let () =
  describe "prove" @@ fun it ->
  let prove text = Prove.run (Source.of_string text) in
  let solution text =
    match prove text with
    | Ok { solutions = [ solution ]; _ } -> solution.replacement
    | Ok _ -> fail "expected one solution"
    | Error error -> fail error.message
  in
  it "should check a synthesized identity again as source" (fun () ->
      let signature = "id : (A : Set) → A → A\nid = " in
      let replacement = solution (signature ^ "?") in
      match Check.run (Source.of_string (signature ^ replacement)) with
      | Ok checked -> equal_int ~expected:1 (Check.declarations checked)
      | Error diagnostic -> fail diagnostic.message);
  it "should retain printable uncaptured names in open goals" (fun () ->
      equal_string ~expected:"Set"
        (solution "choose : (A : Set₁) → Set₁\nchoose Set = ?");
      equal_string ~expected:"x" (solution "id : {A : Set} → A → A\nid x = ?");
      let source = "id : (A : Set) → (x2 : A) → A → A\nid A x2 = ?" in
      let replacement = solution source in
      require
        (String.starts_with ~prefix:"λ " replacement)
        "expected a fresh lambda";
      require
        (not (String.starts_with ~prefix:"λ x2 →" replacement))
        "a generated binder captured a name");
  it "should never publish unprovable or malicious candidates" (fun () ->
      require
        (Result.is_error (prove "bad : (A : Set) → A\nbad = ?"))
        "an arbitrary inhabitant was invented";
      let solve _ _ =
        Some (Term.Sort (Term.Universe (Term.Def Term.level_zero)))
      in
      match Check.run ~solve (Source.of_string "bad : Set\nbad = ?") with
      | Error diagnostic ->
          equal_string ~expected:"unsolved goal" diagnostic.message
      | Ok _ -> fail "a callback bypassed type checking");
  it "should distinguish search limits from finding no candidate" (fun () ->
      match
        Prove.run ~max_search:0
          (Source.of_string "id : (A : Set) → A → A\nid = ?")
      with
      | Error diagnostic -> assert_eq ~expected:Check.Resource diagnostic.kind
      | Ok _ -> fail "exhausted proof search succeeded");
  it "should reuse cached syntax for proof search" (fun () ->
      let tokens =
        Lex.scan (Source.of_string "id : (A : Set) → A → A\nid = ?")
      in
      let syntax = Result.get_ok (Check.parse tokens) in
      let result = Result.get_ok (Prove.from_syntax syntax) in
      same syntax (Check.syntax result.checked);
      equal_int ~expected:1 (List.length result.solutions));
  it "should check goals in constructor clauses again as source" (fun () ->
      let source =
        Source.of_string
          "data Nat : Set where\n\
          \  zero : Nat\n\
          \  suc : Nat → Nat\n\
           keep : Nat → Nat → Nat\n\
           keep zero m = ?\n\
           keep (suc n) m = (?)\n"
      in
      let result = Result.get_ok (Prove.run source) in
      equal_int ~expected:2 (List.length result.solutions);
      let tokens = Parse.tokens (Check.syntax result.checked) in
      let completed =
        List.fold_left
          (fun source (solution : Prove.solution) ->
            let token = Lex.token tokens solution.token in
            Result.get_ok
              (Source.replace source ~start:token.#start ~removed:token.#length
                 ~inserted:solution.replacement))
          source
          (List.rev result.solutions)
      in
      require
        (Result.is_ok (Check.run completed))
        "constructor-clause proof edits failed source rechecking");
  it "should reject negative search and goal limits" (fun () ->
      let source = Source.of_string "x : Set₁\nx = Set\n" in
      invalid_argument (fun () -> ignore (Prove.run ~max_search:(-1) source));
      invalid_argument (fun () -> ignore (Prove.run ~max_goals:(-1) source)));
  it "should spend exactly the search steps of introduction and assumption"
    (fun () ->
      let source = Source.of_string "id : (A : Set) → A → A\nid = ?" in
      (match Prove.run ~max_search:5 source with
      | Ok result -> equal_int ~expected:0 result.remaining_search
      | Error diagnostic -> fail diagnostic.message);
      match Prove.run ~max_search:4 source with
      | Error diagnostic ->
          assert_eq ~expected:Check.Resource diagnostic.kind;
          equal_string ~expected:"proof search or output budget exhausted"
            diagnostic.message
      | Ok _ -> fail "a search past its step budget succeeded");
  it "should bound the number of searched goals" (fun () ->
      let source =
        Source.of_string
          "a : (A : Set) → A → A\na = ?\nb : (A : Set) → A → A\nb = ?\n"
      in
      (match Prove.run ~max_goals:2 source with
      | Ok result -> equal_int ~expected:2 (List.length result.solutions)
      | Error diagnostic -> fail diagnostic.message);
      match Prove.run ~max_goals:1 source with
      | Error diagnostic -> assert_eq ~expected:Check.Resource diagnostic.kind
      | Ok _ -> fail "a search past its goal budget succeeded");
  it "should render implicit binders and avoid taken generated names" (fun () ->
      (* The clause binds a trailing hidden argument itself, so a goal of
         hidden function type sits in an argument here. *)
      equal_string ~expected:"λ {x2} → x2"
        (solution "f : (A : Set) → (({x : A} → A) → A) → A\nf A k = k ?");
      equal_string ~expected:"λ x1' → x1'"
        (solution "g : (x1 : Set) → x1 → x1\ng x1 = ?"));
  it "should never publish an assumption hidden by a shadowing binder"
    (fun () ->
      match prove "s : (A B : Set) → A → B → A\ns A B x = λ x → ?" with
      | Error diagnostic ->
          equal_string ~expected:"unsolved goal" diagnostic.message
      | Ok _ -> fail "a shadowed variable was published as a solution");
  it "should skip a hidden argument that the clause binds without a name"
    (fun () ->
      (* As upstream, [f A] binds [{x}], but the body cannot name it. *)
      match prove "f : (A : Set) → {x : A} → A\nf A = ?" with
      | Error diagnostic ->
          equal_string ~expected:"unsolved goal" diagnostic.message
      | Ok _ -> fail "an unnamed hidden argument was published");
  it "should skip inaccessible assumptions" (fun () ->
      match prove "f : (A : Set) → A → A\nf A _ = ?" with
      | Error diagnostic ->
          equal_string ~expected:"unsolved goal" diagnostic.message
      | Ok _ -> fail "an inaccessible variable was published as a solution");
  it "should bound the rendered solution at one mebibyte" (fun () ->
      let source size =
        let name = String.make size 'x' in
        Printf.sprintf "f : (A : Set) → A → A\nf A %s = ?" name
      in
      equal_int ~expected:(1024 * 1024)
        (String.length (solution (source (1024 * 1024))));
      match prove (source ((1024 * 1024) + 1)) with
      | Error diagnostic -> assert_eq ~expected:Check.Resource diagnostic.kind
      | Ok _ -> fail "an oversized solution was rendered")
