let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, raises = Test.(equal_string, raises)
let invalid_argument, fail, failf = Test.(invalid_argument, fail, failf)
let assert_eq = Test.assert_eq

let () =
  describe "parse" @@ fun it ->
  let scan text = Lex.scan (Source.of_string text) in

  let parse text = Parse.parse (scan text) in

  let declarations text = Parse.declarations (parse text) in

  let rejects text fragment =
    match parse text with
    | _ -> failf "accepted %S" text
    | exception Parse.Error { message; _ } ->
        let size = String.length fragment in
        let rec search position =
          position + size <= String.length message
          && (String.sub message position size = fragment
             || search (position + 1))
        in
        require (search 0) (Printf.sprintf "unexpected message: %s" message)
  in

  let rejects_at text token message =
    match parse text with
    | exception Parse.Error error ->
        assert_eq ~expected:{ Parse.token; message } error
    | _ -> failf "accepted %S" text
  in

  let clause (declaration : Parse.declaration) =
    match declaration.decl with
    | Parse.Clause clause -> clause
    | _ -> fail "expected a clause"
  in
  it "should recognize a module header with mixed instance delimiters"
    (fun () ->
      let file = parse "module M ⦃ x : A }} {{ y : A ⦄ where\nf : A" in
      match Parse.header file with
      | Some (_, [ { visibility = Instance; _ }; { visibility = Instance; _ } ])
        ->
          equal_int ~expected:1 (List.length (Parse.declarations file))
      | _ -> fail "a mixed instance delimiter changed the module header");
  it "should parse a record pattern in a let as a clause" (fun () ->
      let outer =
        clause
          (List.hd
             (declarations "f r = let record { x = a ; y = b } = r in a\n"))
      in
      match outer.rhs with
      | Some { form = Let ([ binding ], _); _ } -> (
          match (clause binding).lhs.form with
          | Record_expr [ _; _ ] -> ()
          | _ -> fail "expected two record field patterns")
      | _ -> fail "expected a single let binding");
  it "should separate siblings and continuations by layout" (fun () ->
      equal_int ~expected:2 (List.length (declarations "f : Set₁\nf = Set\n"));
      equal_int ~expected:2
        (List.length (declarations "f :\n  Set₁\nf =\n    Set\n"));
      match
        declarations
          "module T where\n\
           module M where\n\
          \  a : Set₁\n\
          \  a = Set\n\
           b : Set₁\n\
           b = Set\n"
      with
      | [ { decl = Parse.Module { body; _ }; _ }; _; _ ] ->
          equal_int ~expected:2 (List.length body)
      | _ -> fail "a shallower line did not close the nested block");
  it "should leave declaration delimiters for the enclosing let" (fun () ->
      (match declarations "f = let x = a; y = x in y\ng = x\n" with
      | [ f; _ ] -> (
          match (clause f).rhs with
          | Some { form = Parse.Let ([ _; _ ], _); _ } -> ()
          | _ -> fail "expected two let declarations")
      | _ -> fail "the let consumed its sibling");
      let check ending expected =
        let tokens = scan ("f = let x = y " ^ ending) in
        match Parse.parse tokens with
        | exception Parse.Error { token; message } ->
            equal_string ~expected:ending (Lex.text tokens token);
            equal_string ~expected message
        | _ -> fail "accepted a let without in"
      in
      List.iter (fun closing -> check closing "expected in") [ ")"; "}"; "⦄" ];
      check ":" "unexpected token after a declaration");
  it "should start nested layout left of a tentative column" (fun () ->
      match
        declarations
          {|
private module _ where
  one : Set₁
  one = Set
two : Set₁
two = Set
|}
      with
      | [
       {
         decl = Parse.Block (Private, [ { decl = Parse.Module { body; _ }; _ } ]);
         _;
       };
       _;
       _;
      ] ->
          equal_int ~expected:2 (List.length body)
      | _ -> fail "the private module closed before its body");
  it "should give a top-level header its unindented declarations" (fun () ->
      let file =
        parse "{-# OPTIONS --safe #-}\nmodule A.B where\nx : Set₁\nx = Set\n"
      in
      (match Parse.header file with
      | Some (name, []) ->
          equal_string ~expected:"A.B"
            (Parse.name_text (Parse.tokens file) name)
      | _ -> fail "missing module header");
      equal_int ~expected:1 (List.length (Parse.preamble file));
      equal_int ~expected:2 (List.length (Parse.declarations file)));
  it "should distinguish a header from an alias after leading imports"
    (fun () ->
      let leading = "import A\nopen A\n" in
      let file = parse (leading ^ "module M (let x = y) where\nf = x\n") in
      require (Option.is_some (Parse.header file)) "the let hid the header";
      equal_int ~expected:2 (List.length (Parse.preamble file));
      equal_int ~expected:1 (List.length (Parse.declarations file));
      let alias = parse (leading ^ "module M = A\n") in
      assert_eq ~expected:None (Parse.header alias);
      assert_eq ~expected:[] (Parse.preamble alias);
      match Parse.declarations alias with
      | [
       { decl = Import _; _ };
       { decl = Open _; _ };
       { decl = Module_alias _; _ };
      ] ->
          ()
      | _ -> fail "the alias or its leading declarations moved");
  it "should report a missing module where at EOF after an import" (fun () ->
      let tokens = scan "import A\nmodule M (X : Set)\n" in
      match Parse.parse tokens with
      | exception Parse.Error { token; message } ->
          equal_int ~expected:(Lex.count tokens) token;
          equal_string ~expected:"expected module where" message
      | _ -> fail "accepted a truncated module");
  it "should locate errors in nested and clause-local module bodies" (fun () ->
      List.iter
        (fun prefix ->
          rejects_at prefix 9 "expected module where";
          rejects_at (prefix ^ "\nwhere\ng = y") 10 "expected module where";
          rejects_at
            (prefix ^ " where\n  x = )\ng = z")
            17 "expected an expression")
        [ "module Root where\nmodule M"; "f = x module M" ];
      rejects_at "module Root where\nopen module M where" 12
        "expected a module application");
  it "should close empty blocks before the next sibling" (fun () ->
      match declarations "data Empty : Set where\nx : Set₁\nx = Set\n" with
      | [ { decl = Parse.Data { constructors = Some []; _ }; _ }; _; _ ] -> ()
      | _ -> fail "an empty constructor block consumed its sibling");
  it "should put the primitive signatures in their own layout block" (fun () ->
      match
        declarations "primitive\n  first : Set\n  second : Set\nnext : Set\n"
      with
      | [
       { decl = Parse.Block (Parse.Primitive, [ first; second ]); _ };
       { decl = Parse.Signature _; _ };
      ] -> (
          match (first.decl, second.decl) with
          | Parse.Signature _, Parse.Signature _ -> ()
          | _ -> fail "expected two primitive signatures")
      | _ -> fail "the primitive block did not end before its sibling");
  it "should keep operators raw until names resolve" (fun () ->
      match declarations "(x ∷ xs) ++ ys = x ∷ (xs ++ ys)\n" with
      | [ declaration ] -> (
          let clause = clause declaration in
          match (clause.lhs.form, clause.rhs) with
          | ( Parse.Raw_app [ _; _; _ ],
              Some { form = Parse.Raw_app [ _; _; _ ]; _ } ) ->
              ()
          | _ -> fail "operator application was not kept raw")
      | _ -> fail "expected one clause");
  it "should attach with, rewrite, and where to their clause" (fun () ->
      match
        declarations
          "f x with g x in eq | h x\n\
           ... | a | b = a\n\
           k x rewrite p x | q x = r\n\
          \  where\n\
          \  r = x\n"
      with
      | [ parent; child; rewritten ] ->
          let parent = clause parent in
          equal_int ~expected:2 (List.length parent.withs);
          require
            ((List.hd parent.withs).binder <> None)
            "the equation binder was dropped";
          assert_eq ~expected:None parent.rhs;
          let child = clause child in
          equal_int ~expected:2 (List.length child.with_patterns);
          assert_eq ~expected:Parse.Ellipsis child.lhs.form;
          let rewritten = clause rewritten in
          equal_int ~expected:2 (List.length rewritten.rewrites);
          require
            (match rewritten.where_ with
            | Some (Parse.Local_where [ _ ]) -> true
            | _ -> false)
            "the where block was not attached"
      | _ -> fail "with clauses were not split into siblings");
  it "should keep a face constraint among the clause's patterns" (fun () ->
      match declarations "sys i (i = i0) = A\n" with
      | [ declaration ] -> (
          match clause declaration with
          | {
           lhs =
             {
               form =
                 Parse.Raw_app
                   [
                     _; _; { form = Parse.Paren { form = Parse.Equal _; _ }; _ };
                   ];
               _;
             };
           rhs = Some _;
           _;
          } ->
              ()
          | _ -> fail "the face constraint was not a pattern of the clause")
      | _ -> fail "the clause was split");
  it "should scope a do block's lets over the statements after them" (fun () ->
      (match
         declarations
           "f = do\n  let a = y\n      b = z\n  g a\n  let c = a in h c\n"
       with
      | [ declaration ] -> (
          match clause declaration with
          | {
           rhs =
             Some
               {
                 form =
                   Parse.Do
                     ( [ Parse.Do_let (_, [ _; _ ]); Parse.Do_then _ ],
                       Do_result { form = Parse.Let ([ _ ], _); _ } );
                 _;
               };
           _;
          } ->
              ()
          | _ -> fail "the do lets were not kept in order")
      | _ -> fail "the do block was split");
      rejects "f = do\n  let x = m\n" "a do block must end with an expression");
  it "should keep the names of unquoting declarations and macro blocks"
    (fun () ->
      let file =
        parse
          "unquoteDecl f g = m\n\
           unquoteDef h = n\n\
           unquoteDecl data D constructor c {- gap -} d = o\n\
           unquoteDecl data E = p\n\
           unquoteDecl data F constructor = q\n\
           macro\n\
          \  k = l\n"
      in
      match Parse.declarations file with
      | [
       { decl = Parse.Unquote { kind = Unquote_decl; names; _ }; _ };
       { decl = Parse.Unquote { kind = Unquote_def; names = [ _ ]; _ }; _ };
       { decl = Parse.Unquote { kind = Unquote_data; names = data; _ }; _ };
       { decl = Parse.Unquote { kind = Unquote_data; names = [ _ ]; _ }; _ };
       { decl = Parse.Unquote { kind = Unquote_data; names = [ _ ]; _ }; _ };
       { decl = Parse.Block (Parse.Macro, [ _ ]); _ };
      ] ->
          let spellings = List.map (Lex.text (Parse.tokens file)) in
          assert_eq ~expected:[ "f"; "g" ] (spellings names);
          assert_eq ~expected:[ "D"; "c"; "d" ] (spellings data)
      | _ -> fail "the reflection declarations were not kept");
  it "should report the exact token and diagnostic for missing or extra names"
    (fun () ->
      rejects_at "unquoteDecl = m\n" 2 "expected a name to define";
      rejects_at "unquoteDef data D = m\n" 2 "expected a name to define";
      rejects_at "unquoteDecl data = m\n" 4 "expected a datatype name";
      rejects_at "unquoteDecl data D c = m\n" 6 "expected equals";
      rejects_at "infixl 5\nf = x\n" 4 "expected an operator name");
  it "should keep overlapping fields and the names an opaque block unfolds"
    (fun () ->
      (match
         declarations
           "record R : Set₁ where\n\
           \  field\n\
           \    overlap ⦃ x ⦄ : Set\n\
            opaque\n\
           \  unfolding f M.g\n\
           \  h = f\n"
       with
      | [
       {
         decl =
           Parse.Record
             {
               body =
                 Some
                   [
                     {
                       decl =
                         Parse.Block
                           ( Parse.Field,
                             [
                               {
                                 decl =
                                   Parse.Block
                                     ( Parse.Overlap,
                                       [
                                         {
                                           decl =
                                             Parse.Signature
                                               { visibility = Instance; _ };
                                           _;
                                         };
                                       ] );
                                 _;
                               };
                             ] );
                       _;
                     };
                   ];
               _;
             };
         _;
       };
       {
         decl =
           Parse.Block
             (Parse.Opaque, [ { decl = Parse.Unfolding [ _; _ ]; _ }; _ ]);
         _;
       };
      ] ->
          ()
      | _ -> fail "the overlap block or the unfolding was not kept");
      match declarations "opaque\n  unfolding\n  X : Set₁\n  X = Set\n" with
      | [
       {
         decl =
           Parse.Block
             ( Parse.Opaque,
               [
                 { decl = Parse.Unfolding []; _ };
                 { decl = Parse.Signature _; _ };
                 { decl = Parse.Clause _; _ };
               ] );
         _;
       };
      ] ->
          ()
      | _ ->
          fail "an empty unfolding list must leave the next declaration intact");
  it "should read consecutive rewrite keywords as one sequence" (fun () ->
      match declarations "f x\n  rewrite p x\n  rewrite q x | r x\n  = s\n" with
      | [ declaration ] ->
          let rewritten = clause declaration in
          equal_int ~expected:3 (List.length rewritten.rewrites);
          require (rewritten.rhs <> None) "the body was lost"
      | _ -> fail "a rewrite started a new declaration");
  it "should keep clause items in order across bars and repeated keywords"
    (fun () ->
      let file =
        parse
          "f x rewrite a x | b rewrite c using p ← y | q <- g p using r ← h q \
           = r\n"
      in
      let text = Parse.name_text (Parse.tokens file) in
      match Parse.declarations file with
      | [ declaration ] ->
          let parsed = clause declaration in
          assert_eq ~expected:[ "a x"; "b"; "c" ]
            (List.map text parsed.rewrites);
          assert_eq
            ~expected:[ ("p", "y"); ("q", "g p"); ("r", "h q") ]
            (List.map (fun (p, e) -> (text p, text e)) parsed.using_);
          assert_eq ~expected:(Some "r") (Option.map text parsed.rhs)
      | _ -> fail "expected a single clause");
  it "should require an item after each rewrite or using separator" (fun () ->
      rejects_at "f rewrite | p = x" 4 "expected an expression";
      rejects_at "f rewrite p | using q ← z = x" 8 "expected an expression";
      rejects_at "f rewrite p rewrite = x" 8 "expected an expression";
      rejects_at "f using p ← x | q = x" 12 "a using binding needs a left arrow";
      rejects_at "f using p ← x using q <- = x" 14
        "a using binding needs a pattern and an expression";
      rejects_at "f using p ← x |" 11 "expected an expression");
  it "should attach a where block at a do block's column to the clause"
    (fun () ->
      match declarations "f x = do\n  y ← g x\n  h y\n  where\n  h = k\n" with
      | [ declaration ] -> (
          match clause declaration with
          | {
           rhs = Some { form = Parse.Do ([ _ ], _); _ };
           where_ = Some (Parse.Local_where [ _ ]);
           _;
          } ->
              ()
          | _ -> fail "the where block was not the clause's")
      | _ -> fail "the where block started a declaration");
  it "should retain sequential using bindings before a with expression"
    (fun () ->
      match
        declarations "f x using p ← g x | q <- h p with q\n... | n = n\n"
      with
      | [ parent; child ] ->
          let parent = clause parent in
          let child = clause child in
          equal_int ~expected:2 (List.length parent.using_);
          equal_int ~expected:1 (List.length parent.withs);
          equal_int ~expected:1 (List.length child.with_patterns)
      | _ -> fail "using and with clauses were not split into siblings");
  it "should use the declarations' indentation after inline where instance"
    (fun () ->
      match
        declarations
          "f n = g n\n  where instance\n    key : T n\n    key = x\ng = f\n"
      with
      | [ parent; following ] -> (
          equal_int ~expected:0 (List.length (clause following).withs);
          match (clause parent).where_ with
          | Some
              (Parse.Local_where
                [
                  { decl = Parse.Block (Parse.Instance_block, declarations); _ };
                ]) ->
              equal_int ~expected:2 (List.length declarations)
          | _ -> fail "expected an instance block in the where clause")
      | _ -> fail "where instance consumed a following declaration");
  it "should preserve the pattern, arrow, and expression spans of inline with"
    (fun () ->
      let parsed =
        parse "f v with box x ← fit v in eq | refl <- proof v = x\n"
      in
      let tokens = Parse.tokens parsed in
      let matches index spelling =
        require
          (Lex.matches tokens index spelling)
          ("expected token " ^ spelling)
      in
      match Parse.declarations parsed with
      | [ declaration ] -> (
          match (clause declaration).withs with
          | [
           {
             expression;
             inversion = Some (pattern, arrow);
             binder = Some eq;
             starts_group = false;
             rewrites_after = [];
           };
           {
             expression = proof;
             inversion = Some (refl, ascii);
             binder = None;
             starts_group = false;
             rewrites_after = [];
           };
          ] ->
              matches pattern.first "box";
              matches pattern.last "x";
              matches arrow "←";
              matches expression.first "fit";
              matches expression.last "v";
              matches eq "eq";
              matches refl.first "refl";
              matches ascii "<-";
              matches proof.first "proof";
              matches proof.last "v"
          | _ -> fail "an inline with lost an item")
      | _ -> fail "expected one clause");
  it "should reject malformed inline with items" (fun () ->
      rejects "f x with ← x = x\n" "needs a pattern and an expression";
      rejects "f x with p <- = x\n" "needs a pattern and an expression";
      rejects "f x with g x | p ← h x = x\n"
        "an inline with item cannot follow an ordinary one");
  it "should retain the start of each consecutive with group" (fun () ->
      match
        declarations "f x\n  with y ← g x | z ← h x\n  with v ← h y\n  = v\n"
      with
      | [ declaration ] -> (
          match (clause declaration).withs with
          | [
           { starts_group = false; _ };
           { starts_group = false; _ };
           { starts_group = true; _ };
          ] ->
              ()
          | _ -> fail "expected two groups with three inline items")
      | _ -> fail "expected one clause");
  it "should attach a rewrite to the inline group whose names it uses"
    (fun () ->
      match
        declarations
          "f x with y ← f x | z ← g x rewrite proof y | eq z with w ← h x = w\n"
      with
      | [ declaration ] -> (
          let parsed = clause declaration in
          equal_int ~expected:0 (List.length parsed.rewrites);
          match parsed.withs with
          | [
           { rewrites_after = []; _ };
           { rewrites_after = [ _; _ ]; starts_group = false; _ };
           { rewrites_after = []; starts_group = true; _ };
          ] ->
              ()
          | _ -> fail "the rewrite did not follow the inline group")
      | _ -> fail "expected one clause");
  it "should preserve the position of a lambda binder pattern" (fun () ->
      match declarations "pick = λ offset (x , y) → offset + x\n" with
      | [ declaration ] -> (
          match (clause declaration).rhs with
          | Some { form = Parse.Lambda ([ offset; pair ], _); _ } ->
              assert_eq ~expected:None offset.pattern;
              require
                (match pair.pattern with
                | Some { form = Parse.Paren _; _ } -> true
                | _ -> false)
                "the second binder must retain its parenthesized pattern"
          | _ -> fail "expected a lambda with two binders")
      | _ -> fail "expected one clause");
  it "should retain the name and layout of a clause module" (fun () ->
      let source =
        "f x = helper\n  module Help where\n    helper = x\ng = Help.helper 2\n"
      in
      let file = parse source in
      match Parse.declarations file with
      | [ parent; follower ] -> (
          ignore (clause follower);
          match (clause parent).where_ with
          | Some
              (Parse.Named_where { module_name = Some name; body = [ _ ]; _ })
            ->
              equal_string ~expected:"Help" (Lex.text (Parse.tokens file) name)
          | _ -> fail "expected a named where module with one statement")
      | _ -> fail "expected two clauses");
  it "should keep the tactic of a field" (fun () ->
      (match declarations "@(tactic t) {x} : A\n" with
      | [
       {
         decl =
           Parse.Signature
             { tactic = Some _; erasure = None; visibility = Implicit; _ };
         _;
       };
      ] ->
          ()
      | _ -> fail "expected a hidden signature with a tactic");
      rejects "@(tactic t) f = x\n" "unsupported syntax: a tactic on a clause");
  it "should keep the binders of telescopes and quantifiers" (fun () ->
      match declarations "f : {A : Set} (x y : A) → ∀ {n} m → A\n" with
      | [
       {
         decl =
           Parse.Signature { type_ = { form = Parse.Pi (outer, inner); _ }; _ };
         _;
       };
      ] -> (
          equal_int ~expected:2 (List.length outer);
          match inner.form with
          | Parse.Pi (quantified, _) ->
              equal_int ~expected:2 (List.length quantified)
          | _ -> fail "the quantifier was not parsed")
      | _ -> fail "expected one signature");
  it "should keep the order and visibility of names in a typed group" (fun () ->
      match
        declarations "f : (x {y z} {{w}} v : A) → F x {y} {z} {{w}} v\n"
      with
      | [
       {
         decl =
           Parse.Signature { type_ = { form = Parse.Pi (binders, _); _ }; _ };
         _;
       };
      ] -> (
          match binders with
          | [
           { visibility = Explicit; names = [ _ ]; type_ = Some first; _ };
           { visibility = Implicit; names = [ _; _ ]; type_ = Some second; _ };
           { visibility = Instance; names = [ _ ]; type_ = Some third; _ };
           { visibility = Explicit; names = [ _ ]; type_ = Some fourth; _ };
          ] ->
              require
                (first == second && second == third && third == fourth)
                "groups must share one parsed annotation"
          | _ -> fail "unexpected sequence of binder groups")
      | _ -> fail "expected one dependent function signature");
  it "should retain every pattern in a shared hidden annotation" (fun () ->
      match
        Parse.header (parse "module M {p@(a , b) q@(c , d) : Pair} where\n")
      with
      | Some
          ( _,
            [
              {
                visibility = Implicit;
                names = [ _ ];
                type_ = Some first;
                pattern = Some _;
                _;
              };
              {
                visibility = Implicit;
                names = [ _ ];
                type_ = Some second;
                pattern = Some _;
                _;
              };
            ] ) ->
          require (first == second) "expected one shared annotation"
      | _ -> fail "expected two hidden pattern binders");
  it "should scope a telescope let over the remaining binders" (fun () ->
      match
        declarations
          "f : ∀ (n : Nat) (let m = suc n) (p : T m) → T n\n\
           g : (let A = Nat in A) → Nat\n"
      with
      | [
       {
         decl =
           Parse.Signature
             {
               type_ =
                 {
                   form =
                     Parse.Pi
                       ( [ _ ],
                         {
                           form =
                             Parse.Let ([ _ ], { form = Parse.Pi ([ _ ], _); _ });
                           _;
                         } );
                   _;
                 };
               _;
             };
         _;
       };
       {
         decl =
           Parse.Signature
             {
               type_ =
                 {
                   form =
                     Parse.Arrow
                       ( {
                           form = Parse.Paren { form = Parse.Let ([ _ ], _); _ };
                           _;
                         },
                         _ );
                   _;
                 };
               _;
             };
         _;
       };
      ] ->
          ()
      | _ -> fail "a parenthesized let was parsed in the wrong scope");
  it "should parse nested ordinary lets within a linear node budget" (fun () ->
      let term =
        List.fold_left
          (fun body _ -> "(let A = " ^ body ^ " in A)")
          "Set" (List.init 24 Fun.id)
      in
      let file =
        Parse.parse ~max_nodes:256 (scan ("f : " ^ term ^ " → Set\n"))
      in
      match Parse.declarations file with
      | [
       { decl = Parse.Signature { type_ = { form = Parse.Arrow _; _ }; _ }; _ };
      ] ->
          ()
      | _ -> fail "the nested lets did not form an arrow domain");
  it "should keep dots, absurdity, and aliases in patterns" (fun () ->
      match declarations "f .x () whole@(c y) {z} {w = v} = whole\n" with
      | [ declaration ] -> (
          match (clause declaration).lhs.form with
          | Parse.Raw_app
              [
                _;
                { form = Parse.Dot _; _ };
                { form = Parse.Absurd; _ };
                { form = Parse.As (_, _); _ };
                { form = Parse.Braces _; _ };
                { form = Parse.Braces { form = Parse.Named (_, _); _ }; _ };
              ] ->
              ()
          | _ -> fail "pattern forms were not preserved")
      | _ -> fail "expected one clause");
  it "should keep as in ordinary and let-open arguments" (fun () ->
      let tokens =
        scan "open R _ as\nf as = let open R as using (out) in out\n"
      in
      let arguments (declaration : Parse.declaration) =
        match declaration.decl with
        | Open { arguments; _ } -> List.map (Parse.name_text tokens) arguments
        | _ -> fail "expected an open declaration"
      in
      match Parse.declarations (Parse.parse tokens) with
      | [ outer; f ] -> (
          assert_eq ~expected:[ "_"; "as" ] (arguments outer);
          match (clause f).rhs with
          | Some { form = Let ([ inner ], _); _ } ->
              assert_eq ~expected:[ "as" ] (arguments inner)
          | _ -> fail "expected an open in a let")
      | _ -> fail "expected an open and a clause");
  it "should interpret only a final import pair as an alias" (fun () ->
      let check source expected_args expected_alias =
        let tokens = scan source in
        match Parse.declarations (Parse.parse tokens) with
        | [ { decl = Parse.Import { arguments; alias; _ }; _ } ] ->
            assert_eq ~expected:expected_args
              (List.map (Parse.name_text tokens) arguments);
            assert_eq ~expected:expected_alias
              (Option.map (Lex.text tokens) alias)
        | _ -> fail "expected one import"
      in
      check "open import M as" [ "as" ] None;
      check "open import M as using (out)" [ "as" ] None;
      check "import M as as Y" [ "as" ] (Some "Y");
      check "import M as as Y using (out)" [ "as" ] (Some "Y");
      check "open import M as as _" [ "as" ] None;
      check "open import M as X.Y Z" [ "as"; "X.Y"; "Z" ] None;
      rejects "open import M as (x)" "expected a module alias";
      rejects "open import M as X.Y" "expected a module alias");
  it "should keep the directives of imports" (fun () ->
      match
        declarations
          "open import A.B using (x; module M) hiding (y) renaming (z to w) \
           public\n\
           import C as D\n"
      with
      | [
       { decl = Parse.Import { opened = true; directive; _ }; _ };
       { decl = Parse.Import { opened = false; alias = Some _; _ }; _ };
      ] ->
          equal_int ~expected:2
            (List.length (Option.value directive.using ~default:[]));
          equal_int ~expected:1 (List.length directive.hiding);
          equal_int ~expected:1 (List.length directive.renaming);
          require (Option.is_some directive.public_keyword) "public was dropped"
      | _ -> fail "import directives were not parsed");
  it "should parse records and fixities" (fun () ->
      let file =
        parse
          "infixr 5 _∷_ -- continuation\n\
          \  _++_\n\
           record R (A : Set) : Set where\n\
          \  constructor r\n\
          \  field\n\
          \    a b : A\n\
          \    c : A\n\
           x = record { a = y; b = z }\n"
      in
      match Parse.declarations file with
      | [
       { decl = Parse.Fixity { associativity = Parse.Right; level; names }; _ };
       { decl = Parse.Record { body = Some body; _ }; _ };
       declaration;
      ] -> (
          assert_eq ~expected:5.0 level;
          assert_eq ~expected:[ "_∷_"; "_++_" ]
            (List.map (Lex.text (Parse.tokens file)) names);
          equal_int ~expected:2 (List.length body);
          match (clause declaration).rhs with
          | Some { form = Parse.Record_expr [ _; _ ]; _ } -> ()
          | _ -> fail "record expression was not parsed")
      | _ -> fail "records or fixities were not parsed");
  it "should distinguish lambda binders from clauses" (fun () ->
      match
        declarations "f = λ {x} y → x\ng = λ { (c x) → x ; d → e }\nh = λ ()\n"
      with
      | [ f; g; h ] -> (
          (match (clause f).rhs with
          | Some { form = Parse.Lambda ([ _; _ ], _); _ } -> ()
          | _ -> fail "hidden binder was not a binder");
          (match (clause g).rhs with
          | Some { form = Parse.Ext_lambda (None, [ _; _ ]); _ } -> ()
          | _ -> fail "clause block was not an extended lambda");
          match (clause h).rhs with
          | Some { form = Parse.Absurd_lambda Parse.Explicit; _ } -> ()
          | _ -> fail "absurd lambda was not parsed")
      | _ -> fail "expected three clauses");
  it "should open a module inside a module telescope" (fun () ->
      match
        declarations
          "module T where\n\
           module M (A : Set) (open N A using (x)) (y : x) where\n\
          \  z : x\n\
          \  z = y"
      with
      | [
       {
         decl =
           Parse.Module
             {
               params =
                 [
                   { local = None; _ };
                   {
                     names = [];
                     local =
                       Some
                         (Local_open
                           { decl = Parse.Open { arguments = [ _ ]; _ }; _ });
                     _;
                   };
                   { local = None; _ };
                 ];
               _;
             };
         _;
       };
      ] ->
          ()
      | _ -> fail "the telescope did not keep the open declaration in its place");
  it "should read a let opening in a module telescope like an opening"
    (fun () ->
      (match
         declarations
           "module T where\n\
            module M (A : Set) (let open N A; open O) (y : A) where\n"
       with
      | [
       {
         decl =
           Parse.Module
             {
               params =
                 [
                   { local = None; _ };
                   {
                     local =
                       Some
                         (Local_let
                           ( _,
                             [
                               { decl = Parse.Open _; _ };
                               { decl = Parse.Open _; _ };
                             ] ));
                     _;
                   };
                   { local = None; _ };
                 ];
               _;
             };
         _;
       };
      ] ->
          ()
      | _ -> fail "the let openings were not kept in their place");
      (match
         declarations "module T where\nmodule M (let x : A; x = y) where\n"
       with
      | [
       {
         decl =
           Parse.Module
             { params = [ { local = Some (Local_let (_, [ _; _ ])); _ } ]; _ };
         _;
       };
      ] ->
          ()
      | _ -> fail "the telescope split the let signature from its definition");
      rejects "module T where\nmodule M (let) where\n"
        "expected a let declaration");
  it "should keep interleaved module parameters and local keyword tokens"
    (fun () ->
      let file =
        parse
          "module M (A : Set) (open N.X) (let x = y) (b : T) (open R) (c : U) \
           where"
      in
      let token (binding : Parse.binding) =
        match binding.local with
        | Some (Local_open opened) -> opened.token
        | Some (Local_let (keyword, _)) -> keyword
        | None -> List.hd binding.names
      in
      match Parse.header file with
      | Some (_, params) ->
          assert_eq ~expected:[ 5; 13; 21; 31; 39; 45 ] (List.map token params)
      | None -> fail "missing module header");
  it "should distinguish empty local entries from missing closing parentheses"
    (fun () ->
      rejects_at "module M (open) where" 6 "expected a module name";
      rejects_at "module M (open A) (let) where" 12 "expected a let declaration";
      rejects_at "module M (open A } where" 9 "expected right_paren";
      rejects_at "module M (open A) (let x = y" 18 "expected right_paren");
  it "should keep the parameters of pattern synonyms" (fun () ->
      (match declarations "pattern yes a = true because ofʸ a" with
      | [
       {
         decl =
           Parse.Pattern_synonym
             { parameters = [ (_, Parse.Explicit) ]; body; _ };
         _;
       };
      ] -> (
          match body.form with
          | Parse.Raw_app [ _; _; _; _ ] -> ()
          | _ -> fail "the right side is one expression")
      | _ -> fail "expected one pattern synonym");
      (match declarations "pattern s<s {m} {{n}} p = s≤s {m} {n} p" with
      | [
       {
         decl =
           Parse.Pattern_synonym
             {
               parameters =
                 [
                   (_, Parse.Implicit); (_, Parse.Instance); (_, Parse.Explicit);
                 ];
               _;
             };
         _;
       };
      ] ->
          ()
      | _ -> fail "hidden parameters were not kept");
      match declarations "pattern two = suc (suc zero)" with
      | [ { decl = Parse.Pattern_synonym { parameters = []; _ }; _ } ] -> ()
      | _ -> fail "a synonym without parameters");
  it "should keep the name after a pattern parameter label" (fun () ->
      match declarations "pattern p {x = {- gap -} x} = q" with
      | [ { decl = Parse.Pattern_synonym { parameters; _ }; _ } ] ->
          assert_eq ~expected:[ (11, Parse.Implicit) ] parameters
      | _ -> fail "expected one pattern synonym");
  it "should report the offending token in a hidden pattern parameter"
    (fun () ->
      let missing = "expected the name of a parameter" in
      let renamed = "a pattern synonym parameter cannot be renamed" in
      rejects_at "pattern p {} = q" 5 missing;
      rejects_at "pattern p {x = } = c x" 9 missing;
      rejects_at "pattern p {x =" 8 missing;
      rejects_at "pattern p {x =\ny = q" 9 missing;
      rejects_at "pattern p {x = y} = c y" 9 renamed;
      rejects_at "pattern p {x = {- gap -} y} = q" 11 renamed;
      rejects_at "pattern p {x = x" 10 "expected right_brace";
      rejects_at "pattern p {{x = x}} = q" 8 "expected right_brace");
  it "should keep syntax arguments apart from the notation" (fun () ->
      (match declarations "syntax Σ-syntax A (λ x → B) = Σ[ x ∈ A ] B" with
      | [ { decl = Parse.Syntax { arguments; notation; _ }; _ } ] ->
          (match arguments with
          | [ { syntax_binders = []; _ }; { syntax_binders = [ _ ]; _ } ] -> ()
          | _ -> fail "a hole and a binding were expected");
          (* Every token after the equals sign belongs to the notation. *)
          equal_int ~expected:6 (List.length notation)
      | _ -> fail "expected one syntax declaration");
      (match
         declarations "syntax step x q p = x ≡⟨ p ⟩ q\ny : Set₁\ny = Set"
       with
      | [
       { decl = Parse.Syntax { arguments = [ _; _; _ ]; notation; _ }; _ }; _; _;
      ] ->
          equal_int ~expected:5 (List.length notation)
      | _ -> fail "the notation ran into the next declaration");
      (match declarations "syntax f {A = T} ⦃ λ x → h ⦄ = go[ x ∶ T ] h" with
      | [ { decl = Parse.Syntax { arguments; _ }; _ } ] ->
          let shape (arg : Parse.syntax_argument) =
            ( arg.syntax_visibility,
              Option.is_some arg.syntax_label,
              List.length arg.syntax_binders )
          in
          assert_eq
            ~expected:[ (Parse.Implicit, true, 0); (Parse.Instance, false, 1) ]
            (List.map shape arguments)
      | _ -> fail "expected a named implicit hole and an instance binding");
      rejects "syntax f {{T}} = go[ T ]" "expected the name of a hole";
      rejects "syntax f {A = } = go[ T ]" "expected the name of a hole";
      rejects "syntax f {A = (λ x → h)} = go[ x ] h"
        "expected the name of a hole";
      rejects "syntax f (λ → b) = b" "expected a binder name";
      rejects "syntax f (λ x → (b)) = x b" "expected the name of a hole";
      rejects "syntax f x =" "expected a notation";
      rejects "syntax f 1 = x" "expected an argument of the syntax declaration");
  it "should reject unsupported and malformed syntax" (fun () ->
      rejects "x = do { y }" "unsupported syntax: explicit braces in a do block";
      rejects "x = (y" "expected right_paren";
      rejects "x : Set y : Set" "unexpected token";
      rejects "\xff" "lexical";
      rejects "x = 1." "expected a dotted term";
      rejects "x = )" "expected an expression";
      rejects "postulate\n  (x y) : Set" "expected a declared name");
  it "should parse a do block with just a result expression" (fun () ->
      let parsed = parse "x = do y" in
      let tokens = Parse.tokens parsed in
      match Parse.declarations parsed with
      | [
       {
         decl =
           Parse.Clause
             {
               rhs =
                 Some { form = Parse.Do ([], Do_result result); first; last };
               _;
             };
         _;
       };
      ] ->
          require (Lex.matches tokens first "do") "the block lost its keyword";
          require (Lex.matches tokens last "y") "the block lost its result";
          equal_int ~expected:last result.first
      | _ -> fail "a single expression should form the result of the do block");
  it "should report nesting and node limits as resources" (fun () ->
      let deep = String.make 64 '(' ^ "x" ^ String.make 64 ')' in
      raises ~expected:"Parse.Resource_exhausted"
        ~matches:(function Parse.Resource_exhausted -> true | _ -> false)
        (fun () -> ignore (Parse.parse ~max_depth:16 (scan ("x = " ^ deep))));
      raises ~expected:"Parse.Resource_exhausted"
        ~matches:(function Parse.Resource_exhausted -> true | _ -> false)
        (fun () -> ignore (Parse.parse ~max_nodes:2 (scan "x = a b c d")));
      invalid_argument (fun () ->
          ignore (Parse.parse ~max_depth:(-1) (scan ""))));
  it "should parse the owned fixtures" (fun () ->
      List.iter
        (fun name ->
          let text =
            In_channel.with_open_bin
              ("../../../.x/fixtures/owned/" ^ name)
              In_channel.input_all
          in
          require (declarations text <> []) ("no declarations in " ^ name))
        [
          "identity.agda"; "nat.agda"; "recursive_nat.agda"; "sort_shadow.agda";
        ])

let () =
  describe "parse markup" @@ fun it ->
  it "should keep a multiline html block in one do statement" (fun () ->
      let file =
        Parse.parse
          (Lex.scan
             (Source.of_string
                "{-# OPTIONS --html-syntax #-}\n\
                 module M where\n\
                 f = do\n\
                \  x ← a\n\
                \  return html⟦\n\
                \  <p>\n\
                 {x}\n\
                 </p>\n\
                \  ⟧\n\
                 g = f\n"))
      in
      match Parse.declarations file with
      | [
       {
         decl =
           Parse.Clause
             {
               rhs =
                 Some
                   {
                     form =
                       Parse.Do
                         ( [ Parse.Do_bind _ ],
                           Parse.Do_result
                             {
                               form =
                                 Parse.Raw_app [ _; { form = Parse.Html _; _ } ];
                               _;
                             } );
                     _;
                   };
               _;
             };
         _;
       };
       { decl = Parse.Clause _; _ };
      ] ->
          ()
      | _ -> Test.fail "the html block did not stay in its do statement")
