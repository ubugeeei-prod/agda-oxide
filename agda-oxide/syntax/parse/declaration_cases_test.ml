let require, equal_int = Test.(require, equal_int)
let assert_eq, fail = Test.(assert_eq, fail)

let scan, parse, declarations, rejects, rejects_at, clause =
  Parse_support_test.(scan, parse, declarations, rejects, rejects_at, clause)

let register it =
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
  it "should distinguish an interleaved constructor block from ordinary data"
    (fun () ->
      (match
         declarations "interleaved mutual\n  data\n  _ where\n    c : D"
       with
      | [
       { decl = Parse.Block (Interleaved, [ { token; decl = Data data } ]); _ };
      ] -> (
          assert_eq ~expected:5 token;
          assert_eq ~expected:8 data.name;
          match data.constructors with
          | Some [ { token = 13; decl = Signature _ } ] -> ()
          | _ -> fail "expected a single constructor signature")
      | _ -> fail "expected an interleaved data declaration");
      rejects_at "data _ where\n  c : D" 2 "expected a name";
      rejects_at "interleaved {- gap -} private" 4 "expected mutual";
      rejects_at "interleaved mutual\n  data _ nope" 9 "expected where");
  it "should respect layout when extending open with import or module"
    (fun () ->
      (match
         declarations
           "module Root where\n\
           \  open\n\
           \    import M\n\
           \  open module N = M\n\
           \  open N"
       with
      | [
       { token = 7; decl = Parse.Import { opened = true; _ } };
       { token = 15; decl = Module_alias { opened = true; _ } };
       { token = 26; decl = Open _ };
      ] ->
          ()
      | _ -> fail "expected three declarations starting at open");
      rejects_at "module Root where\n  open\n  import M" 10
        "expected a module name";
      rejects_at "open {- gap -} module N where\n" 8
        "expected a module application");
  it "should keep record patterns and unsupported keywords at their own tokens"
    (fun () ->
      (match declarations "record {- gap -} { a = x } = z" with
      | [
       {
         token = 0;
         decl = Parse.Clause { lhs = { form = Record_expr [ _ ]; _ }; _ };
       };
      ] ->
          ()
      | _ -> fail "expected a record pattern on the left of a clause");
      rejects_at "record\n{ a = x } = z" 2 "expected an expression";
      rejects_at "module T where\n  private\n    using" 10
        "unsupported syntax: declaration using");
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
      rejects_at "module M (open A) (let x = y" 18 "expected right_paren")
