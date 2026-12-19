let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "declaration warnings" @@ fun it ->
  let check ?(options = "") body =
    let source = Source.of_string (options ^ "module M where\n" ^ body) in
    Check.run ~path:"M.agda" source
  in
  (* The names of the warnings that checking the module reports, or its
     error. *)
  let warnings ?(options = "") body =
    match check ~options body with
    | Ok checked ->
        Ok
          (List.map
             (fun (diagnostic : Check.diagnostic) ->
               List.hd (String.split_on_char ' ' diagnostic.message))
             (Check.warnings checked))
    | Error diagnostic -> Error diagnostic.message
  in

  it "should warn once for repeated quantities on a pattern lambda" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      assert_eq ~expected:(Ok [ "[MultipleAttributes]" ])
        (warnings ~options "@0 f : Set → Set\nf = λ @0 @erased @0 { A → A }\n"));
  it "should ignore each quantity on an explicit absurd lambda" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let body = "data E : Set where\nf : E → E\nf = λ @0 @0 ()\n" in
      assert_eq
        ~expected:(Ok [ "[UnsupportedAttribute]"; "[UnsupportedAttribute]" ])
        (warnings ~options body));
  it "should report empty blocks and where blocks" (fun () ->
      assert_eq
        ~expected:
          (Ok
             [
               "[EmptyPostulate]";
               "[EmptyPrivate]";
               "[EmptyMutual]";
               "[EmptyWhere]";
             ])
        (warnings "postulate\nprivate\nmutual\nx : Set₁\nx = Set\n  where\n"));

  it "should report each kind of empty keyword block" (fun () ->
      (* Pinned Agda 2.8.0 also reports UselessOpaque for an empty opaque
         block, which agx leaves undecided. *)
      assert_eq
        ~expected:
          (Ok
             [
               "[EmptyAbstract]";
               "[EmptyInstance]";
               "[EmptyPrimitive]";
               "[EmptyGeneralize]";
               "[EmptyField]";
             ])
        (warnings
           "abstract\n\
            instance\n\
            primitive\n\
            variable\n\
            record R : Set where\n\
           \  field\n");
      (* agx refuses macros, so the empty macro block is read directly. *)
      assert_eq
        ~expected:(Some (Warnings.EmptyMacro, "Empty macro block."))
        (Declaration_warnings.empty_block Macro);
      assert_eq ~expected:None (Declaration_warnings.empty_block Opaque));

  it "should report open statements that private or abstract cannot affect"
    (fun () ->
      let sorted = Result.map (List.sort String.compare) in
      (* Pinned Agda 2.8.0 reports the same two warnings for each module. *)
      assert_eq
        ~expected:(Ok [ "[OpenImportPrivate]"; "[UselessPrivate]" ])
        (sorted
           (warnings
              "module N where\n  postulate A : Set\nprivate\n  open N public\n"));
      assert_eq
        ~expected:
          (Ok
             [
               "[OpenImportAbstract]";
               "[OpenImportAbstract]";
               "[UselessAbstract]";
             ])
        (sorted
           (warnings
              "module N where\n\
              \  postulate A : Set\n\
               abstract\n\
              \  open N\n\
              \  import Agda.Builtin.Nat\n")));

  it "should locate each private open warning at its first public keyword"
    (fun () ->
      let result =
        check
          "module N where\n\
          \  postulate A : Set\n\
           private\n\
          \  open N using () public public\n\
          \  open import Agda.Builtin.Nat using () public\n"
      in
      match result with
      | Error diagnostic -> Test.fail diagnostic.message
      | Ok checked ->
          let positions =
            Check.warnings checked
            |> List.filter_map (fun (diagnostic : Check.diagnostic) ->
                   if
                     String.starts_with ~prefix:"[OpenImportPrivate]"
                       diagnostic.message
                   then
                     Some (diagnostic.line, diagnostic.column, diagnostic.length)
                   else None)
          in
          assert_eq ~expected:[ (5, 19, 6); (6, 41, 6) ] positions);

  it "should look into nested blocks for what they change" (fun () ->
      (* An inner abstract block makes its definitions abstract, but a where
         block still changes under it. *)
      assert_eq ~expected:(Ok [ "[UselessAbstract]" ])
        (warnings "abstract\n  abstract\n    x : Set₁\n    x = Set\n");
      assert_eq ~expected:(Ok [])
        (warnings
           "abstract\n\
           \  abstract\n\
           \    x : Set₁\n\
           \    x = y\n\
           \      where\n\
           \        y : Set₁\n\
           \        y = Set\n");
      (* An instance block around an empty postulate declares nothing. *)
      assert_eq
        ~expected:(Ok [ "[EmptyPostulate]"; "[UselessInstance]" ])
        (warnings "postulate A : Set\ninstance\n  postulate\n"));

  it "should report private, abstract, and instance blocks with no effect"
    (fun () ->
      assert_eq ~expected:(Ok [ "[UselessAbstract]" ])
        (warnings "abstract\n  postulate A : Set\n");
      assert_eq
        ~expected:(Ok [ "[UselessPrivate]"; "[UnknownNamesInFixityDecl]" ])
        (warnings "private\n  infix 4 _+_\n");
      assert_eq ~expected:(Ok [])
        (warnings "private\n  x = Set\nabstract\n  y : Set₁\n  y = Set\n");
      assert_eq ~expected:(Ok [ "[UselessPrivate]" ])
        (warnings "private\n  private\n    x = Set\n");
      let record = "record R : Set where\n  constructor r\n" in
      assert_eq ~expected:(Ok [])
        (warnings (record ^ "instance\n  i = r\n  j : R\n  j = r\n"));
      assert_eq
        ~expected:
          (Error
             "[UselessInstance] Using instance here has no effect. Instance \
              applies only to declarations that introduce new identifiers into \
              the module, like type signatures and axioms.")
        (warnings
           ~options:"{-# OPTIONS -W ignore -WUselessInstance -Werror #-}\n"
           (record ^ "instance\n  instance\n    k : R\n    k = r\n"));
      assert_eq ~expected:(Ok [ "[UselessPrivate]" ])
        (warnings "x : Set₁\nx = y\n  where\n  private\n    y = Set\n");
      (* Pinned Agda gives no warning for a definition without a signature
         in an instance block. *)
      assert_eq ~expected:(Ok [])
        (warnings "record C : Set where\npostulate c : C\ninstance\n  x = c\n"));

  it "should report fixities for names that the block does not declare"
    (fun () ->
      assert_eq ~expected:(Ok [ "[UnknownNamesInFixityDecl]" ])
        (warnings "infixl 5 _+_\n");
      assert_eq ~expected:(Ok [])
        (warnings "infixl 5 _+_\npostulate _+_ : Set → Set → Set\n"));

  it "should check POLARITY pragmas as Agda's fixity pass does" (fun () ->
      (* Each warning and error is pinned Agda 2.8.0's. *)
      let postulate = "postulate F : Set → Set\n" in
      assert_eq ~expected:(Ok [])
        (warnings (postulate ^ "{-# POLARITY F ++ #-}\n"));
      assert_eq ~expected:(Ok [ "[EmptyPolarityPragma]" ])
        (warnings (postulate ^ "{-# POLARITY F #-}\n"));
      assert_eq ~expected:(Ok [ "[UnknownPolarity]" ])
        (warnings (postulate ^ "{-# POLARITY F x #-}\n"));
      assert_eq
        ~expected:
          (Ok
             [
               "[UnknownNamesInPolarityPragmas] The following names are not \
                declared in the same scope as their polarity pragmas (they \
                could for instance be out of scope, imported from another \
                module, or declared in a super module): G, H";
             ])
        (match check "{-# POLARITY H ++ #-}\n{-# POLARITY G - #-}\n" with
        | Ok checked ->
            Ok
              (List.map
                 (fun (diagnostic : Check.diagnostic) -> diagnostic.message)
                 (Check.warnings checked))
        | Error diagnostic -> Error diagnostic.message);
      (* A postulate of an inner module is not declared by the outer block. *)
      assert_eq ~expected:(Ok [ "[UnknownNamesInPolarityPragmas]" ])
        (warnings
           "module N where\n  postulate F : Set → Set\n{-# POLARITY F ++ #-}\n");
      assert_eq ~expected:(Ok [ "[PolarityPragmasButNotPostulates]" ])
        (warnings "F : Set → Set\nF X = X\n{-# POLARITY F ++ #-}\n");
      (* The pass looks into keyword blocks, but not into a postulate. *)
      assert_eq ~expected:(Ok [])
        (warnings
           ("private\n  " ^ postulate ^ "mutual\n  {-# POLARITY F ++ #-}\n"));
      assert_eq
        ~expected:
          (Error
             "A `postulate` block can only contain type signatures, possibly \
              under keywords `instance` and `private`")
        (warnings "postulate\n  F : Set → Set\n  {-# POLARITY F ++ #-}\n");
      assert_eq ~expected:(Error "Multiple polarity pragmas for F")
        (warnings
           (postulate
          ^ "{-# POLARITY F ++ #-}\nprivate\n  {-# POLARITY F - #-}\n"));
      assert_eq ~expected:(Error "a POLARITY pragma needs a name")
        (warnings "{-# POLARITY #-}\n");
      assert_eq ~expected:(Ok [ "[TooManyPolarities]" ])
        (warnings (postulate ^ "{-# POLARITY F ++ - #-}\n"));
      (* A postulate of a parameterised module takes the parameters first. *)
      assert_eq ~expected:(Ok [])
        (warnings
           "module N (A : Set) where\n\
           \  postulate G : Set → Set\n\
           \  {-# POLARITY G ++ #-}\n"));

  it "should read syntax declarations and the blocks of module parameters"
    (fun () ->
      assert_eq ~expected:(Ok [ "[UnknownNamesInFixityDecl]" ])
        (warnings "postulate f : Set → Set\nsyntax f x = x !\ninfix 3 g\n");
      (* A let block in the type of a module alias's parameter is a block of
         its own. *)
      assert_eq ~expected:(Ok [ "[UnknownNamesInFixityDecl]" ])
        (warnings
           "module N (A : Set₁) where\n\
           \  B = A\n\
            module O (C : let infix 3 q\n\
           \                  z = Set₁ in z) = N C\n"));

  it "should read the let blocks inside each kind of expression" (fun () ->
      (* Pinned Agda 2.8.0 reports the unknown fixity in each module. *)
      let nat = "open import Agda.Builtin.Nat renaming (Nat to ℕ)\n" in
      let block = "let infix 3 q; z = ℕ in z" in
      List.iter
        (fun body ->
          assert_eq ~expected:(Ok [ "[UnknownNamesInFixityDecl]" ])
            (warnings (nat ^ body)))
        [
          "x : Set\nx = " ^ block ^ "\n";
          "f : (" ^ block ^ ") → ℕ\nf n = n\n";
          "f : ℕ → ℕ\nf = λ (x : " ^ block ^ ") → x\n";
          "f : ℕ → ℕ\nf n with (let infix 3 q; z = n in z)\n... | k = k\n";
          "module N (A : " ^ block ^ ") where\n";
          "record R (A : " ^ block ^ ") : Set where\n";
          "record R : Set where\n\
          \  field a : ℕ\n\
           f : R → R\n\
           f r = record (let infix 3 q; z = r in z) { a = 1 }\n";
        ]);

  it "should know which declarations a private block makes private" (fun () ->
      (* As pinned Agda 2.8.0 decides. *)
      assert_eq ~expected:(Ok []) (warnings "private\n  module N where\n");
      assert_eq ~expected:(Ok []) (warnings "private\n  data D : Set where\n");
      assert_eq ~expected:(Ok [])
        (warnings
           {|
f : Set₁
f = Set
  where
  module _ (X : Set) where
    private
      Y : Set
      Y = X
|});
      assert_eq ~expected:(Ok [ "[UselessPrivate]" ])
        (warnings "data D : Set\nprivate\n  data D where\n");
      assert_eq
        ~expected:(Ok [ "[EmptyPostulate]"; "[UselessPrivate]" ])
        (warnings "private\n  postulate\n");
      assert_eq ~expected:(Ok [ "[UselessAbstract]" ])
        (warnings "abstract\n  abstract\n    data D : Set where\n");
      let options = "{-# OPTIONS -Werror #-}\n" in
      List.iter
        (fun body -> assert_eq ~expected:(Ok []) (warnings ~options body))
        [
          "data D : Set where\n  instance c : D\n";
          "data D (T : Set) : Set where\n  instance c : D T\n";
          "data D (T : Set) : Set where\n  instance c : {x : T} → D T\n";
          "module N (T : Set) where\n  data D : Set where\n    instance c : D\n";
        ];
      let explicit =
        "data D (T : Set) : Set where\n  instance c : {x : T} → T → D T\n"
      in
      assert_eq ~expected:(Ok [ "[InstanceWithExplicitArg]" ])
        (warnings explicit);
      assert_eq ~expected:true (Result.is_error (warnings ~options explicit));
      let record = "record R : Set where\n  instance constructor mk\n" in
      assert_eq ~expected:(Ok []) (warnings ~options record);
      let field =
        "record S (A : Set) : Set where\n\
        \  instance constructor wrap\n\
        \  field f : A\n"
      in
      assert_eq ~expected:(Ok [ "[InstanceWithExplicitArg]" ]) (warnings field);
      assert_eq ~expected:true (Result.is_error (warnings ~options field)));

  it "should check record module instances under the module telescope"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source body =
        "data B : Set where\n\
        \  yes : B\n\
         record R (A : Set) : Set where\n\
        \  field value : A\n\
        \  instance\n\
        \    " ^ body
      in
      List.iter
        (fun body ->
          assert_eq ~expected:(Ok []) (warnings ~options (source body)))
        [
          "c : B\n    c = yes\n";
          "c : {x : A} → B\n    c = yes\n";
          "c : R A\n    c .value = value\n";
        ];
      let reject body warning =
        assert_eq ~expected:(Ok [ warning ]) (warnings (source body));
        assert_eq ~expected:true
          (Result.is_error (warnings ~options (source body)))
      in
      reject "c : A → B\n    c _ = yes\n" "[InstanceWithExplicitArg]";
      reject "c : A\n    c = value\n" "[WrongInstanceDeclaration]";
      reject "c : Set\n    c = B\n" "[WrongInstanceDeclaration]";
      let opaque body = "opaque\n      " ^ body in
      assert_eq ~expected:(Ok [])
        (warnings ~options (source (opaque "c : B\n      c = yes\n")));
      reject (opaque "c : A → B\n      c _ = yes\n") "[InstanceWithExplicitArg]";
      reject (opaque "c : A\n      c = value\n") "[WrongInstanceDeclaration]";
      assert_eq ~expected:true
        (Result.is_error (warnings ~options (source "c : B\n    c = value\n"))));
  it "should report hidden generalizable variables" (fun () ->
      assert_eq ~expected:(Ok [ "[HiddenGeneralize]" ])
        (warnings "variable\n  {A} : Set\n"));

  it "should show only the warnings that the final options enable" (fun () ->
      assert_eq ~expected:(Ok [])
        (warnings ~options:"{-# OPTIONS -WnoEmptyPostulate #-}\n" "postulate\n");
      assert_eq ~expected:(Error "[EmptyPostulate] Empty postulate block.")
        (warnings
           ~options:"{-# OPTIONS -W ignore -WEmptyPostulate -Werror #-}\n"
           "postulate\n"));

  it "should reject modules as the warning rejection model" (fun () ->
      (* [rejects-under-error] and [rejects-without-error] in warnings.agda.
         Pinned Agda 2.8.0 rejects the first and the last two modules and
         accepts the other two. *)
      let body = "postulate\nprivate\n" in
      assert_eq ~expected:(Error "[EmptyPostulate] Empty postulate block.")
        (warnings
           ~options:"{-# OPTIONS -W ignore -WEmptyPostulate -Werror #-}\n" body);
      assert_eq ~expected:(Ok [ "[EmptyPostulate]" ])
        (warnings ~options:"{-# OPTIONS -W ignore -WEmptyPostulate #-}\n" body);
      assert_eq ~expected:(Ok [])
        (warnings ~options:"{-# OPTIONS -W ignore -Werror #-}\n" body);
      (* MissingDefinitions is an error warning in either mode. *)
      let missing = "postulate\n  A : Set\nx : A\n" in
      assert_eq ~expected:(Error "missing definition of x")
        (warnings ~options:"{-# OPTIONS -W ignore -Werror #-}\n" missing);
      assert_eq ~expected:(Error "missing definition of x")
        (warnings ~options:"{-# OPTIONS -W ignore #-}\n" missing));

  it "should report a clause without a signature before an earlier type error"
    (fun () ->
      (* Pinned Agda 2.8.0 reports [MissingTypeSignature] while it scope
         checks the module, before the coverage of [p]. *)
      let data = "data N : Set where\n  z : N\n  s : N → N\n" in
      assert_eq ~expected:(Error "missing type signature for h")
        (warnings (data ^ "p : N → N\np z = z\nh (s n) = n\n"));
      assert_eq ~expected:(Error "missing type signature for k")
        (warnings
           (data
          ^ "p : N → N\np z = z\n  where\n  j : N\n  j = z\n  k (s n) = n\n")));

  it "should give a clause to a signature that its left-hand side names"
    (fun () ->
      (* An infix clause, a separated signature, a definition without
         patterns and a let function are all accepted by Agda. *)
      assert_eq ~expected:(Ok [])
        (warnings
           "data N : Set where\n\
           \  z : N\n\
           \  s : N → N\n\
            _+_ : N → N → N\n\
            d : N → N\n\
            z + m = m\n\
            s n + m = s (n + m)\n\
            d n = n + n\n\
            two = s (s z)\n\
            f : N\n\
            f = let t x = x + x in t two\n"))

let () =
  describe "declaration warnings that stop a check" @@ fun it ->
  (* The error of a module where only [flag] is enabled and made fatal, or
     [None] when the check succeeds. *)
  let fatal flag body =
    let options = "{-# OPTIONS -W ignore -W" ^ flag ^ " -Werror #-}\n" in
    match
      Check.run ~path:"M.agda"
        (Source.of_string (options ^ "module M where\n" ^ body))
    with
    | Ok _ -> None
    | Error diagnostic ->
        Some (List.hd (String.split_on_char ' ' diagnostic.message))
  in
  let stops flag body =
    assert_eq ~expected:(Some ("[" ^ flag ^ "]")) (fatal flag body)
  in
  let passes flag body =
    match fatal flag body with
    | Some message when message = "[" ^ flag ^ "]" ->
        Test.fail ("unexpected " ^ flag)
    | _ -> ()
  in

  it "should report every kind of empty block" (fun () ->
      List.iter
        (fun (flag, keyword) ->
          stops flag (keyword ^ "\n");
          passes flag (keyword ^ "\n  x : Set\n"))
        [
          ("EmptyAbstract", "abstract");
          ("EmptyInstance", "instance");
          ("EmptyPrimitive", "primitive");
          ("EmptyGeneralize", "variable");
          ("EmptyField", "field");
          ("EmptyMacro", "macro");
        ];
      passes "EmptyAbstract" "opaque\n");

  it "should decide abstract and instance blocks through nested blocks"
    (fun () ->
      passes "UselessAbstract"
        "abstract\n  x : Set₁\n  x = y\n    where\n      y = Set\n";
      stops "UselessAbstract" "abstract\n  abstract\n    postulate A : Set\n";
      passes "UselessAbstract" "abstract\n  unquoteDecl x = y\n";
      stops "UselessAbstract"
        "abstract\n  abstract\n    x : Set₁\n    x = Set\n";
      passes "UselessInstance" "instance\n  postulate i : Set\n";
      passes "UselessInstance" "instance\n  mutual\n    j : Set₁\n    j = Set\n");

  it "should report open and import in private and abstract blocks" (fun () ->
      stops "OpenImportPrivate"
        "private\n  open import Agda.Builtin.Bool public\n";
      passes "OpenImportPrivate" "private\n  open import Agda.Builtin.Bool\n";
      stops "OpenImportAbstract" "abstract\n  open import Agda.Builtin.Bool\n";
      stops "OpenImportAbstract" "module N where\nabstract\n  open N\n";
      passes "OpenImportAbstract" "open import Agda.Builtin.Bool\n");

  it "should report definitions that an opaque block does not affect" (fun () ->
      stops "NotAffectedByOpaque" "opaque\n  primitive primLevelZero : Set\n";
      stops "NotAffectedByOpaque" "opaque\n  record R : Set where\n";
      passes "UselessOpaque" "opaque\n  mutual\n    f : Set₁\n    f = Set\n");

  it "should refuse an irrelevant constructor under --warning=error" (fun () ->
      match fatal "FixingRelevance" "data D : Set where\n  .c : D\n" with
      | Some "unsupported:" -> ()
      | other -> Test.fail (Option.value other ~default:"accepted"));

  it "should read pragmas that declare the name they bind" (fun () ->
      (* The fixity is for a name that the builtin declares. *)
      passes "UnknownNamesInFixityDecl"
        "infix 4 Lvl\n{-# BUILTIN\tLEVELUNIV\r\n  Lvl #-}\n")
