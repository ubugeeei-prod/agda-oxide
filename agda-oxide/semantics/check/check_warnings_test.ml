let describe, require, same, fail = Test.(describe, require, same, fail)

let patterns_and_imports () =
  describe "check warnings" @@ fun it ->
  (* The names of the warnings that checking a module reports, or its error.
     [modules] are importable sources. *)
  let warnings ?(options = "") ?(modules = []) body =
    let load name =
      match List.assoc_opt name modules with
      | Some text ->
          Check.Loaded (name ^ ".agda", Source.of_string text, Check.No_library)
      | None -> Check.Missing
    in
    let source = Source.of_string (options ^ "module M where\n" ^ body) in
    match Check.run ~path:"M.agda" ~load source with
    | Ok checked ->
        Ok
          (List.map
             (fun (diagnostic : Check.diagnostic) ->
               List.hd (String.split_on_char ' ' diagnostic.message))
             (Check.warnings checked))
    | Error diagnostic -> Error diagnostic.message
  in
  let bool = "open import Agda.Builtin.Bool\n" in

  it "should report a pattern variable named as a hidden constructor" (fun () ->
      let data = "module A where\n  data B : Set where\n    x y : B\n" in
      Test.assert_eq ~expected:(Ok [ "[PatternShadowsConstructor]" ])
        (warnings (data ^ "f : A.B → A.B\nf x = x\n"));
      Test.assert_eq ~expected:(Ok [])
        (warnings (data ^ "open A\nf : B → B\nf x = x\nf y = x\n"));
      Test.assert_eq ~expected:(Ok [])
        (warnings (data ^ "f : A.B → A.B\nf z = z\n"));
      (* Agda types [x] by the clause's own patterns, where [T b] is stuck.
         Only the first clause's split makes it [A.B] in agx's case tree, so
         a fatal warning is left undecided, and none is shown. *)
      let stuck =
        bool ^ data
        ^ "T : Bool → Set\n\
           T true = A.B\n\
           T false = Bool\n\
           f : (b : Bool) → T b → Bool\n\
           f false y = y\n\
           f b x = b\n"
      in
      Test.assert_eq ~expected:(Ok []) (warnings stuck);
      let only =
        "{-# OPTIONS -W ignore -WPatternShadowsConstructor -W error #-}\n"
      in
      Test.assert_eq
        ~expected:
          (Error
             "unsupported: --warning=error, as agx does not decide the warning \
              PatternShadowsConstructor here")
        (warnings ~options:only stuck);
      (* Agda checks the variables after an absurd pattern too. *)
      Test.assert_eq
        ~expected:
          (Error
             "unsupported: --warning=error, as agx does not decide the warning \
              PatternShadowsConstructor here")
        (warnings ~options:only
           (data ^ "data E : Set where\nf : E → A.B → A.B\nf () x\n"));
      Test.assert_eq ~expected:(Ok [])
        (warnings ~options:only
           (data ^ "data E : Set where\nf : A.B → E → A.B\nf z ()\n")));
  it "should report clauses that are not exact under --exact-split" (fun () ->
      let same =
        bool
        ^ "same : Bool → Bool → Bool\n\
           same true true = true\n\
           same false false = true\n\
           same _ _ = false\n"
      in
      let exact =
        bool ^ "not : Bool → Bool\nnot true = false\nnot false = true\n"
      in
      let options = "{-# OPTIONS --exact-split #-}\n" in
      Test.assert_eq ~expected:(Ok [ "[CoverageNoExactSplit]" ])
        (warnings ~options same);
      Test.assert_eq ~expected:(Ok []) (warnings ~options exact);
      Test.assert_eq ~expected:(Ok []) (warnings same));

  it "should locate pattern and directive warnings on the relevant syntax"
    (fun () ->
      let check body =
        warnings ~options:"{-# OPTIONS --erasure -Werror #-}\n" body
      in
      Test.assert_eq ~expected:(Ok [])
        (check
           "open import Agda.Builtin.Nat public using (Nat) hiding (module \
            Nat) renaming (zero to Z; suc to S)\n\
            pattern one = S Z\n\
            data E : Set where\n\
            eliminate : ∀ {@0 x} → (P : Nat → Set) → E → P x\n\
            eliminate P ()\n");
      require
        (Result.is_error
           (check "data E : Set where\nbad : E → Set\nbad () = E\n"))
        "an absurd pattern had a right-hand side";
      let nested =
        "data E : Set where\n\
         data R : Set where wrap : E → R\n\
         f : R → Set\n\
         f (wrap ())"
      in
      Test.assert_eq ~expected:(Ok []) (check (nested ^ "\n"));
      require
        (Result.is_error (check (nested ^ " = E\n")))
        "a nested absurd pattern had a right-hand side";
      require
        (Result.is_error (check "record R : Set where\n  pattern\n  pattern\n"))
        "duplicate record pattern directives were ignored");

  it "should check level variables and nested signatures under fatal warnings"
    (fun () ->
      let check body =
        warnings ~options:"{-# OPTIONS --erasure -Werror #-}\n" body
      in
      Test.assert_eq ~expected:(Ok [])
        (check
           "open import Agda.Primitive using (Level) renaming (Set to Type)\n\
            private variable\n\
           \  ℓ : Level\n\
           \  A : Type ℓ\n\
            module N where\n\
           \  open import Agda.Builtin.Bool public using (Bool)\n\
           \  record R : Set where\n\
           \    no-eta-equality\n\
           \    field b : Bool\n\
           \  ident : {@0 B : Set} → B → B\n\
           \  ident x = x\n");
      require
        (Result.is_error (check "variable A : _\n"))
        "an unknown sort was generalized under fatal warnings";
      require
        (Result.is_error (check "variable F : _ → _\n"))
        "a function between unknown sorts was generalized");

  it "should distinguish checked quantities and repeated record directives"
    (fun () ->
      let check body =
        warnings ~options:"{-# OPTIONS --erasure --without-K -Werror #-}\n" body
      in
      let header = "record R (@0 A : Set) : Set where\n" in
      let field = "  field @0 value : A\n" in
      let record directives = header ^ directives ^ field in
      Test.assert_eq ~expected:(Ok [])
        (check (record "  constructor make\n  no-eta-equality\n"));
      let duplicate directives =
        Test.assert_eq
          ~expected:
            (Error
               "unsupported: --warning=error, as agx does not decide the \
                warning DuplicateRecordDirective")
          (check (record directives))
      in
      duplicate "  constructor make\n  constructor build\n";
      duplicate "  eta-equality\n  no-eta-equality\n";
      require
        (Result.is_error (check (record "" ^ "@0 bad x = x\n")))
        "a misplaced attribute on a clause was accepted");

  it "should check typed quantities and record exports under fatal warnings"
    (fun () ->
      let check = warnings ~options:"{-# OPTIONS --erasure -Werror #-}\n" in
      Test.assert_eq ~expected:(Ok [])
        (check "@0 Id : Set₁\nId = (@0 x : Set) → Set\n");
      Test.assert_eq ~expected:(Ok [])
        (check
           "data A : Set where\n\
            Box : Set₁ → Set₁\n\
            Box X = X\n\
            t : Box ((@0 x : Set) → Set)\n\
            t _ = A\n");
      Test.assert_eq ~expected:(Ok [])
        (check "record R : Set₂ where\n  field t : (@0 Set → Set) → Set₁\n");
      Test.assert_eq ~expected:(Ok [])
        (check
           "record R : Set₁ where\n\
           \  field c : Set → Set\n\
           \  open import Agda.Builtin.Bool public using (Bool)\n");
      require
        (Result.is_error (check "@0 x : Set₁\nx = Set\ny : Set₁\ny = x\n"))
        "a runtime definition used an erased type");

  it "should distinguish an ellipsis from dotted with-patterns" (fun () ->
      let check body =
        warnings ~options:"{-# OPTIONS -Werror #-}\n"
          ("open import Agda.Builtin.Bool using (Bool; true; false)\n"
         ^ "f : Bool → Bool\nf x with x\n" ^ body)
      in
      List.iter
        (fun dots ->
          Test.assert_eq ~expected:(Ok [])
            (check (dots ^ " | true = false\n" ^ dots ^ " | false = true\n")))
        [ "..."; "…" ];
      Test.assert_eq
        ~expected:
          (Error "this dot pattern is true, but the position is forced to be w")
        (check "... | .true = false\n... | false = true\n"));

  it "should check open directives in anonymous modules and where blocks"
    (fun () ->
      let check body = warnings ~options:"{-# OPTIONS -Werror #-}\n" body in
      let public name =
        "module _ where\n  open import Agda.Builtin.Bool public using (" ^ name
        ^ ")\n"
      in
      Test.assert_eq ~expected:(Ok []) (check (public "Bool"));
      require
        (Result.is_error (check (public "Missing")))
        "accepted a missing export";
      let local target =
        {|data B : Set where
record R : Set where
  field left right : B
f : R → B
f r = |}
        ^ target ^ " where\n  open R r public renaming (left to " ^ target
        ^ ")\n"
      in
      Test.assert_eq ~expected:(Ok []) (check (local "answer"));
      Test.assert_eq
        ~expected:
          (Error
             "[ClashesViaRenaming] Name clashes introduced by `renaming': right")
        (check (local "right")));

  it "should check retained exports for opens in record modules" (fun () ->
      let check body =
        warnings ~options:"{-# OPTIONS --safe -Werror #-}\n" body
      in
      let record =
        {|open import Agda.Builtin.Bool using (Bool)
record R : Set where
  field left right : Bool
record S : Set where
  field r : R
  open R r public |}
      in
      let select directive = record ^ directive ^ "\n" in
      let ok = select "renaming (left to from)" in
      Test.assert_eq ~expected:(Ok []) (check ok);
      Test.assert_eq ~expected:(Ok [])
        (check (select "hiding (right) renaming (left to right)"));
      let clash = select "renaming (left to right)" in
      Test.assert_eq ~expected:(Ok [ "[ClashesViaRenaming]" ]) (warnings clash);
      Test.assert_eq
        ~expected:
          (Error
             "[ClashesViaRenaming] Name clashes introduced by `renaming': right")
        (check clash);
      Test.assert_eq
        ~expected:
          (Error
             "[ClashesViaRenaming] Name clashes introduced by `renaming': zero")
        (check
           (ok
          ^ "  open import Agda.Builtin.Nat public renaming (suc to zero)\n"));
      Test.assert_eq
        ~expected:
          (Error
             "unsupported: --warning=error, as agx does not decide the warning \
              ClashesViaRenaming")
        (check
           (ok
          ^ "module U where\n\
            \  module A where\n\
            \    f : Bool → Bool\n\
            \    f x = x\n\
             open U renaming (module A to B)\n")));

  it "should check each public selection independently under -Werror" (fun () ->
      let check body = warnings ~options:"{-# OPTIONS -Werror #-}\n" body in
      let select =
        "open import Agda.Builtin.Bool public using (Bool) renaming (true to \
         yes)\n"
      in
      Test.assert_eq ~expected:(Ok []) (check select);
      let repeated =
        "open import Agda.Builtin.Bool public using (Bool) public\n"
      in
      Test.assert_eq ~expected:(Ok []) (check repeated);
      Test.assert_eq
        ~expected:
          (Error
             "unsupported: --warning=error, as agx does not decide the warning \
              UselessPublic")
        (check (repeated ^ "import Agda.Builtin.Nat public\n"));
      Test.assert_eq ~expected:(Ok [])
        (check
           "private module Hidden where\n\
           \  open import Agda.Builtin.Bool public using (Bool)\n\
            postulate b : Hidden.Bool\n");
      Test.assert_eq ~expected:(Ok [])
        (check "import Agda.Builtin.Bool as B\npostulate x : B.Bool\n");
      Test.assert_eq ~expected:(Ok [])
        (check
           "open import Agda.Builtin.Bool as B using (Bool)\n\
            postulate x : B.Bool\n");
      Test.assert_eq ~expected:(Ok [])
        (check
           "open import Agda.Builtin.Bool public using () renaming (true to yes)\n");
      Test.assert_eq ~expected:(Ok [])
        (check
           "import Agda.Builtin.Bool\n\
            open Agda.Builtin.Bool public using (Bool)\n");
      Test.assert_eq
        ~expected:(Error "ambiguous imports from the directive for Bool")
        (check
           "open import Agda.Builtin.Bool public using (Bool) renaming (true \
            to Bool)\n");
      Test.assert_eq
        ~expected:
          (Error "[DuplicateUsing] Duplicates in `using` directive: Bool")
        (check "open import Agda.Builtin.Bool public using (Bool; Bool)\n");
      Test.assert_eq
        ~expected:
          (Error
             "[ModuleDoesntExport] The module doesn't export the following: \
              nonexistent")
        (check "open import Agda.Builtin.Bool public using (nonexistent)\n");
      let refused warning body =
        Test.assert_eq
          ~expected:
            (Error
               ("unsupported: --warning=error, as agx does not decide the \
                 warning " ^ warning))
          (check (select ^ body))
      in
      refused "UselessPublic" "import Agda.Builtin.Nat public\n";
      refused "UselessPublic"
        "private module Hidden where\n  import Agda.Builtin.Nat public\n";
      let clash = "open import Agda.Builtin.Nat renaming (suc to zero)\n" in
      Test.assert_eq
        ~expected:
          (Error
             "[ClashesViaRenaming] Name clashes introduced by `renaming': zero")
        (check (select ^ clash));
      Test.assert_eq ~expected:(Ok [ "[ClashesViaRenaming]" ]) (warnings clash);
      List.iter
        (fun body -> Test.assert_eq ~expected:(Ok []) (check body))
        [
          "open import Agda.Builtin.Bool renaming (true to yes)\n";
          "open import Agda.Builtin.Bool renaming (true to false; false to true)\n";
          "open import Agda.Builtin.Bool hiding (false) renaming (true to false)\n";
          "import Agda.Builtin.Bool\n\
           module B = Agda.Builtin.Bool renaming (true to yes)\n";
        ];
      Test.assert_eq
        ~expected:
          (Error
             "[ClashesViaRenaming] Module clashes introduced by `renaming': Y")
        (check
           "module N where\n\
           \  data X : Set where\n\
           \    x : X\n\
           \  module Y where\n\
           \    postulate y : Set\n\
            open N renaming (X to Y)\n");
      refused "AbsurdPatternRequiresAbsentRHS"
        "data E : Set where\nf : E → E\nf () = f\n");

  it "should report repeated and ignored names in import directives" (fun () ->
      Test.assert_eq ~expected:(Ok [ "[DuplicateUsing]" ])
        (warnings "open import Agda.Builtin.Bool using (true; true)\n");
      Test.assert_eq ~expected:(Ok [])
        (warnings "open import Agda.Builtin.Bool using (true; false)\n");
      Test.assert_eq ~expected:(Ok [ "[UselessHiding]" ])
        (warnings "open import Agda.Builtin.Bool using (true) hiding (false)\n");
      Test.assert_eq ~expected:(Ok [])
        (warnings "open import Agda.Builtin.Bool hiding (false)\n"));

  it "should report the warning of an imported module" (fun () ->
      let modules =
        [
          ("Old", "module Old where\n{-# WARNING_ON_IMPORT \"Old is old\" #-}\n");
          ("New", "module New where\n");
        ]
      in
      Test.assert_eq ~expected:(Ok [ "[UserWarning]" ])
        (warnings ~modules "import Old\n");
      Test.assert_eq ~expected:(Ok []) (warnings ~modules "import New\n");
      Test.assert_eq ~expected:(Ok [])
        (warnings ~modules ~options:"{-# OPTIONS -WnoUserWarning #-}\n"
           "import Old\n"))

let check ?(options = "") body =
  match
    Check.run ~path:"M.agda"
      (Source.of_string (options ^ "module M where\n" ^ body))
  with
  | Ok checked ->
      Ok
        (List.map
           (fun (diagnostic : Check.diagnostic) ->
             List.hd (String.split_on_char ' ' diagnostic.message))
           (Check.warnings checked))
  | Error diagnostic -> Error diagnostic.message

let opaque_blocks () =
  describe "check opaque warnings" @@ fun it ->
  let warnings body = check body in
  it "should report opaque blocks that affect nothing" (fun () ->
      Test.assert_eq
        ~expected:(Ok [ "[NotAffectedByOpaque]"; "[UselessOpaque]" ])
        (warnings "opaque\n  data D : Set where\n    c : D\n");
      Test.assert_eq ~expected:(Ok [])
        (warnings
           "opaque\n\
           \  f : Set₁\n\
           \  f = Set\n\
           \    where\n\
           \      data E : Set where\n"));
  it "should report transparent names in unfolding clauses" (fun () ->
      let defined = "g : Set₁\ng = Set\nopaque\n  f : Set₁\n  f = Set\n" in
      Test.assert_eq ~expected:(Ok [ "[UnfoldTransparentName]" ])
        (warnings (defined ^ "opaque\n  unfolding g\n  h : Set₁\n  h = g\n"));
      Test.assert_eq ~expected:(Ok [])
        (warnings (defined ^ "opaque\n  unfolding f\n  h : Set₁\n  h = f\n"));
      (* Pinned Agda resolves a constructor and a sort name, which belong to
         no opaque block. *)
      Test.assert_eq
        ~expected:(Ok [ "[UnfoldTransparentName]"; "[UnfoldTransparentName]" ])
        (warnings
           "data D : Set where\n\
           \  c : D\n\
            opaque\n\
           \  unfolding c Set\n\
           \  h : Set₁\n\
           \  h = Set\n"));
  (* Agda's [unambiguousConOrDef] only warns about the names it cannot use,
     so the block is still checked. *)
  it "should warn about unfolding names that are no unambiguous definitions"
    (fun () ->
      Test.assert_eq ~expected:(Ok [ "[NotInScope]" ])
        (warnings "opaque\n  unfolding missing\n  h : Set₁\n  h = Set\n");
      Test.assert_eq ~expected:(Ok [ "[UnfoldingWrongName]" ])
        (warnings
           "module P (A : Set) where\n\
           \  opaque\n\
           \    unfolding A\n\
           \    h : Set₁\n\
           \    h = Set\n");
      Test.assert_eq
        ~expected:(Ok [ "[UnfoldingWrongName]"; "[UnfoldingWrongName]" ])
        (warnings
           "data D : Set where\n\
           \  c : D\n\
            data E : Set where\n\
           \  c : E\n\
            pattern again = c\n\
            opaque\n\
           \  unfolding c again\n\
           \  h : Set₁\n\
           \  h = Set\n");
      Test.assert_eq ~expected:(Error "only opaque definitions can be unfolded")
        (warnings
           "postulate A : Set\n\
            variable x : A\n\
            opaque\n\
           \  unfolding x\n\
           \  h : Set₁\n\
           \  h = Set\n"))

let record_fields () =
  describe "check record field warnings" @@ fun it ->
  let check body =
    match
      Check.run ~path:"M.agda"
        (Source.of_string
           ("{-# OPTIONS -Werror #-}\n\
             module M where\n\
             postulate\n\
            \  A : Set\n\
            \  z : A\n\
             record R : Set where\n\
            \  field a b : A\n" ^ body))
    with
    | Ok _ -> None
    | Error diagnostic -> Some diagnostic.message
  in
  it "should stop at the record field warnings under -Werror" (fun () ->
      Test.assert_eq
        ~expected:
          (Some "[TooManyFields] The record type R does not have the field c")
        (check "r : R\nr = record { a = z ; b = z ; c = z }\n");
      Test.assert_eq
        ~expected:(Some "[DuplicateFields] Duplicate field a in record")
        (check "r : R → R\nr x = record x { a = z ; a = z }\n");
      Test.assert_eq ~expected:None
        (check "r : R\nr = record { a = z ; b = z }\n"))

let ignored_expressions () =
  describe "check ignored expression warnings" @@ fun it ->
  let warnings body =
    match
      Check.run ~path:"M.agda"
        (Source.of_string
           ("module M where\n\
             data ⊥ : Set where\n\
             record R : Set₁ where\n\
            \  field a : Set\n" ^ body))
    with
    | Ok checked ->
        Ok
          (List.map
             (fun (diagnostic : Check.diagnostic) -> diagnostic.message)
             (Check.warnings checked))
    | Error diagnostic -> Error diagnostic.message
  in
  it "should warn about what Agda scope checks and then ignores" (fun () ->
      Test.assert_eq
        ~expected:
          (Ok
             [
               "[AbsurdPatternRequiresAbsentRHS] The right-hand side must be \
                omitted if there is an absurd pattern, () or {}, in the \
                left-hand side.";
             ])
        (warnings "f : ⊥ → Set\nf () = Set\n");
      Test.assert_eq
        ~expected:
          (Ok
             [
               "[DuplicateFields] Duplicate field a in record";
               "[TooManyFields] The record type R does not have the fields c, b";
             ])
        (warnings "r : R\nr = record { a = ⊥ ; c = Set ; b = ⊥ ; a = Set }\n");
      Test.assert_eq ~expected:(Error "not in scope: nope")
        (warnings "r : R\nr = record { a = ⊥ ; b = nope }\n"))

let pragmas () =
  describe "check pragma warnings" @@ fun it ->
  let fatal flag = "{-# OPTIONS -W ignore -W" ^ flag ^ " -Werror #-}\n" in
  let defined = "postulate A : Set\nf : Set₁\nf = Set\n" in
  it "should report INLINE pragmas for unknown names and non-functions"
    (fun () ->
      Test.assert_eq ~expected:(Ok [ "[NotInScope]" ])
        (check "{-# INLINE g #-}\n");
      Test.assert_eq ~expected:(Ok [ "[UselessPragma]" ])
        (check (defined ^ "{-# NOINLINE A #-}\n"));
      Test.assert_eq ~expected:(Ok []) (check (defined ^ "{-# INLINE f #-}\n")));
  it "should report an unknown head of a display form" (fun () ->
      Test.assert_eq ~expected:(Ok [ "[NotInScope]" ])
        (check "{-# DISPLAY plus a b = a #-}\n");
      Test.assert_eq ~expected:(Ok [])
        (check (defined ^ "{-# DISPLAY f = f #-}\n"));
      (* The rest of a display form is not checked. *)
      match
        check
          ~options:(fatal "InvalidDisplayForm")
          (defined ^ "{-# DISPLAY f = f #-}\n")
      with
      | Error message ->
          require
            (String.starts_with ~prefix:"unsupported: --warning=error" message)
            message
      | Ok _ -> fail "accepted an unchecked display form");
  it "should diagnose INLINE on a datatype constructor" (fun () ->
      let source = "data D : Set where\n  c : D\n{-# INLINE c #-}\n" in
      Test.assert_eq ~expected:(Ok [ "[UselessPragma]" ]) (check source);
      Test.assert_eq
        ~expected:
          (Error
             "[UselessPragma] INLINE directive only works on functions or \
              constructors of records that allow copattern matching")
        (check ~options:(fatal "UselessPragma") source));
  it "should refuse pragmas whose names agx does not resolve as Agda" (fun () ->
      List.iter
        (fun pragma ->
          match check ~options:(fatal "UselessPragma") (defined ^ pragma) with
          | Error message ->
              require
                (String.starts_with ~prefix:"unsupported: --warning=error"
                   message)
                message
          | Ok _ -> fail ("accepted " ^ pragma))
        [
          "{-# STATIC f #-}\n";
          "{-# INLINE M.f #-}\n";
          "{-# DISPLAY (f) = f #-}\n";
          "{-# OVERLAPPABLE f #-}\n";
        ];
      Test.assert_eq ~expected:(Ok []) (check (defined ^ "{-# STATIC f #-}\n")));
  it "should accept a resolved ETA pragma when useless pragmas are fatal"
    (fun () ->
      Test.assert_eq ~expected:(Ok [])
        (check ~options:(fatal "UselessPragma")
           "record S : Set where\n  coinductive\n  field s : S\n{-# ETA S #-}\n"))

let instance_binders () =
  describe "check instance binder warnings" @@ fun it ->
  let postulates = "postulate\n  A : Set\n  B : Set\n" in
  it "should report instance binders that instance search never uses" (fun () ->
      Test.assert_eq ~expected:(Ok [ "[InstanceArgWithExplicitArg]" ])
        (check (postulates ^ "postulate f : ⦃ x : A → B ⦄ → A\n"));
      Test.assert_eq ~expected:(Ok [ "[InstanceNoOutputTypeName]" ])
        (check (postulates ^ "postulate g : ⦃ x : Set ⦄ → A\n"));
      (* An unnamed instance argument is a function type that Agda does not
         check. *)
      Test.assert_eq ~expected:(Ok [])
        (check (postulates ^ "postulate g : ⦃ Set ⦄ → A\n"));
      Test.assert_eq ~expected:(Ok [])
        (check
           (postulates ^ "postulate h : ⦃ x : A ⦄ {{ y : {z : A} → B }} → A\n")));
  it "should check module instance parameters at their elaborated domain"
    (fun () ->
      let module_ ?(options = "") domain =
        check ~options
          (postulates ^ "module N ⦃ d : " ^ domain
         ^ " ⦄ where\n  id : A → A\n  id x = x\n")
      in
      let options = "{-# OPTIONS -Werror #-}\n" in
      Test.assert_eq ~expected:(Ok []) (module_ ~options "A");
      Test.assert_eq ~expected:(Ok []) (module_ ~options "{X : Set} → A");
      Test.assert_eq ~expected:(Ok [ "[InstanceArgWithExplicitArg]" ])
        (module_ "{X : Set} → A → A");
      Test.assert_eq ~expected:(Ok [ "[InstanceNoOutputTypeName]" ])
        (module_ "Set");
      List.iter
        (fun domain ->
          require
            (Result.is_error (module_ ~options domain))
            "a fatal instance warning was lost")
        [ "Set"; "A → B"; "{X : Set} → A → A" ]);
  it "should check datatype and record instance parameters at their domains"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      List.iter
        (fun kind ->
          let header domain =
            postulates ^ kind ^ " D ⦃ d : " ^ domain ^ " ⦄ : Set where\n"
          in
          Test.assert_eq ~expected:(Ok []) (check ~options (header "A"));
          Test.assert_eq ~expected:(Ok [])
            (check ~options (header "{X : Set} → A"));
          Test.assert_eq ~expected:(Ok [ "[InstanceArgWithExplicitArg]" ])
            (check (header "A → A"));
          Test.assert_eq ~expected:(Ok [ "[InstanceNoOutputTypeName]" ])
            (check (header "Set"));
          require
            (Result.is_error (check ~options (header "A → A")))
            "accepted explicit instance field")
        [ "data"; "record" ]);
  it "should refuse an unchecked lambda instance binder" (fun () ->
      match
        check
          ~options:
            "{-# OPTIONS -W ignore -WInstanceArgWithExplicitArg -Werror #-}\n"
          (postulates ^ "k : A → A\nk = λ {{x : A}} → x\n")
      with
      | Error message ->
          require
            (String.starts_with ~prefix:"unsupported: --warning=error" message)
            message
      | Ok _ -> fail "accepted an unchecked instance binder")

let run () =
  patterns_and_imports ();
  opaque_blocks ();
  record_fields ();
  ignored_expressions ();
  pragmas ();
  instance_binders ()
