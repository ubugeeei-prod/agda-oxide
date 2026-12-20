let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "warning triggers" @@ fun it ->
  let refusal pragma source =
    let options =
      match Options.apply Options.default (String.split_on_char ' ' pragma) with
      | Ok (options, _) -> options
      | Error message -> failwith message
    in
    let tokens = Lex.scan (Source.of_string source) in
    Option.map
      (fun (warning, token) -> (Warnings.name warning, Lex.text tokens token))
      (Warning_triggers.refusal options tokens)
  in

  it "should refuse nothing unless warnings are errors" (fun () ->
      assert_eq ~expected:None (refusal "--exact-split" "private\n  x : Set");
      assert_eq ~expected:None
        (refusal "-Werror -Wnoerror" "{-# DISPLAY f x = x #-}"));

  it "should name an undecided warning that the source could raise" (fun () ->
      assert_eq
        ~expected:(Some ("RewritesNothing", "rewrite"))
        (refusal "-W ignore -Werror -WRewritesNothing"
           "module M where\nf : Set\nf rewrite p = Set\n");
      assert_eq
        ~expected:(Some ("PragmaCompileErased", "{-# COMPILE f x = x #-}"))
        (refusal "-W ignore -WPragmaCompileErased -Werror"
           "module M where\n{-# COMPILE f x = x #-}");
      (* A warning that could arise anywhere is named at the first token. *)
      assert_eq
        ~expected:(Some ("UnsupportedIndexedMatch", "module"))
        (refusal "-Werror --cubical-compatible" "module M where\n");
      assert_eq ~expected:None (refusal "-Werror" "module M where\n"));

  it "should find each syntactic mark that can raise a warning" (fun () ->
      let only warning = "-W ignore -W" ^ warning ^ " -Werror" in
      let named warning source expected =
        assert_eq
          ~expected:(Some (warning, expected))
          (refusal (only warning) source)
      in
      named "BuiltinDeclaresIdentifier"
        "{-# BUILTIN SUC s #-}\n{-# BUILTIN TYPE T #-}" "{-# BUILTIN TYPE T #-}";
      assert_eq ~expected:None (refusal "-Werror" "{-# BUILTIN REFL r #-}");
      named "EmptyConstructor" "module M where\ndata _ where\n" "data";
      named "MisplacedAttributes" "module M where\nx : @0 Set\n" "@";
      named "WithClauseProjectionFixityMismatch"
        "module M where\nf : .Set → Set\nf x with x\n" ".";
      (* Trivia between the parentheses still makes an absurd pattern. *)
      named "AbsurdPatternRequiresAbsentRHS" "module M where\nf ( ) = x\n" "(";
      assert_eq ~expected:None
        (refusal
           (only "InlineNoExactSplit")
           "module M where\n{-# INLINE f #-}\n");
      (* A single parenthesis is no mark. *)
      assert_eq ~expected:None
        (refusal (only "AbsurdPatternRequiresAbsentRHS") "module M where\n(");
      (* A pragma without words names nothing. *)
      assert_eq ~expected:None
        (refusal (only "InlineNoExactSplit") "module M where\n{-# #-}\n"));

  it "should name the first token for warnings that could arise anywhere"
    (fun () ->
      List.iter
        (fun warning ->
          assert_eq
            ~expected:(Some (warning, "module"))
            (refusal ("-W ignore -W" ^ warning ^ " -Werror") "module M where\n"))
        [ "ShadowingInTelescope"; "UnknownFixityInMixfixDecl" ];
      (* An indexed match is unsupported only under --cubical-compatible. *)
      assert_eq ~expected:None
        (refusal "-W ignore -WUnsupportedIndexedMatch -Werror"
           "module M where\n");
      assert_eq
        ~expected:(Some ("UnsupportedIndexedMatch", "module"))
        (refusal
           "--cubical-compatible -W ignore -WUnsupportedIndexedMatch -Werror"
           "module M where\n"));

  it "should accept a source without the syntax of a fatal warning" (fun () ->
      assert_eq ~expected:None
        (refusal
           "-Werror -WnoPatternShadowsConstructor -WnoEmptyWhere \
            -WnoUselessPragma"
           "module M where\nx : Set₁\nx = Set\n");
      assert_eq ~expected:None
        (refusal "-Werror -W ignore" "module M where\nprivate\n"));

  it "should follow the options that make a warning possible" (fun () ->
      assert_eq ~expected:true
        (Warning_triggers.decided UnsupportedIndexedMatch);
      assert_eq ~expected:true (Warning_triggers.decided UselessPrivate);
      assert_eq ~expected:false (Warning_triggers.decided RewritesNothing);
      assert_eq ~expected:true (Warning_triggers.decided TerminationIssue))

let () =
  describe "warning trigger marks" @@ fun it ->
  let refusal ?(parsed = false) flag source =
    let options =
      match
        Options.apply Options.default [ "-W"; "ignore"; "-W"; flag; "-Werror" ]
      with
      | Ok (options, _) -> options
      | Error message -> failwith message
    in
    let tokens = Lex.scan (Source.of_string source) in
    let declarations =
      if parsed then Parse.declarations (Parse.parse tokens) else []
    in
    Option.map
      (fun (warning, token) -> (Warnings.name warning, Lex.text tokens token))
      (Warning_triggers.refusal ~declarations options tokens)
  in

  it
    "should keep unresolved attributes and repeated induction directives \
     visible" (fun () ->
      let check flag body =
        refusal ~parsed:true flag ("module M where\n" ^ body)
      in
      let quantity body =
        check "MisplacedAttributes" ("opaque\n  " ^ body ^ "\n")
      in
      assert_eq ~expected:None (quantity "f : {@0 A : Set} → @0 A → Set");
      assert_eq ~expected:None
        (quantity "f = λ {@ω p q : A} (@plenty _ : A) → p");
      assert_eq
        ~expected:(Some ("MisplacedAttributes", "@"))
        (quantity "f (x@_) = x");
      let record directives =
        check "DuplicateRecordDirective"
          ("record R : Set where\n  inductive\n  " ^ directives ^ "\n")
      in
      assert_eq ~expected:None (record "eta-equality");
      List.iter
        (fun name ->
          assert_eq
            ~expected:(Some ("DuplicateRecordDirective", name))
            (record name))
        [ "inductive"; "coinductive" ]);

  it "should recognize nested names in explicit clause patterns" (fun () ->
      let check pattern body =
        refusal ~parsed:true "MisplacedAttributes"
          ("module M where\nf t = go t\n  where\n  go " ^ pattern ^ " = " ^ body
         ^ "\n")
      in
      let nested = "(pi a@(arg i@(info _ m) t) b)" in
      assert_eq ~expected:None (check nested "i");
      let refused = Some ("MisplacedAttributes", "@") in
      assert_eq ~expected:refused (check nested "a@(arg x y)");
      assert_eq ~expected:refused (check "(pi .(arg i@(info _ m) t) b)" "b");
      assert_eq ~expected:refused (check "(pi a@_ b)" "b"));
  it "should mark the name in a named hidden clause pattern" (fun () ->
      let check pattern =
        refusal ~parsed:true "MisplacedAttributes"
          ("module M where\nf {xs = " ^ pattern ^ "} = xs\n")
      in
      assert_eq ~expected:None (check "all@(x ∷ xs)");
      let refused = Some ("MisplacedAttributes", "@") in
      assert_eq ~expected:refused (check "all@_");
      assert_eq ~expected:refused (check ".(all@(x ∷ xs))"));
  it "should recognize a tactic on a hidden function argument" (fun () ->
      let check ty =
        refusal ~parsed:true "MisplacedAttributes"
          ("module M where\nf : " ^ ty ^ " → Nat\n")
      in
      assert_eq ~expected:None (check "{@(tactic (solve x)) n : Nat}");
      let refused = Some ("MisplacedAttributes", "@") in
      assert_eq ~expected:refused (check "(@(tactic solve) n : Nat)");
      assert_eq ~expected:refused (check "{@(tactic solve (x@_)) n : Nat}"));
  it "should mark only the outer at-sign of a typed pattern binder" (fun () ->
      let check binder =
        refusal ~parsed:true "MisplacedAttributes"
          ("module M where\ntake : {" ^ binder ^ " : Box} → Nat\n")
      in
      assert_eq ~expected:None (check "a@(box n) b@(box m)");
      assert_eq
        ~expected:(Some ("MisplacedAttributes", "@"))
        (check "a@(box (b@(box m)))"));
  it "should distinguish a do match from attributes in the action" (fun () ->
      let check pattern action =
        refusal ~parsed:true "MisplacedAttributes"
          ("module M where\nf = do\n  " ^ pattern ^ " ← " ^ action
         ^ "\n    where _ → fallback\n  pure x\n")
      in
      assert_eq ~expected:None (check "x@(box n)" "read");
      let refused = Some ("MisplacedAttributes", "@") in
      assert_eq ~expected:refused (check "x@(box (y@(box n)))" "read");
      assert_eq ~expected:refused (check "x@(box n)" "read (y@_)"));
  it "should recognize explicit pattern names in extended lambdas" (fun () ->
      let check pattern body =
        refusal ~parsed:true "MisplacedAttributes"
          ("module M where\nf = read >>= λ where\n  " ^ pattern ^ " → " ^ body
         ^ "\n  x@(suc n) → x\n")
      in
      assert_eq ~expected:None (check "z@(zero)" "z");
      let refused = Some ("MisplacedAttributes", "@") in
      assert_eq ~expected:refused (check "x@(suc (y@(suc n)))" "x");
      assert_eq ~expected:refused (check "z@(zero)" "z@_"));
  it "should distinguish simple macro definitions from argument clauses"
    (fun () ->
      let check body =
        refusal ~parsed:true "UselessMacro" ("module M where\n" ^ body)
      in
      let signed = "macro\n  f : T\n  f = t\n" in
      let unsigned = "macro\n  g x = t x\n" in
      assert_eq ~expected:None (check "macro g = t\n");
      assert_eq ~expected:None (check signed);
      List.iter
        (fun body ->
          assert_eq ~expected:(Some ("UselessMacro", "macro")) (check body))
        [ unsigned; signed ^ unsigned ]);
  it "should check quantities and named absurd patterns in nested blocks"
    (fun () ->
      let check flag body =
        refusal ~parsed:true flag ("module M where\n" ^ body)
      in
      assert_eq ~expected:None
        (check "MisplacedAttributes" "private variable\n  @0 A : Set\n");
      let method_ body =
        check "MisplacedAttributes"
          ("record R : Set₁ where\n  field A : Set\n  " ^ body ^ "\n")
      in
      assert_eq ~expected:None (method_ "f : (@0 A → A) → A");
      assert_eq
        ~expected:(Some ("MisplacedAttributes", "@"))
        (method_ "f (x@_) = x");
      let flag = "AbsurdPatternRequiresAbsentRHS" in
      let branch rhs =
        check flag ("f : E → B\nf = keep λ { ()" ^ rhs ^ " }\n")
      in
      assert_eq ~expected:None (branch "");
      assert_eq ~expected:(Some (flag, "(")) (branch " → yes");
      let clause = "opaque\n  f : {x : E} → E\n  f {x = ()}" in
      assert_eq ~expected:None (check flag (clause ^ "\n"));
      assert_eq ~expected:(Some (flag, "(")) (check flag (clause ^ " = f\n")));
  it "should distinguish forced arguments from changed projection syntax"
    (fun () ->
      let flag = "WithClauseProjectionFixityMismatch" in
      let check parent child =
        refusal ~parsed:true flag
          ("module M where\nf : A → A\n" ^ parent ^ " with view x\n" ^ child
         ^ " | z = x\n")
      in
      assert_eq ~expected:None (check "f x" "f .zero");
      assert_eq ~expected:None (check "f x" "f {n = n} .(suc x)");
      let mismatch = Some (flag, ".") in
      let nested head =
        refusal ~parsed:true flag
          ("module M where\nf : A → B\nf x .proj with view x\n"
         ^ "f x .proj | yes with other x\n... | y = x\n" ^ head ^ " | no = x\n"
          )
      in
      assert_eq ~expected:None (nested "f x .proj");
      assert_eq ~expected:mismatch (nested "proj (f x)");
      assert_eq ~expected:mismatch (check "f x" "f .zero .proj");
      assert_eq ~expected:mismatch (check "f .proj" "proj f");
      assert_eq ~expected:mismatch (check "proj f" "f .proj"));
  it "should follow a repeated plain head through nested opaque with clauses"
    (fun () ->
      let flag = "WithClauseProjectionFixityMismatch" in
      let check head =
        refusal ~parsed:true flag
          ({|module M where
opaque
  f : A → A
  f x with view x
  f x | yes with other x
  |}
         ^ head ^ {| | yes | y = y
  f x | no = x
g : B
g .proj = a
|})
      in
      assert_eq ~expected:None (check "f x");
      assert_eq ~expected:(Some (flag, ".")) (check "f x .proj"));
  it "should follow a hidden pattern after a base case through nested splits"
    (fun () ->
      let flag = "WithClauseProjectionFixityMismatch" in
      let check head =
        refusal ~parsed:true flag
          ({|module M where
r : R
r .val = zero
f : Nat → {n : Nat} → Nat
f x {n = zero} = zero
f x {n = suc k} with x
f x {n = suc k} | zero = zero
f x {n = suc k} | suc y with k
|}
         ^ head ^ " | suc y | zero = x\n")
      in
      assert_eq ~expected:None (check "f x {n = suc k}");
      let changed = Some (flag, ".") in
      assert_eq ~expected:changed (check "f x {n = suc k} .proj");
      assert_eq ~expected:changed (check "proj (f x {n = suc k})"));
  it "should check split arguments and subsequent with heads independently"
    (fun () ->
      let flag = "WithClauseProjectionFixityMismatch" in
      let check first second =
        refusal ~parsed:true flag
          ({|module M where
r : R
r .val = zero
f : {p : P} → Nat → Nat
f {p} x with p x | view x
|}
         ^ first ^ {| | yes | y = y
f {p} (suc n) with p n | view n
|} ^ second
         ^ " | no | _ = n\n")
      in
      let split = "f (suc n)" and repeated = "f {p} (suc n)" in
      assert_eq ~expected:None (check split repeated);
      let mismatch = Some (flag, ".") in
      assert_eq ~expected:mismatch (check "f {p} .val" repeated);
      assert_eq ~expected:mismatch (check "f (suc n) .val" repeated);
      assert_eq ~expected:mismatch (check split "val (f {p} (suc n))"));
  it "should classify every warning" (fun () ->
      let undecided =
        Warnings.fold
          (fun warning count ->
            if Warning_triggers.decided warning then count else count + 1)
          0
      in
      assert_eq ~expected:true (undecided > 0 && undecided < 157);
      assert_eq ~expected:true (Warning_triggers.decided CoverageNoExactSplit);
      assert_eq ~expected:true (Warning_triggers.decided InlineNoExactSplit);
      assert_eq ~expected:false (Warning_triggers.decided ShadowingInTelescope));

  (* The verdict model in warning_triggers.agda assumes that every warning
     agx leaves undecided is benign: refusing covers only fatal warnings, and
     a kept error warning rejects the module even without --warning=error. *)
  it "should leave only benign warnings undecided" (fun () ->
      let undecided_errors =
        Warnings.fold
          (fun warning names ->
            if Warning_triggers.decided warning || not (Warnings.error warning)
            then names
            else Warnings.name warning :: names)
          []
      in
      assert_eq ~expected:[] undecided_errors;
      (* The warnings that the checker leaves undecided where it raises them,
         through Session.undecided. *)
      assert_eq ~expected:[]
        (List.filter Warnings.error
           [
             PatternShadowsConstructor;
             CoverageNoExactSplit;
             UnreachableClauses;
             InstanceWithExplicitArg;
             WrongInstanceDeclaration;
             FixingRelevance;
             DuplicateFields;
             TooManyFields;
             UserWarning;
             UnsupportedIndexedMatch;
             InlineNoExactSplit;
           ]));

  it "should find each mark in the source" (fun () ->
      assert_eq
        ~expected:(Some ("InvalidConstructorBlock", "data"))
        (refusal "InvalidConstructorBlock" "module M where\ndata _ where\n");
      assert_eq ~expected:None
        (refusal "InvalidConstructorBlock" "module M where\ndata D : Set\n");
      assert_eq
        ~expected:(Some ("MisplacedAttributes", "@"))
        (refusal "MisplacedAttributes" "module M where\nf : @0 Set → Set\n");
      assert_eq
        ~expected:(Some ("WithClauseProjectionFixityMismatch", "."))
        (refusal "WithClauseProjectionFixityMismatch"
           "module M where\nf (.x) rewrite p = x\n");
      (* Only the clauses of a with-function can raise it. *)
      assert_eq ~expected:None
        (refusal "WithClauseProjectionFixityMismatch"
           "module M where\nf (.x) = x\n");
      (* A dot inside a qualified name is not a mark. *)
      assert_eq ~expected:None
        (refusal "WithClauseProjectionFixityMismatch" "module M.N where\n");
      assert_eq
        ~expected:(Some ("AbsurdPatternRequiresAbsentRHS", "("))
        (refusal "AbsurdPatternRequiresAbsentRHS" "module M where\nf ( ) = x\n");
      assert_eq ~expected:None
        (refusal "AbsurdPatternRequiresAbsentRHS" "module M where\nf (x) = x\n");
      assert_eq
        ~expected:
          (Some ("InvalidTerminationCheckPragma", "{-# TERMINATING\n  #-}"))
        (refusal "InvalidTerminationCheckPragma"
           "module M where\n{-# TERMINATING\n  #-}\n"))
