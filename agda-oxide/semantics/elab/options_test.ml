let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "options" @@ fun it ->
  (* Apply each pragma in order, as the words of one OPTIONS pragma each. *)
  let parse pragmas =
    List.fold_left
      (fun options pragma ->
        Result.bind options (fun options ->
            Options.apply options (String.split_on_char ' ' pragma)
            |> Result.map fst))
      (Ok Options.default) pragmas
  in
  let options pragmas =
    match parse pragmas with
    | Ok options -> options
    | Error message -> failwith message
  in
  let error pragmas =
    match parse pragmas with Ok _ -> None | Error message -> Some message
  in
  let unsafe pragmas = Options.unsafe (options pragmas) in
  let unsupported pragmas = Options.unsupported (options pragmas) in
  let import current imported =
    Options.incompatible_import ~current:(options current)
      ~imported:(options imported) "M"
  in

  it "should distinguish a default erased match setting from an explicit one"
    (fun () ->
      let settings pragmas =
        let o = options pragmas in
        (Options.erasure o, Options.erased_matches o)
      in
      assert_eq ~expected:(false, false) (settings []);
      assert_eq ~expected:(false, false) (settings [ "--with-K" ]);
      assert_eq ~expected:(true, true) (settings [ "--erasure" ]);
      assert_eq ~expected:(true, true) (settings [ "--erased-matches" ]);
      assert_eq ~expected:(true, false)
        (settings [ "--erasure --no-erased-matches" ]));
  it "should keep the library option defaults and honor explicit overrides"
    (fun () ->
      let settings flags =
        let o = options flags in
        Options.(auto_inline o, infer_absurd_clauses o, hidden_argument_puns o)
      in
      let defaults = (false, true, false) in
      assert_eq ~expected:defaults (settings []);
      let enable =
        "--auto-inline --no-infer-absurd-clauses --hidden-argument-puns"
      in
      assert_eq ~expected:(true, false, true) (settings [ enable ]);
      assert_eq ~expected:defaults
        (settings
           [
             enable;
             "--no-auto-inline --infer-absurd-clauses --no-hidden-argument-puns";
           ]));
  it "should preserve the smallest valid search and termination depths"
    (fun () ->
      let check flag minimum get =
        let option n = flag ^ "=" ^ string_of_int n in
        assert_eq ~expected:minimum (get (options [ option minimum ]));
        assert_eq ~expected:None (unsupported [ option minimum ]);
        assert_eq ~expected:(Some flag) (unsupported [ option (minimum - 1) ])
      in
      check "--instance-search-depth" 0 Options.instance_search_depth;
      check "--inversion-max-depth" 0 Options.inversion_max_depth;
      check "--termination-depth" 1 Options.termination_depth);
  it "should use the nearest verbosity setting and replace only the same key"
    (fun () ->
      let check flags =
        let settings = options flags in
        assert_eq ~expected:true (Options.has_verbosity settings);
        assert_eq ~expected:None (Options.unsupported settings);
        let emits = Options.verbose settings in
        assert_eq ~expected:true (emits "tc.foo" 1);
        assert_eq ~expected:false (emits "tc.foo" 2);
        assert_eq ~expected:false (emits "tc:foo.bar" 2);
        assert_eq ~expected:true (emits "tc.foobar" 2);
        assert_eq ~expected:true (emits ".tc::other." 2);
        assert_eq ~expected:false (emits "tc" 3);
        assert_eq ~expected:true (emits "other" 1)
      in
      check [ "-v tc.foo:1 -v tc:2" ];
      check [ "--verbose=tc:2"; "-vtc.foo.4"; "--verbose tc::foo:1:" ]);
  it "should distinguish explicit verbosity from the default threshold"
    (fun () ->
      assert_eq ~expected:false (Options.has_verbosity Options.default);
      assert_eq ~expected:true (Options.verbose Options.default "" 1);
      assert_eq ~expected:false (Options.verbose Options.default "tc" 2);
      let settings = options [ "-v allTactics:100 -v0" ] in
      assert_eq ~expected:true (Options.has_verbosity settings);
      let emits = Options.verbose settings in
      assert_eq ~expected:true (emits "allTactics.child" 100);
      assert_eq ~expected:false (emits "allTactics" 101);
      assert_eq ~expected:false (emits "allTacticsOther" 1);
      assert_eq ~expected:true (emits "tc" 0);
      assert_eq ~expected:false (emits "tc" 1);
      let signed = options [ "-v3 -v trace:-1 -v detail:(0x4)" ] in
      assert_eq ~expected:false (Options.verbose signed "trace" 0);
      assert_eq ~expected:true (Options.verbose signed "detail" 4);
      assert_eq ~expected:true (Options.verbose signed "other" 3));
  it "should reject malformed verbosity levels before later overrides"
    (fun () ->
      List.iter
        (fun word ->
          assert_eq
            ~expected:
              (Some "argument to verbose should be on the form x.y.z:N or N")
            (error [ word ^ " -v0" ]))
        [
          "--verbose=";
          "-v .:";
          "-vtc:";
          "-v tc:x";
          "-v tc:+3";
          "-v tc:1_0";
          "-v tc:0b10";
          "-v=3";
        ]);
  it "should bound retained settings without truncating matching components"
    (fun () ->
      let keys = List.init 64 (fun n -> "-vk" ^ string_of_int n ^ ":2") in
      assert_eq ~expected:None (unsupported (keys @ [ "-vk0:1" ]));
      assert_eq ~expected:(Some "--verbose") (unsupported (keys @ [ "-v0" ]));
      let key = String.make 1022 'x' in
      let settings = options [ "-v" ^ key ^ ":2" ] in
      assert_eq ~expected:None (Options.unsupported settings);
      let suffix = String.make 4096 'y' in
      assert_eq ~expected:true (Options.verbose settings (key ^ "." ^ suffix) 2);
      assert_eq ~expected:false (Options.verbose settings (key ^ suffix) 2);
      assert_eq ~expected:(Some "--verbose")
        (unsupported [ "-v" ^ key ^ "x:2" ]));
  it "should reject options that Agda does not recognize" (fun () ->
      assert_eq ~expected:(Some "Unrecognized option: --foo")
        (error [ "--foo" ]);
      assert_eq ~expected:(Some "Unrecognized option: --without")
        (error [ "--without" ]);
      assert_eq ~expected:(Some "Unrecognized option: --no-safe")
        (error [ "--no-safe" ]);
      assert_eq ~expected:(Some "Unrecognized option: -x") (error [ "-x" ]);
      assert_eq ~expected:(Some "Bad option in pragma: foo") (error [ "foo" ]);
      assert_eq ~expected:(Some "Bad option in pragma: -") (error [ "-" ]);
      (* [--] ends the options, as in Agda's [getOpt]. *)
      assert_eq ~expected:None (error [ "--" ]);
      assert_eq ~expected:(Some "Bad option in pragma: --safe")
        (error [ "-- --safe" ]);
      assert_eq
        ~expected:(Some "Option error: option `-W' requires an argument FLAG")
        (error [ "-W" ]);
      assert_eq
        ~expected:(Some "Option error: option `-v' requires an argument N")
        (error [ "-v" ]);
      assert_eq
        ~expected:(Some "Option error: option `--no-flat-split' is ambiguous")
        (error [ "--no-flat-split" ]);
      assert_eq ~expected:(Some "Option --no-coverage-check has been removed")
        (error [ "--no-coverage-check" ]);
      assert_eq
        ~expected:
          (Some "Option error: option `--safe' doesn't allow an argument")
        (error [ "--safe=x" ]);
      assert_eq
        ~expected:
          (Some "Option error: option `--warning' requires an argument FLAG")
        (error [ "--warning" ]);
      assert_eq
        ~expected:
          (Some "Cluster counting has not been enabled in this build of Agda.")
        (error [ "--count-clusters" ]));

  it "should report what --safe forbids with Agda's message" (fun () ->
      assert_eq ~expected:None (unsafe [ "--safe --without-K" ]);
      assert_eq ~expected:None (unsafe [ "--sized-types" ]);
      assert_eq
        ~expected:
          (Some
             "[SafeFlagPragma] The --safe mode does not allow OPTIONS pragma \
              --sized-types")
        (unsafe [ "--safe --sized-types" ]);
      assert_eq
        ~expected:
          (Some
             "[SafeFlagPragma] The --safe mode does not allow OPTIONS pragmas \
              --cubical-compatible and --with-K")
        (unsafe [ "--safe --cubical-compatible --with-K" ]);
      (* --with-K before --cubical-compatible is not overridden by it. *)
      assert_eq ~expected:true
        (Option.is_some (unsafe [ "--safe --with-K --cubical-compatible" ]));
      assert_eq ~expected:None (unsafe [ "--safe --without-K --with-K" ]);
      assert_eq ~expected:None (unsafe [ "--safe --cubical-compatible" ]);
      (* Large indices are unsafe with forced-argument recursion, which is on
         by default. *)
      assert_eq
        ~expected:
          (Some
             "[SafeFlagPragma] The --safe mode does not allow OPTIONS pragmas \
              --large-indices and --forced-argument-recursion")
        (unsafe [ "--safe --large-indices" ]);
      assert_eq ~expected:None
        (unsafe [ "--safe --large-indices --no-forced-argument-recursion" ]);
      assert_eq ~expected:None
        (unsafe [ "--safe --no-termination-check --termination-check" ]);
      assert_eq
        ~expected:
          (Some
             "[SafeFlagPragma] The --safe mode does not allow OPTIONS pragmas \
              --no-positivity-check --type-in-type")
        (unsafe [ "--safe --type-in-type --no-positivity-check" ]);
      (* A later pragma decides with what the earlier ones set. *)
      assert_eq ~expected:true
        (Option.is_some (unsafe [ "--sized-types"; "--safe" ])));

  it "should report renamed options and -W problems as warnings" (fun () ->
      let warnings pragma =
        match
          Options.apply Options.default (String.split_on_char ' ' pragma)
        with
        | Ok (_, warnings) ->
            List.map (fun (warning, _) -> Warnings.name warning) warnings
        | Error message -> failwith message
      in
      assert_eq ~expected:[] (warnings "-WnoUserWarning --exact-split");
      assert_eq
        ~expected:[ "WarningProblem"; "WarningProblem"; "OptionRenamed" ]
        (warnings "-WnoFoo -WnoTerminationIssue --overlapping-instances"));

  it "should make warnings follow the options that govern them" (fun () ->
      let mode pragmas = Options.warning_mode (options pragmas) in
      let enabled pragmas warning = Warnings.enabled (mode pragmas) warning in
      assert_eq ~expected:false (enabled [] CoverageNoExactSplit);
      assert_eq ~expected:true
        (enabled [ "--exact-split" ] CoverageNoExactSplit);
      assert_eq ~expected:false
        (enabled
           [ "--exact-split -WnoCoverageNoExactSplit" ]
           CoverageNoExactSplit);
      assert_eq ~expected:true
        (enabled
           [ "-WnoCoverageNoExactSplit --exact-split" ]
           CoverageNoExactSplit);
      assert_eq ~expected:false
        (enabled
           [ "--no-termination-check -WTerminationIssue" ]
           TerminationIssue);
      assert_eq ~expected:true (enabled [ "-W ignore" ] TerminationIssue);
      assert_eq ~expected:false
        (enabled [ "--allow-unsolved-metas" ] UnsolvedMetaVariables));

  it "should name the first setting that agx does not implement" (fun () ->
      assert_eq ~expected:None (unsupported []);
      assert_eq ~expected:None
        (unsupported
           [
             "--safe --cubical-compatible --no-sized-types --no-guardedness";
             "--exact-split --no-exact-split --postfix-projections";
             "--warning=noUserWarning -WnoUnreachableClauses --show-implicit";
             "--termination-check --no-cumulativity --sized-types --guardedness";
           ]);
      assert_eq ~expected:(Some "--type-in-type")
        (unsupported [ "--type-in-type" ]);
      assert_eq ~expected:None (unsupported [ "--no-import-sorts" ]);
      assert_eq ~expected:(Some "--no-load-primitives")
        (unsupported [ "--no-load-primitives" ]);
      assert_eq ~expected:None
        (unsupported [ "--experimental-lossy-unification" ]);
      assert_eq ~expected:None (unsupported [ "--cubical" ]);
      assert_eq ~expected:None (unsupported [ "--erased-cubical --two-level" ]);
      assert_eq ~expected:None (unsupported [ "--two-level" ]);
      (* Pinned Agda 2.8.0 accepts each of these; their effects are not
         implemented. *)
      assert_eq ~expected:(Some "--confluence-check")
        (unsupported [ "--confluence-check" ]);
      assert_eq ~expected:(Some "--local-confluence-check")
        (unsupported [ "--local-confluence-check" ]);
      assert_eq ~expected:None
        (unsupported
           [
             "--local-confluence-check --confluence-check --no-confluence-check";
           ]);
      assert_eq ~expected:(Some "--no-syntactic-equality")
        (unsupported [ "--no-syntactic-equality" ]);
      assert_eq ~expected:(Some "--syntactic-equality")
        (unsupported [ "--syntactic-equality" ]);
      assert_eq ~expected:(Some "--syntactic-equality=3")
        (unsupported [ "--syntactic-equality=3" ]);
      assert_eq ~expected:(Some "--profile") (unsupported [ "--profile=all" ]);
      (* Options that imply another are named by what they imply. *)
      assert_eq ~expected:(Some "--erase-record-parameters")
        (unsupported [ "--erase-record-parameters" ]);
      assert_eq ~expected:(Some "--cohesion") (unsupported [ "--flat-split" ]);
      assert_eq ~expected:None
        (unsupported
           [ "--no-require-unique-meta-solutions --lossy-unification" ]);
      assert_eq ~expected:None (unsupported [ "--instance-search-depth 10" ]);
      assert_eq ~expected:None (unsupported [ "--termination-depth=2" ]);
      assert_eq ~expected:(Some "--termination-depth")
        (unsupported [ "--termination-depth=0" ]);
      assert_eq ~expected:None (unsupported [ "--no-qualified-instances" ]);
      assert_eq ~expected:(Some "--instance-search-depth")
        (unsupported [ "--instance-search-depth=deep" ]);
      assert_eq ~expected:None (unsupported [ "-Werror" ]);
      (* Erasure is implemented, also when --with-K turns it on after
         --cubical-compatible, and so are erased matches. *)
      assert_eq ~expected:None (unsupported [ "--erasure" ]);
      assert_eq ~expected:None (unsupported [ "--cubical-compatible --with-K" ]);
      assert_eq ~expected:None (unsupported [ "--erasure --erased-matches" ]);
      assert_eq ~expected:true (Options.erasure (options [ "--erasure" ]));
      assert_eq ~expected:false
        (Options.erased_matches (options [ "--erasure --without-K" ]));
      assert_eq ~expected:None (unsupported [ "--with-K --without-K" ]);
      assert_eq ~expected:true (Options.projection_like Options.default);
      assert_eq ~expected:false
        (Options.projection_like (options [ "--no-projection-like" ])));

  it "should start from Agda's default for every pragma flag" (fun () ->
      (* Pinned Agda 2.8.0's defaults. Spelling the default changes nothing;
         the other spelling is refused unless agx implements its effect. A
         lane that implements an option moves it to [honoured]. *)
      let honoured =
        [
          ("show-implicit", false);
          ("allow-unsolved-metas", false);
          ("show-irrelevant", false);
          ("show-identity-substitutions", false);
          ("sized-types", false);
          ("guardedness", false);
          ("auto-inline", false);
          ("level-universe", false);
          ("require-unique-meta-solutions", true);
          ("lossy-unification", false);
          ("prop", false);
          ("universe-polymorphism", true);
          ("import-sorts", true);
          ("postfix-projections", true);
          ("irrelevant-projections", false);
          ("hidden-argument-puns", false);
          ("keep-pattern-variables", true);
          ("infer-absurd-clauses", true);
          ("backtracking-instance-search", false);
          ("qualified-instances", true);
          ("main", true);
          ("caching", true);
          ("print-pattern-synonyms", true);
          ("projection-like", true);
          ("rewriting", false);
          ("two-level", false);
          ("cumulativity", false);
          ("omega-in-omega", false);
        ]
      and refused =
        [
          ("forced-argument-recursion", true);
          ("unicode", true);
          ("allow-incomplete-matches", false);
          ("positivity-check", true);
          ("termination-check", true);
          ("type-in-type", false);
          ("cohesion", false);
          ("polarity", false);
          ("injective-type-constructors", false);
          ("experimental-irrelevance", false);
          ("copatterns", true);
          ("pattern-matching", true);
          ("eta-equality", true);
          ("forcing", true);
          ("guarded", false);
          ("double-check", false);
          ("fast-reduce", true);
          ("call-by-name", false);
          ("load-primitives", true);
          ("allow-exec", false);
          ("save-metas", false);
          ("keep-covering-clauses", false);
          ("large-indices", false);
          ("experimental-lazy-instances", false);
        ]
      in
      let spell name value = (if value then "--" else "--no-") ^ name in
      let differing =
        List.concat_map
          (fun (expected, flags) ->
            List.concat_map
              (fun (name, default) ->
                let other = spell name (not default) in
                [
                  (spell name default, None);
                  (other, if expected then Some other else None);
                ]
                |> List.filter (fun (word, wanted) ->
                       unsupported [ word ] <> wanted)
                |> List.map fst)
              flags)
          [ (false, honoured); (true, refused) ]
      in
      assert_eq ~show:(String.concat " ") ~expected:[] differing;
      assert_eq ~expected:500 (Options.instance_search_depth Options.default);
      assert_eq ~expected:0
        (Options.instance_search_depth
           (options [ "--instance-search-depth=0" ]));
      assert_eq ~expected:12
        (Options.instance_search_depth
           (options [ "--instance-search-depth=12" ]));
      assert_eq ~expected:50 (Options.inversion_max_depth Options.default);
      assert_eq ~expected:10
        (Options.inversion_max_depth (options [ "--inversion-max-depth=10" ]));
      assert_eq ~expected:(Some "--inversion-max-depth")
        (Options.unsupported (options [ "--inversion-max-depth=-1" ]));
      assert_eq ~expected:1 (Options.termination_depth Options.default);
      assert_eq ~expected:3
        (Options.termination_depth (options [ "--termination-depth=3" ]));
      (* Options that imply others, as Agda's accessors report them. *)
      let cubical = options [ "--cubical" ] in
      assert_eq ~expected:(true, true, true)
        ( Options.cubical_compatible cubical,
          Options.without_k cubical,
          Options.two_level cubical );
      assert_eq ~expected:true
        (Options.backtracking_instance_search
           (options [ "--overlapping-instances" ]));
      assert_eq ~expected:false
        (Options.import_sorts (options [ "--no-load-primitives" ]));
      assert_eq ~expected:true
        (Warnings.enabled (Options.warning_mode Options.default) CoverageIssue);
      assert_eq ~expected:false
        (Warnings.enabled
           (Options.warning_mode (options [ "--allow-incomplete-matches" ]))
           CoverageIssue);
      assert_eq ~expected:false (Options.safe Options.default);
      assert_eq ~expected:false (Options.without_k Options.default);
      assert_eq ~expected:false (Options.cubical_compatible Options.default);
      let d = Options.default in
      assert_eq
        ~expected:(false, false, false, true, true, true, true, false, false)
        Options.
          ( guardedness d,
            level_universe d,
            prop d,
            universe_polymorphism d,
            import_sorts d,
            postfix_projections d,
            qualified_instances d,
            backtracking_instance_search d,
            two_level d ));

  it "should decide imports with Agda's infective and coinfective options"
    (fun () ->
      assert_eq ~expected:None (import [ "--safe" ] [ "--safe --without-K" ]);
      assert_eq
        ~expected:
          (Some
             "[CoInfectiveImport] Importing module M not using the --safe flag \
              from a module which does.")
        (import [ "--safe" ] []);
      assert_eq ~expected:None (import [] [ "--safe" ]);
      assert_eq
        ~expected:
          (Some
             "[CoInfectiveImport] Importing module M not using the --without-K \
              flag from a module which does.")
        (import [ "--without-K" ] []);
      assert_eq
        ~expected:
          (Some
             "[CoInfectiveImport] Importing module M not using the \
              --cubical-compatible flag from a module which does.")
        (import [ "--cubical-compatible" ] [ "--without-K" ]);
      (* With K on both sides and without --safe, --cubical-compatible does
         not spread. *)
      assert_eq
        ~expected:
          (Some
             "[CoInfectiveImport] Importing module M not using the --without-K \
              flag from a module which does.")
        (import [ "--cubical-compatible" ] []);
      assert_eq ~expected:None (import [ "--cubical-compatible --with-K" ] []);
      assert_eq
        ~expected:
          (Some
             "[InfectiveImport] Importing module M using the --sized-types \
              flag from a module which does not.")
        (import [] [ "--sized-types" ]);
      assert_eq ~expected:None (import [ "--guardedness" ] [ "--guardedness" ]);
      (* Pinned Agda 2.8.0 refuses both imports. *)
      assert_eq
        ~expected:
          (Some
             "[CoInfectiveImport] Importing module M not using the \
              --no-universe-polymorphism flag from a module which does.")
        (import [ "--no-universe-polymorphism" ] []);
      assert_eq
        ~expected:
          (Some
             "[CoInfectiveImport] Importing module M not using the \
              --no-cumulativity flag from a module which does.")
        (import [] [ "--cumulativity" ]);
      (* Agda's --with-K turns erased matches back on after
         --cubical-compatible turned them off, which enables erasure. *)
      assert_eq
        ~expected:
          (Some
             "[InfectiveImport] Importing module M using the --erasure flag \
              from a module which does not.")
        (import [] [ "--cubical-compatible --with-K" ]);
      assert_eq ~expected:None
        (import [ "--erasure" ] [ "--cubical-compatible --with-K" ]))

(* Generated option pragmas across chains of imports, compared with pinned
   Agda 2.8.0. *)
let () =
  describe "option import differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let flags =
    [
      "--safe";
      "--without-K";
      "--with-K";
      "--cubical-compatible";
      "--sized-types";
      "--no-sized-types";
      "--guardedness";
      "--no-guardedness";
      "--prop";
      "--rewriting";
      "--cubical";
      "--erased-cubical";
      "--erasure";
      "--erased-matches";
      "--level-universe";
      "--no-universe-polymorphism";
      "--exact-split";
    ]
  in
  let flag state = List.nth flags (pick state (List.length flags)) in
  (* A chain of two or three modules, each importing the one before. A
     module takes up to two flags, or one time in two the flags of the
     module it imports with one flag added or removed. One time in eight
     each, it matches on reflexivity of an equation of a variable with itself, which
     needs K, or postulates a type, which --safe refuses. *)
  let generate state name =
    let count = 2 + pick state 2 in
    let previous = ref [] in
    List.init count (fun k ->
        let options =
          if k > 0 && pick state 2 = 0 then
            match (pick state 2, !previous) with
            | 0, _ :: rest -> rest
            | _ -> !previous @ [ flag state ]
          else List.init (pick state 3) (fun _ -> flag state)
        in
        previous := options;
        let module_name = Printf.sprintf "%s%c" name (Char.chr (65 + k)) in
        let buffer = Buffer.create 256 in
        let add = Buffer.add_string buffer in
        if options <> [] then
          add ("{-# OPTIONS " ^ String.concat " " options ^ " #-}\n");
        add ("module " ^ module_name ^ " where\n");
        add "open import Agda.Builtin.Nat\nopen import Agda.Builtin.Equality\n";
        if k > 0 then
          add (Printf.sprintf "open import %s%c\n" name (Char.chr (64 + k)));
        add
          (Printf.sprintf "v%d : Nat\nv%d = %s\n" k k
             (if k > 0 then Printf.sprintf "suc v%d" (k - 1) else "0"));
        (match pick state 8 with
        | 0 ->
            add
              (Printf.sprintf
                 "k%d : {A : Set} {x : A} (p : x ≡ x) → p ≡ refl\n\
                  k%d refl = refl\n"
                 k k)
        | 1 -> add (Printf.sprintf "postulate P%d : Set\n" k)
        | _ -> ());
        (module_name, Buffer.contents buffer))
  in
  let verdict modules =
    match List.rev modules with
    | (_, main) :: imported -> (
        match Source_cases.check ~bare:true ~modules:imported main with
        | Ok _ -> 'A'
        | Error _ -> 'R')
    | [] -> assert false
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> generate state (Printf.sprintf "I%d" i))
  in
  match Sys.getenv_opt "AGX_OPTIONS_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_OPTIONS_SEED") in
          let count = int_of_string (Sys.getenv "AGX_OPTIONS_COUNT") in
          List.iter
            (fun modules ->
              List.iter
                (fun (name, text) ->
                  let channel =
                    open_out_bin (Filename.concat directory (name ^ ".agda"))
                  in
                  output_string channel text;
                  close_out channel)
                modules;
              Printf.printf "%s %c\n"
                (fst (List.nth modules (List.length modules - 1)))
                (verdict modules))
            (cases seed count))
  | None ->
      (* Pinned Agda 2.8.0's verdicts on the last module of each of the 3,000
         cases from seed 1, in order: [A]ccepted or [R]ejected. agx agrees
         on every case. *)
      let agda =
        "RARRARRARAAAARARRARAARAARRAAAAARRRRAARRAARRRARRRARARARARRRARAARARARARAARRARRRRRRARRRRRARARRAAARRRRRAAARRRRRRRRRAARRARRRRRRRRRRRRRRRARRRRRRRRARRRAARAARRRRRRRAARRRARRRARRARRRARAARARRRRRAAARRRRARRAARARRARARARRARARRRRARRARAARARRAARRRRRARARRRRARRRARARRRRRRRRRRARAAARAAAAARRARRRRARARARRRARARRARRRARARRRRRRARRARRRRRRARRARRARRAAARAARRARRRARRAAARRRARRARRRRAARRRRRRAARRRARRRRAARARAARAAARRRARARRARARRRRRAARARRARRRRAARRRRRRRARRRRRRRAARARRRRRRRAARRRRRRRRRRRRRAARAARRRRARARRARRRRRRRRRRRARRAAARRARRRRARRRRRRARRRARAARARAARARRRRRAARARRARRAARRAARRAAARRRARRRRRRAARRAAAAARRARARRARRRAARRRAARRARRRRRRRRRAAARRARARARAARRRRRRRAARARRRARARRAARAAARRAAAARRARRARRAAARARARAAARARRARRRARRRARRRAAARRRRRAARRRRRRRRAAARRARRRARRRARARARRRAARRRARRARRRRRRRRRRRRRRARRRRRRRARRARRRRAARRARRRRRARRRRARRRARRRRRRRRRRRAAARRARRRAARRRRARARRRRRRRRRARARRRARRRRRRRRRARARRRARRAAARRRRRRRRARAARRARRRRAARARARRARARRRAAARAARARRRRARRRARRRRRRRARRRRRRRRARRRRRRRRRRARAARARRRRAAARAAARRRRRRRRARARRRARRRAARRRARARRRAAAARARRRRRARRRRRARRRAAARARRRRRRRRRAAARRARAARAARRRARAARRARRARRRRRAARRRRRRRRRARRRRRRRARRRAARRRAARAARARRRRARRRRARAARARARRARRRRRRARRAARARRRRRRRRRRARARRRRARARRARRRARRRAAAARRAARAARRRRRRRAARARRRRRRRRARAARRRRRRRRRRRRAARRRARARARARARRARRAARRRRRRARARRRRRARRAARRRARRRRRRAARRRRRARRRRRRARAAARRAARRARRRARRAARAARARRARRRRRARRRRRRRARRRARARRARAARARARRRRARRRAARRRARARRRRARRARRARARAARRRRRRRRAAARAARRRARRRRRRRRRARRRRRRRARRRRRRRRAARRRRRAAARARRARRAARRRARRARRRRARARRAARRRRRRRRARRRRARRRRARRRAARRRRAARARRRAARRAARARAARRRRRRRRRARRRRRRRARRARRRRRRRRRARRRAARARRRRARRRRARRRARRRRARRRRARARARRARRRAARRRRARRRRRRRRRRAAARARRRARRARARRRARARRRARRRRARRRRRAAARRAARARRRRARRARRRAARARRRRRRRRRRRARARRARRRRRRRRRRRAARRARRARRRARARRAARRRRRRARRRARARRRRARRRARRRARARARRRRAARRRARRRRARRRRRAARRRRRRRRRRRRRRRRRRRRRARRRRRRRRRRARAARRRRRRRRRARRRARRAARRRARARARRRRAARRRRRRRRRRRRRAAARRRRARAARRRARRARRARRRARRRRRRRRARRRRRARRARRRRRRARRARRRARRRRARAAARAARRRARRARRARARRRRRARAARRRRARRRRAARRRRRRRRRRARRAARARRRRRAARARRAAARRRRRRARRAARRRRRARRRRRRRRARARARRARRRRRRAARARRAARARRARRARRRRARARRAARARARARARRARARRRRARRRRRRRRRARRARARARAARRRARRRRRARRRRARRAARRRARRRRAAARARARARRARRARARARRARRRRARARRRRRRRRAAAARRARARRRARRAARARRRRARARARARRAARRRARRRRRRRRRRARRARRRRARRRARRARRRRAARRARRAARRRRAARARRRARARRARRRRRRRRRARRRRAARRARRRRRRRRRAARARRRRARRAAAAARRRARARAARRRRRAARRRARRRRRRRRRRAAARRRARRARRRRAAAARRRARRRRAAARRRRARRRRRRRRRAARAARRAARRRRRRRRAAAAARARAARRARARRRRARRAARRRRRRRAARRARAARARRRRRRAAARARRARRRRRRARARARRRRRRRRRRRRRRAARARRRRRRARARRRRARRRARRRARRRARRRRRRRRRRRRRRARAARRARRRARRAARARRARRRRRRARRARRARARARRRARAARRRRRRARRARRRRARRRRARRRRRAAARRARRRRAARRARRARARARARRAARARRARRARARRRRRRRAAARRRRRAARARRARRAARRRRRARRRRRRAARRRRRAARRARRAAAARRRRRRRRRRAARRAARRRAARARRARRRRRRARARRAARRAARRRRAARRRARRRRRRRARRAAARARARRRARARARAARARRARRRRRRARRRRARRRARRRRRRRRRARARRRRRRRRRARRRRARARRRAARRARRRRRRARARRRARRRRAARRRAARRRARRRRARRARRRRRARRRAAAARRRARARRARRRRRRRRRRRRARRRRRARARRRRRARARRRRRRRARAARRRAARAARRAARAARARRRRARRRRRRARARARRRRRARRRRRARRRAARRRRRRRRRRARARARRARRRRRRRRRRRRRRRRRRRRARRRARRRRAARARARRRRRRRARRRARAAARRRRRARARRRRRAAARRRRAARRARRRARARAARAARRRARRRARAAARRRARARARRRRARRRR"
      in
      it "should check generated option imports as pinned Agda does" (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"2228a03b7578daced5dafeb88d08fe4c"
            (Digest.to_hex
               (Digest.string
                  (String.concat "\000" (List.concat_map (List.map snd) cases))));
          let disagree = ref [] in
          List.iteri
            (fun i modules ->
              let actual = verdict modules in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "I%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    (String.concat "\n" (List.map snd modules))
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)
