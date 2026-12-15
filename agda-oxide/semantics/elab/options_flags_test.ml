let assert_eq = Test.assert_eq

let register ~options ~unsupported it =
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
            two_level d ))
