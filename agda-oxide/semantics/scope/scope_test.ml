let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, fail = Test.(equal_string, fail)

let () =
  describe "scope" @@ fun it ->
  let entry ?(fixity = Mixfix.default_fixity) entity =
    Scope.entry entity fixity
  in

  let fixity associativity level = { Mixfix.associativity; level } in

  let resolution_uses_the_scope's_notations () =
    let scope =
      Scope.add (Scope.empty ()) "_+_"
        (entry ~fixity:(fixity Mixfix.Left 6.0) 1)
    in
    let scope =
      Scope.add scope "_*_" (entry ~fixity:(fixity Mixfix.Left 7.0) 2)
    in
    let token word =
      match Scope.notations scope word with
      | [] -> Mixfix.Atom word
      | notations -> Mixfix.Part (word, word, notations)
    in
    match Mixfix.resolve (Array.map token [| "a"; "+"; "b"; "*"; "c" |]) with
    | Ok
        (Mixfix.Operator
          ( "_+_",
            _,
            [
              Mixfix.Leaf "a";
              Mixfix.Operator ("_*_", _, [ Mixfix.Leaf "b"; Mixfix.Leaf "c" ]);
            ] )) ->
        ()
    | _ -> fail "fixities from the scope did not decide the grouping"
  in
  it "should order names as String.compare does" (fun () ->
      let names =
        [ ""; "a"; "a\000"; "ab"; "abc"; "b"; "_+_"; "\255"; "x\255"; "xy" ]
      in
      let sign order = Int.compare order 0 in
      List.iter
        (fun left ->
          List.iter
            (fun right ->
              equal_int
                ~expected:(sign (String.compare left right))
                (sign (Scope.compare_names left right)))
            names;
          (* A copy is a different block with the same bytes. *)
          let copy = Bytes.to_string (Bytes.of_string left) in
          equal_int ~expected:0 (Scope.compare_names left copy))
        names);
  it "should ensure that shared names merge their fixities" (fun () ->
      let fixity associativity level = { Mixfix.associativity; level } in
      let left5 = fixity Mixfix.Left 5.0 and right5 = fixity Mixfix.Right 5.0 in
      let right4 = fixity Mixfix.Right 4.0 in
      let none = Mixfix.default_fixity in
      (* A declaration without a fixity says nothing. *)
      require (Scope.merge_fixity none right5 = right5) "undeclared on the left";
      require
        (Scope.merge_fixity right5 none = right5)
        "undeclared on the right";
      require (Scope.merge_fixity none none = none) "both undeclared";
      require
        (Scope.merge_fixity right5 right5 = right5)
        "the same fixity twice";
      (* One level with two associativities keeps the level only. *)
      require
        (Scope.merge_fixity left5 right5 = fixity Mixfix.Non 5.0)
        "disagreeing associativities";
      require
        (Scope.merge_fixity right5 left5 = fixity Mixfix.Non 5.0)
        "the other order";
      (* Two levels leave nothing usable, and nothing repairs that. *)
      let broken = Scope.merge_fixity right4 right5 in
      require (Scope.is_conflicting broken) "two levels";
      require (not (Scope.is_conflicting right5)) "one level";
      require
        (Scope.is_conflicting (Scope.merge_fixity broken none))
        "then undeclared";
      require
        (Scope.is_conflicting (Scope.merge_fixity right5 broken))
        "then declared");
  it "should filter and rebind as rebuilding the kept bindings would" (fun () ->
      (* Conformance with `filter-rebuild` and `rebind-rebuild` in
         scope.agda: compare with adding the bindings in increasing name
         order to an empty scope. *)
      let operator = fixity Mixfix.Left 6.0 in
      let scope =
        List.fold_left
          (fun scope (name, value) ->
            Scope.add scope name (entry ~fixity:operator value))
          (Scope.empty ())
          [
            ("_+_", 1);
            ("x", 2);
            ("_+_+_", 3);
            ("if_then_else_", 4);
            ("_then_", 5);
            ("y", 6);
            ("_*_", 7);
          ]
      in
      let rebuild bindings =
        List.fold_left
          (fun scope (name, entry) -> Scope.add scope name entry)
          (Scope.empty ()) bindings
      in
      let module Names = Scope.Names in
      let same (expected : int Scope.t) (actual : int Scope.t) =
        require
          (Names.bindings expected.names = Names.bindings actual.names
          && Names.bindings expected.parts = Names.bindings actual.parts)
          "the derived scope differs from the rebuilt one"
      in
      let keep name (_ : int Scope.entry) = String.length name mod 2 = 1 in
      same
        (rebuild
           (List.filter
              (fun (name, entry) -> keep name entry)
              (Names.bindings scope.names)))
        (Scope.filter scope ~names:keep ~modules:(fun _ _ -> true));
      let renumber name (entry : int Scope.entry) =
        { entry with entity = entry.entity + String.length name }
      in
      same
        (rebuild
           (List.map
              (fun (name, entry) -> (name, renumber name entry))
              (Names.bindings scope.names)))
        (Scope.rebind scope ~names:renumber ~modules:(fun _ inner -> inner)));
  it "should append a scope as adding its names one by one would" (fun () ->
      let random = Random.State.make [| 3 |] in
      let pick n = Random.State.int random n in
      let names =
        [|
          "a"; "b"; "c"; "_+_"; "_+_+_"; "+"; "_*_"; "if_then_"; "then_"; "z";
        |]
      in
      let scope () =
        let scope = ref (Scope.empty ()) in
        for _ = 1 to pick 12 do
          let name = names.(pick (Array.length names)) in
          scope :=
            if pick 5 = 0 then Scope.remove !scope name
            else
              Scope.add !scope name
                (entry ~fixity:(fixity Mixfix.Left (float (pick 3))) (pick 100))
        done;
        !scope
      in
      for _ = 1 to 2000 do
        let before = scope () and contents = scope () in
        let shared = ref [] in
        let expected =
          Scope.fold_names contents before (fun name entry scope ->
              Option.iter
                (fun old -> shared := (name, old, entry) :: !shared)
                (Scope.find scope name);
              Scope.add scope name entry)
        in
        let appended, both = Scope.append before contents in
        require (both = List.rev !shared) "names of both scopes in order";
        Array.iter
          (fun name ->
            require
              (Scope.find appended name = Scope.find expected name)
              "bindings")
          names;
        List.iter
          (fun part ->
            require
              (Scope.notations appended part = Scope.notations expected part)
              "operators in the same order")
          [ "+"; "*"; "if"; "then"; "a" ]
      done);
  it "should ensure that later bindings shadow earlier ones" (fun () ->
      let scope = Scope.add (Scope.empty ()) "x" (entry 1) in
      let scope = Scope.add scope "y" (entry 2) in
      let scope = Scope.add scope "x" (entry 3) in
      (match Scope.find scope "x" with
      | Some { entity = 3; _ } -> ()
      | _ -> fail "a later binding did not shadow");
      (match Scope.find scope "y" with
      | Some { entity = 2; _ } -> ()
      | _ -> fail "an unrelated binding changed");
      require (Scope.find scope "z" = None) "an unbound name resolved";
      require
        (Scope.find (Scope.empty ()) "x" = None)
        "the empty scope binds a name");
  it "should ensure that scopes are persistent" (fun () ->
      let before = Scope.add (Scope.empty ()) "x" (entry 1) in
      let after = Scope.add before "x" (entry 2) in
      let removed = Scope.remove after "x" in
      (match (Scope.find before "x", Scope.find after "x") with
      | Some { entity = 1; _ }, Some { entity = 2; _ } -> ()
      | _ -> fail "an update changed an earlier scope");
      require (Scope.find removed "x" = None) "a removed name still resolves";
      require (Scope.find after "x" <> None) "removal changed an earlier scope");
  it "should ensure that modules of one name stand side by side" (fun () ->
      (* The same entity is one binding; a number in both that differs is not. *)
      let merge (left : int Scope.entry) (right : int Scope.entry) =
        if left.entity = right.entity then Some left else None
      in
      let first =
        Scope.add
          (Scope.add (Scope.empty ()) "shared" (entry 1))
          "left" (entry 2)
      in
      let second =
        Scope.add
          (Scope.add
             (Scope.add (Scope.empty ()) "shared" (entry 1))
             "right" (entry 3))
          "_+_" (entry 4)
      in
      let scope = Scope.add_module (Scope.empty ()) [ "M" ] first in
      let scope = Scope.join_module ~merge scope "M" second in
      let inner = Option.get (Scope.find_module scope [ "M" ]) in
      let bound name =
        Option.map
          (fun (entry : int Scope.entry) -> entry.entity)
          (Scope.find inner name)
      in
      require (bound "left" = Some 2) "a name of the first module was lost";
      require (bound "right" = Some 3) "a name of the second module is missing";
      require (bound "shared" = Some 1) "a binding that both have was dropped";
      require
        (List.length (Scope.notations inner "+") = 1)
        "an operator of the second module has no parts";
      (* A name that the two bind differently means neither. *)
      let clashing = Scope.add (Scope.empty ()) "left" (entry 9) in
      let scope = Scope.join_module ~merge scope "M" clashing in
      let inner = Option.get (Scope.find_module scope [ "M" ]) in
      require (Scope.find inner "left" = None) "an ambiguous name resolved";
      require (Scope.find inner "right" <> None) "an unrelated name was dropped";
      (* Modules inside are joined in the same way. *)
      let nested name value =
        Scope.add_module (Scope.empty ()) [ "N" ]
          (Scope.add (Scope.empty ()) name (entry value))
      in
      let scope = Scope.add_module (Scope.empty ()) [ "M" ] (nested "a" 1) in
      let scope = Scope.join_module ~merge scope "M" (nested "b" 2) in
      let deep = Option.get (Scope.find_module scope [ "M"; "N" ]) in
      require
        (Scope.find deep "a" <> None && Scope.find deep "b" <> None)
        "nested modules were not joined";
      (* Without an earlier module of the name it is simply bound. *)
      let scope = Scope.join_module ~merge (Scope.empty ()) "M" first in
      require
        (Scope.find_module scope [ "M" ] <> None)
        "the module was not bound");
  it "should ensure that clashing modules are joined and ambiguous" (fun () ->
      let merge (left : int Scope.entry) (right : int Scope.entry) =
        if left.entity = right.entity then Some left else None
      in
      let one name value = Scope.add (Scope.empty ()) name (entry value) in
      let first = one "a" 1 in
      let scope = Scope.clash_module ~merge (Scope.empty ()) "N" first in
      let alone = Option.get (Scope.find_module scope [ "N" ]) in
      require (not alone.ambiguous) "a single module is ambiguous";
      (* The same module again is no clash. *)
      let again = Scope.clash_module ~merge scope "N" first in
      require
        (not (Option.get (Scope.find_module again [ "N" ])).ambiguous)
        "a module clashed with itself";
      let scope = Scope.clash_module ~merge scope "N" (one "b" 2) in
      let joined = Option.get (Scope.find_module scope [ "N" ]) in
      require joined.ambiguous "clashing modules are not ambiguous";
      require
        (Scope.find joined "a" <> None && Scope.find joined "b" <> None)
        "a qualified name of either module is missing";
      (* Filtering and rebinding keep the mark. *)
      let kept =
        Scope.filter joined ~names:(fun _ _ -> true) ~modules:(fun _ _ -> true)
      in
      let rebound =
        Scope.rebind joined
          ~names:(fun _ entry -> entry)
          ~modules:(fun _ inner -> inner)
      in
      require (kept.ambiguous && rebound.ambiguous) "the mark was lost");
  it "should ensure that two different named modules of one name are ambiguous"
    (fun () ->
      let merge (left : int Scope.entry) (right : int Scope.entry) =
        if left.entity = right.entity then Some left else None
      in
      let named identity name value =
        Scope.identify (Scope.add (Scope.empty ()) name (entry value)) identity
      in
      let joined left right =
        Option.get
          (Scope.find_module
             (Scope.join_module ~merge
                (Scope.join_module ~merge (Scope.empty ()) "N" left)
                "N" right)
             [ "N" ])
      in
      (* One module reached two ways, as through a re-export, is itself. *)
      let same = joined (named "A.N" "a" 1) (named "A.N" "a" 1) in
      require (not same.ambiguous) "a module reached twice is ambiguous";
      (* A module without a name of its own takes the other's. *)
      let unnamed =
        joined (Scope.add (Scope.empty ()) "a" (entry 1)) (named "B.N" "b" 2)
      in
      require
        ((not unnamed.ambiguous) && unnamed.identity = "B.N")
        "an unnamed module made the union ambiguous";
      let both = joined (named "A.N" "a" 1) (named "B.N" "b" 2) in
      require both.ambiguous "two modules of one name are not ambiguous";
      require
        (Scope.find both "a" <> None && Scope.find both "b" <> None)
        "a qualified name of either module is missing";
      (* Modules inside a union are compared as well. *)
      let outer identity inner =
        Scope.add_module (named identity "o" 0) [ "K" ] inner
      in
      let nested =
        joined
          (outer "A.N" (named "A.N.K" "a" 1))
          (outer "A.N" (named "B.N.K" "b" 2))
      in
      require
        ((not nested.ambiguous)
       && (Option.get (Scope.find_module nested [ "K" ])).ambiguous)
        "a nested clash was not found";
      (* A copy and the modules inside it are named after the copy. *)
      let copy = Scope.reidentify (outer "A.N" (named "A.N.K" "a" 1)) "C" in
      require
        (copy.identity = "C"
        && (Option.get (Scope.find_module copy [ "K" ])).identity = "C.K")
        "a copy kept the original's name";
      (* Filtering and rebinding keep the name. *)
      let kept =
        Scope.filter copy ~names:(fun _ _ -> true) ~modules:(fun _ _ -> true)
      in
      let rebound =
        Scope.rebind copy
          ~names:(fun _ entry -> entry)
          ~modules:(fun _ inner -> inner)
      in
      require
        (kept.identity = "C" && rebound.identity = "C")
        "the name was lost");
  it "should ensure that modules nest without replacing siblings" (fun () ->
      let inner = Scope.add (Scope.empty ()) "y" (entry 3) in
      let scope = Scope.add_module (Scope.empty ()) [ "A"; "B" ] inner in
      let scope = Scope.add_module scope [ "A"; "C" ] (Scope.empty ()) in
      (match Scope.find_module scope [ "A"; "B" ] with
      | Some found ->
          require (Scope.find found "y" <> None) "nested name is missing"
      | None -> fail "a sibling module replaced its neighbour");
      require
        (Scope.find_module scope [ "A"; "C" ] <> None)
        "the sibling is missing";
      require
        (Scope.find_module scope [ "A"; "D" ] = None)
        "an unknown module resolved";
      require (Scope.find_module scope [ "B" ] = None) "a nested module leaked";
      (match Scope.find_module scope [] with
      | Some same ->
          require (same == scope) "the empty path is not the scope itself"
      | None -> fail "the empty path did not resolve");
      let rebound = Scope.add_module scope [ "A"; "B" ] (Scope.empty ()) in
      match Scope.find_module rebound [ "A"; "B" ] with
      | Some found ->
          require (Scope.find found "y" = None) "rebinding kept old names"
      | None -> fail "the rebound module is missing");
  it "should ensure that entities map through nested modules" (fun () ->
      let inner = Scope.add (Scope.empty ()) "y" (entry 3) in
      let scope =
        Scope.add
          (Scope.add_module (Scope.empty ()) [ "M" ] inner)
          "x" (entry 2)
      in
      let doubled = Scope.map scope (fun value -> value * 2) in
      (match Scope.find doubled "x" with
      | Some { entity = 4; _ } -> ()
      | _ -> fail "mapping did not reach a name");
      (match Scope.find_module doubled [ "M" ] with
      | Some inner -> (
          match Scope.find inner "y" with
          | Some { entity = 6; _ } -> ()
          | _ -> fail "mapping did not reach a nested module")
      | None -> fail "mapping lost a module");
      equal_int ~expected:2
        (Scope.fold_names scope 0 (fun _ (entry : int Scope.entry) sum ->
             sum + entry.entity));
      equal_int ~expected:1
        (Scope.fold_modules scope 0 (fun _ _ count -> count + 1)));
  it "should ensure that operator parts follow the bindings" (fun () ->
      let scope =
        Scope.add (Scope.empty ()) "_+_"
          (entry ~fixity:(fixity Mixfix.Left 6.0) 1)
      in
      let scope = Scope.add scope "if_then_else_" (entry 2) in
      (match Scope.notations scope "+" with
      | [ notation ] ->
          equal_string ~expected:"_+_" notation.name;
          require (notation.fixity.level = 6.0) "the fixity was not kept"
      | _ -> fail "an infix part did not find its operator");
      equal_int ~expected:1 (List.length (Scope.notations scope "then"));
      require
        (Scope.notations scope "plain" = [])
        "an unknown part found an operator";
      (* The index may be stale; lookups confirm against the bindings. *)
      let removed = Scope.remove scope "_+_" in
      require
        (Scope.notations removed "+" = [])
        "a removed operator still parses";
      let rebound =
        Scope.add scope "_+_" (entry ~fixity:(fixity Mixfix.Right 2.0) 3)
      in
      match Scope.notations rebound "+" with
      | [ notation ] ->
          require (notation.fixity.level = 2.0) "a stale fixity was used"
      | _ -> fail "rebinding duplicated the operator");
  it "should ensure that resolution uses the scope's notations"
    resolution_uses_the_scope's_notations
