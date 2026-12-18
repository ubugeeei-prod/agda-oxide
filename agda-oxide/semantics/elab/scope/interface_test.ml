let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "interface" @@ fun it ->
  let source = Source.of_string "module M where\n" in
  (* Check a module in a session: every event happens, in order. *)
  let check ?(steps = 0) ?(looks = []) ~loaded id events =
    let view = Interface.view () in
    List.iter (Interface.happened ~loaded view) events;
    List.iter (fun name -> ignore (Interface.builtin ~loaded view name)) looks;
    ( view,
      Interface.finish ~loaded view ~id ~path:"M.agda" ~source ~scope:id
        ~options:Options.default ~warnings:[] ~steps )
  in
  let interface ?steps ?looks ~loaded id events =
    snd (check ?steps ?looks ~loaded id events)
  in
  let numbers =
    assert_eq ~show:(fun values ->
        String.concat " " (List.map string_of_int values))
  in
  let binding =
    assert_eq ~show:(Option.fold ~none:"none" ~some:string_of_int)
  in

  it "should exclude only earlier imports from a local declaration position"
    (fun () ->
      let view = Interface.view () and core = Term.create () in
      Interface.imported_globals view ~first:0 ~limit:13;
      Interface.imported_globals view ~first:15 ~limit:18;
      Interface.imported_globals view ~first:18 ~limit:21;
      assert_eq ~expected:0 (Interface.local_ordinal core view 13);
      assert_eq ~expected:1 (Interface.local_ordinal core view 14);
      assert_eq ~expected:2 (Interface.local_ordinal core view 21));

  it "should keep what a module did in the order it happened" (fun () ->
      let loaded = Interface.view () in
      let nat =
        interface ~loaded 0
          [
            Bound ("NATURAL", 7);
            Naturals { zero = 8; suc = 9 };
            Instance { head = 3; candidate = 20 };
          ]
      in
      assert_eq ~expected:3 (List.length nat.events);
      assert_eq ~expected:0 nat.id;
      assert_eq ~expected:0 nat.scope;
      assert_eq ~expected:"M.agda" nat.path;
      assert_eq ~expected:true nat.reusable;
      let user =
        interface ~loaded 1 [ Imported ("Nat", nat); Bound ("X", 1) ]
      in
      match user.events with
      | [ Imported ("Nat", imported); Bound ("X", 1) ] ->
          assert_eq ~expected:0 imported.id
      | _ -> Test.fail "the events are not those that happened");
  it "should replay constructor marks into importing views and isolate forks"
    (fun () ->
      let loaded = Interface.view () in
      let owner =
        interface ~loaded 0
          [
            Constructor_mode (17, Inline_eta);
            Constructor_mode (23, Inline_non_eta);
          ]
      in
      let sibling, _ = check ~loaded 1 [] in
      assert_eq ~expected:false (Interface.has_inline_non_eta sibling);
      let relay = interface ~loaded 2 [ Imported ("Owner", owner) ] in
      let user, _ =
        check ~loaded 3 [ Imported ("Relay", relay); Imported ("Owner", owner) ]
      in
      assert_eq ~expected:Interface.Inline_eta
        (Interface.constructor_mode user 17);
      assert_eq ~expected:true (Interface.has_inline_non_eta user);
      let copy = Interface.fork user in
      Interface.happened ~loaded copy (Constructor_mode (23, Not_inline));
      assert_eq ~expected:false (Interface.has_inline_non_eta copy);
      assert_eq ~expected:Interface.Inline_non_eta
        (Interface.constructor_mode user 23));
  it "should bring what an import and its imports bound" (fun () ->
      let loaded = Interface.view () in
      let nat =
        interface ~loaded 0
          [ Bound ("NATURAL", 7); Naturals { zero = 8; suc = 9 } ]
      in
      let middle =
        interface ~loaded 1
          [ Imported ("Nat", nat); Boolean { value = true; constructor = 4 } ]
      in
      let view, _ = check ~loaded 2 [ Imported ("Middle", middle) ] in
      binding ~expected:(Some 7) (Interface.builtin ~loaded view "NATURAL");
      assert_eq ~expected:(Some (8, 9)) (Interface.naturals view);
      binding ~expected:(Some 4) (Interface.boolean view true);
      binding ~expected:None (Interface.boolean view false);
      assert_eq ~expected:None (Interface.naturals (Interface.view ())));
  it "should bring a module that two imports share only once" (fun () ->
      let loaded = Interface.view () in
      let base =
        interface ~loaded 0 [ Instance { head = 3; candidate = 20 } ]
      in
      let left = interface ~loaded 1 [ Imported ("Base", base) ] in
      let right =
        interface ~loaded 2
          [ Imported ("Base", base); Instance { head = 3; candidate = 21 } ]
      in
      let view, top =
        check ~loaded 3
          [
            Imported ("Left", left);
            Imported ("Right", right);
            Imported ("Base", base);
          ]
      in
      numbers ~expected:[ 21; 20 ] (Interface.candidates view 3);
      numbers ~expected:[ 21; 20 ] (Interface.candidates loaded 3);
      numbers ~expected:[] (Interface.candidates view 4);
      assert_eq ~expected:true top.reusable);
  it "should share rewrite numbers until an event adds a rule" (fun () ->
      let loaded = Interface.view () in
      let base = interface ~loaded 0 [ Rewrite_rule 3; Rewrite_rule 7 ] in
      let empty = interface ~loaded 1 [ Imported ("Base", base) ] in
      let view, _ = check ~loaded 2 [ Imported ("Base", base) ] in
      let before = Interface.rewrite_rules view in
      Interface.happened ~loaded view (Imported ("Empty", empty));
      let after = Interface.rewrite_rules view in
      Test.require (before == after)
        "an import without new rules shares the list";
      numbers ~expected:[ 7; 3 ] after;
      Interface.happened ~loaded view (Rewrite_rule 10);
      numbers ~expected:[ 10; 7; 3 ] (Interface.rewrite_rules view));
  it "should let a later binding of a builtin replace an earlier one" (fun () ->
      let loaded = Interface.view () in
      let first = interface ~loaded 0 [ Bound ("NATURAL", 7) ] in
      let second = interface ~loaded 1 [ Bound ("NATURAL", 30) ] in
      let view, both =
        check ~loaded 2 ~looks:[ "NATURAL" ]
          [ Imported ("First", first); Imported ("Second", second) ]
      in
      binding ~expected:(Some 30) (Interface.builtin ~loaded view "NATURAL");
      assert_eq ~expected:true both.reusable);
  it "should find what an import would bind differently" (fun () ->
      let loaded = Interface.view () in
      let found = assert_eq ~show:(Option.value ~default:"none") in
      let nat = interface ~loaded 0 [ Bound ("NATURAL", 7) ] in
      let middle = interface ~loaded 1 [ Imported ("Nat", nat) ] in
      let own = interface ~loaded 2 [ Bound ("NATURAL", 30) ] in
      let negative = interface ~loaded 3 [ Literal_converter (From_neg, 5) ] in
      let view, _ = check ~loaded 4 [ Bound ("NATURAL", 30) ] in
      binding ~expected:(Some 30) (Interface.bound view "NATURAL");
      binding ~expected:None (Interface.bound view "BOOL");
      found ~expected:(Some "NATURAL") (Interface.conflict view middle);
      found ~expected:None (Interface.conflict view own);
      found ~expected:None (Interface.conflict view negative);
      let view, _ = check ~loaded 5 [ Literal_converter (From_neg, 6) ] in
      found ~expected:(Some "FROMNEG") (Interface.conflict view negative);
      (* What the view already brought is not walked again. *)
      let view, _ = check ~loaded 6 [ Imported ("Middle", middle) ] in
      found ~expected:None (Interface.conflict view middle);
      found ~expected:(Some "NATURAL") (Interface.conflict view own));
  it "should stay reusable while the session answers as the imports do"
    (fun () ->
      let loaded = Interface.view () in
      let nat = interface ~loaded 0 [ Bound ("NATURAL", 7) ] in
      let user =
        interface ~loaded 1
          ~looks:[ "NATURAL"; "NATURAL"; "MISSING" ]
          [ Imported ("Nat", nat) ]
      in
      assert_eq ~expected:true user.reusable);
  it "should not be reusable after seeing a builtin that no import brought"
    (fun () ->
      let loaded = Interface.view () in
      let _nat = interface ~loaded 0 [ Bound ("NATURAL", 7) ] in
      (* The session knows NATURAL from a module that this one does not
         import: alone, the lookup would have found nothing. *)
      let view, leaky = check ~loaded 1 ~looks:[ "NATURAL" ] [] in
      binding ~expected:(Some 7) (Interface.builtin ~loaded view "NATURAL");
      assert_eq ~expected:false leaky.reusable;
      let untouched = interface ~loaded 2 ~looks:[ "MISSING" ] [] in
      assert_eq ~expected:true untouched.reusable);
  it "should not be reusable when the session binds a builtin otherwise"
    (fun () ->
      let loaded = Interface.view () in
      let first = interface ~loaded 0 [ Bound ("NATURAL", 7) ] in
      let _second = interface ~loaded 1 [ Bound ("NATURAL", 30) ] in
      let user =
        interface ~loaded 2 ~looks:[ "NATURAL" ] [ Imported ("First", first) ]
      in
      assert_eq ~expected:false user.reusable);
  it "should not be reusable when the kernel folds literals otherwise"
    (fun () ->
      let loaded = Interface.view () in
      let first = interface ~loaded 0 [ Naturals { zero = 8; suc = 9 } ] in
      let _second = interface ~loaded 1 [ Naturals { zero = 40; suc = 41 } ] in
      let naturals = interface ~loaded 2 [ Imported ("First", first) ] in
      assert_eq ~expected:false naturals.reusable;
      let loaded = Interface.view () in
      let first =
        interface ~loaded 0 [ Boolean { value = false; constructor = 5 } ]
      in
      let _second =
        interface ~loaded 1 [ Boolean { value = false; constructor = 6 } ]
      in
      let booleans = interface ~loaded 2 [ Imported ("First", first) ] in
      assert_eq ~expected:false booleans.reusable;
      (* Bindings that the module does not bring itself do not count. *)
      let unrelated = interface ~loaded 3 [] in
      assert_eq ~expected:true unrelated.reusable);
  it "should not be reusable when a module it imports is not" (fun () ->
      let loaded = Interface.view () in
      let _nat = interface ~loaded 0 [ Bound ("NATURAL", 7) ] in
      let leaky = interface ~loaded 1 ~looks:[ "NATURAL" ] [] in
      let direct = interface ~loaded 2 [ Imported ("Leaky", leaky) ] in
      let indirect = interface ~loaded 3 [ Imported ("Direct", direct) ] in
      assert_eq ~expected:false direct.reusable;
      assert_eq ~expected:false indirect.reusable);
  it "should count the steps of a module without those of its imports"
    (fun () ->
      let loaded = Interface.view () in
      let view = Interface.view () in
      Interface.spend view 30;
      Interface.spend view 12;
      let checked =
        Interface.finish ~loaded view ~id:0 ~path:"M.agda" ~source ~scope:()
          ~options:Options.default ~warnings:[] ~steps:100
      in
      assert_eq ~expected:58 checked.cost;
      let alone =
        Interface.finish ~loaded (Interface.view ()) ~id:1 ~path:"M.agda"
          ~source ~scope:() ~options:Options.default ~warnings:[] ~steps:7
      in
      assert_eq ~expected:7 alone.cost);
  it "should not bring to the session again what a finished module did"
    (fun () ->
      let loaded = Interface.view () in
      let base =
        interface ~loaded 0 [ Instance { head = 3; candidate = 20 } ]
      in
      let _user = interface ~loaded 1 [ Imported ("Base", base) ] in
      let _again = interface ~loaded 2 [ Imported ("Base", base) ] in
      numbers ~expected:[ 20 ] (Interface.candidates loaded 3));
  it "should bring a module that another session checked to this one" (fun () ->
      let other = Interface.view () in
      let base =
        interface ~loaded:other 0
          [ Bound ("NATURAL", 7); Instance { head = 3; candidate = 20 } ]
      in
      let kept = interface ~loaded:other 1 [ Imported ("Base", base) ] in
      (* A session that has loaded nothing receives the whole of it. *)
      let loaded = Interface.view () in
      let view, user =
        check ~loaded 2 ~looks:[ "NATURAL" ] [ Imported ("Kept", kept) ]
      in
      numbers ~expected:[ 20 ] (Interface.candidates loaded 3);
      binding ~expected:(Some 7) (Interface.builtin ~loaded view "NATURAL");
      assert_eq ~expected:true user.reusable)
