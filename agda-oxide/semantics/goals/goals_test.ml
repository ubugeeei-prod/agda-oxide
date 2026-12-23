let describe, assert_eq, equal_string, require =
  Test.(describe, assert_eq, equal_string, require)

let syntax, collect, text = Goal_display_test.(syntax, collect, text)

let () =
  describe "goals" @@ fun it ->
  Goal_display_test.register it;
  Goal_view_test.register it;
  Forms_test.register it;
  Goal_boundary_test.register it;
  Goal_explore_test.register it;
  it "should keep checking past a goal to reach later ones" (fun () ->
      let result =
        collect
          "open import Agda.Builtin.Nat\n\
           f : Nat → Nat\n\
           f n = suc {! n !}\n\
           g : Nat → Nat → Nat\n\
           g m = ?\n\
           h : Nat\n\
           h = f 1\n"
      in
      assert_eq ~expected:None result.failure;
      assert_eq
        ~expected:[ (0, "Nat", Some "n"); (1, "Nat → Nat", None) ]
        (List.map
           (fun (goal : Goals.goal) ->
             (goal.number, text goal.type_, goal.contents))
           result.goals));
  it "should keep a goal of an eta record open and reach later goals" (fun () ->
      let result =
        collect
          "record Pair (A B : Set) : Set where\n\
          \  constructor _,_\n\
          \  field\n\
          \    fst : A\n\
          \    snd : B\n\
           data T : Set where\n\
          \  t : T\n\
           record Unit : Set where\n\
           p : Pair T T\n\
           p = ?\n\
           u : Unit\n\
           u = ?\n\
           q : T\n\
           q = ?\n"
      in
      assert_eq ~expected:None result.failure;
      assert_eq
        ~expected:[ (true, "Pair T T"); (true, "Unit"); (true, "T") ]
        (List.map
           (fun (goal : Goals.goal) -> (goal.reached, text goal.type_))
           result.goals));
  it "should still fail an ordinary check at the first goal" (fun () ->
      match Check.from_syntax (syntax "x : Set₁\nx = ?\n") with
      | Error diagnostic ->
          equal_string ~expected:"unsolved goal" diagnostic.message
      | Ok _ -> Test.fail "a goal must not check");
  it "should list goals after a failure as unreached" (fun () ->
      let result = collect "x : Set\nx = Set\ny : Set₁\ny = ?\n" in
      require (Option.is_some result.failure) "the check must fail";
      match result.goals with
      | [ goal ] ->
          assert_eq ~expected:false goal.reached;
          equal_string ~expected:"?" (text goal.type_)
      | _ -> Test.fail "expected one goal");
  it "should find the goal at either end of its range" (fun () ->
      let result = collect "x : Set₁\nx = ?\n" in
      let number offset =
        Option.map
          (fun (goal : Goals.goal) -> goal.number)
          (Goals.goal_at result ~offset)
      in
      assert_eq
        ~expected:[ None; Some 0; Some 0; None ]
        (List.map number [ 3; 15; 16; 17 ]))
