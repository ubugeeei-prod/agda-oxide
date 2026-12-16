let describe, assert_eq, equal_string, require =
  Test.(describe, assert_eq, equal_string, require)

let syntax text =
  match Result.bind (Check.scan (Source.of_string text)) Check.parse with
  | Ok syntax -> syntax
  | Error (diagnostic : Check.diagnostic) -> Test.fail diagnostic.message

let collect text =
  let syntax = syntax text in
  Goals.collect syntax ~check:(fun interact ->
      Check.from_syntax ~interact syntax)

let context (goal : Goals.goal) =
  List.map
    (fun (entry : Goals.entry) -> (entry.name, entry.type_, entry.value))
    goal.context

let () =
  describe "goals" @@ fun it ->
  it "should print a goal's type and context after an editor check" (fun () ->
      let result = collect "id : (A : Set) → A → A\nid A x = ?\n" in
      assert_eq ~expected:None result.failure;
      match result.goals with
      | [ goal ] ->
          equal_string ~expected:"A" goal.type_;
          assert_eq ~expected:(36, 1) (goal.start, goal.length);
          assert_eq ~expected:true goal.reached;
          assert_eq
            ~expected:[ ("A", "Set", None); ("x", "A", None) ]
            (context goal)
      | _ -> Test.fail "expected one goal");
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
           (fun (goal : Goals.goal) -> (goal.number, goal.type_, goal.contents))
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
          equal_string ~expected:"?" goal.type_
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
