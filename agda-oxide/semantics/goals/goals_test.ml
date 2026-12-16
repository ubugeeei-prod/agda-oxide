let describe, assert_eq, equal_string, require =
  Test.(describe, assert_eq, equal_string, require)

let syntax text =
  match Result.bind (Check.scan (Source.of_string text)) Check.parse with
  | Ok syntax -> syntax
  | Error (diagnostic : Check.diagnostic) -> Test.fail diagnostic.message

let collect text =
  let syntax = syntax text in
  Goals.collect syntax ~check:(fun interact navigate ->
      Check.from_syntax ~interact ~navigate syntax)

let text (display : Goals.display) = display.text

let context (goal : Goals.goal) =
  List.map
    (fun (entry : Goals.entry) ->
      (entry.name, text entry.type_, Option.map text entry.value))
    goal.context

(* Each span as its text, its role, and the line of its declaration. *)
let spans (display : Goals.display) =
  List.map
    (fun (span : Goals.span) ->
      ( String.sub display.text span.first (span.last - span.first),
        span.role,
        Option.map
          (fun (site : Navigation.site) ->
            String.sub (Source.bytes site.source) site.site_start
              site.site_length)
          span.site ))
    display.spans

let () =
  describe "goals" @@ fun it ->
  it "should print a goal's type and context after an editor check" (fun () ->
      let result = collect "id : (A : Set) → A → A\nid A x = ?\n" in
      assert_eq ~expected:None result.failure;
      match result.goals with
      | [ goal ] ->
          equal_string ~expected:"A" (text goal.type_);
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
           (fun (goal : Goals.goal) ->
             (goal.number, text goal.type_, goal.contents))
           result.goals));
  it "should name each printed atom with its kind and declaration" (fun () ->
      let result =
        collect
          "open import Agda.Builtin.Nat\n\
           postulate P : {A : Set} → A → Set\n\
           data Fin : Nat → Set where\n\
          \  fz : {n : Nat} → Fin (suc n)\n\
           f : (n : Nat) → P n → Fin (suc n)\n\
           f n p = {! fz !}\n\
           g : Nat → Nat\n\
           g k = ?\n"
      in
      assert_eq ~expected:None result.failure;
      match result.goals with
      | [ first; _ ] ->
          (* As Agda, hidden arguments are not shown. *)
          assert_eq
            ~expected:[ ("n", "Nat", None); ("p", "P n", None) ]
            (context first);
          assert_eq
            ~expected:
              [
                ("Fin", Goals.Name Navigation.Datatype, Some "Fin");
                ("suc", Goals.Name Navigation.Constructor, Some "suc");
                ("n", Goals.Bound, None);
              ]
            (spans first.type_);
          assert_eq
            ~expected:
              [
                ("P", Goals.Name Navigation.Postulate, Some "P");
                ("n", Goals.Bound, None);
              ]
            (spans (List.nth first.context 1).type_)
      | _ -> Test.fail "expected two goals");
  it "should show an unbound hidden variable by its binder's name" (fun () ->
      let result =
        collect
          "open import Agda.Builtin.Nat\n\
           data Fin : Nat → Set where\n\
          \  fz : {n : Nat} → Fin (suc n)\n\
           h : {n : Nat} → Fin n → Nat\n\
           h i = ?\n"
      in
      match result.goals with
      | [ goal ] ->
          assert_eq
            ~expected:[ ("n", "Nat", None); ("i", "Fin n", None) ]
            (context goal);
          assert_eq ~expected:[ true; false ]
            (List.map (fun (entry : Goals.entry) -> entry.hidden) goal.context);
          (* [i]'s indexed type can become empty when [n] is split. *)
          assert_eq ~expected:[ false; true ]
            (List.map
               (fun (entry : Goals.entry) -> entry.may_be_empty)
               goal.context)
      | _ -> Test.fail "expected one goal");
  it "should move spans along when displays are joined" (fun () ->
      let span first last =
        { Goals.first; last; role = Goals.Bound; site = None }
      in
      let joined =
        Goals.concat
          [
            Goals.plain "Goal: ";
            { text = "x"; spans = [ span 0 1 ] };
            { text = " y"; spans = [ span 1 2 ] };
          ]
      in
      equal_string ~expected:"Goal: x y" joined.text;
      assert_eq
        ~expected:[ (6, 7); (8, 9) ]
        (List.map
           (fun (span : Goals.span) -> (span.first, span.last))
           joined.spans));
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
