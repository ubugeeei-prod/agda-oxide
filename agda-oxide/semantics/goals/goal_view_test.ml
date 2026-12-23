let assert_eq, equal_string = Test.(assert_eq, equal_string)
let collect, context, text = Goal_display_test.(collect, context, text)

let register it =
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
  it "should show a with-clause's variables once, by their written names"
    (fun () ->
      let result =
        collect
          "data Bool : Set where\n\
          \  true false : Bool\n\
           data List (A : Set) : Set where\n\
          \  [] : List A\n\
          \  _∷_ : A → List A → List A\n\
           filter : {A : Set} → (A → Bool) → List A → List A\n\
           filter p [] = []\n\
           filter p (x ∷ xs) with p x\n\
           ... | true = ?\n\
           ... | false = filter p xs\n"
      in
      assert_eq ~expected:None result.failure;
      match result.goals with
      | [ goal ] ->
          equal_string ~expected:"List A" (text goal.type_);
          assert_eq
            ~expected:
              [
                ("A", "Set", true);
                ("p", "A → Bool", false);
                ("x", "A", false);
                ("xs", "List A", false);
              ]
            (List.map
               (fun (entry : Goals.entry) ->
                 (entry.name, text entry.type_, entry.hidden))
               goal.context)
      | _ -> Test.fail "expected one goal");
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
      | _ -> Test.fail "expected one goal")
