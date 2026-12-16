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
  it "should print Cubical goals as Agda does, with their boundaries" (fun () ->
      (* Pinned Agda 2.8.0's Cmd_goal_type_context on the same source gives
         these types, contexts and boundaries. *)
      let result =
        collect
          "{-# OPTIONS --cubical #-}\n\
           open import Agda.Primitive using (Level)\n\
           open import Agda.Builtin.Cubical.Path using (_≡_; PathP)\n\
           open import Agda.Primitive.Cubical using (I)\n\
           sym' : {ℓ : Level} {A : Set ℓ} {x y : A} → x ≡ y → y ≡ x\n\
           sym' p i = {! !}\n\
           cong' : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y\n\
           cong' f p = {! !}\n\
           dep : {A : Set} {B : A → Set} (f : (a : A) → B a) {x y : A}\n\
          \  (p : x ≡ y) → PathP (λ i → B (p i)) (f x) (f y)\n\
           dep f p = {! !}\n"
      in
      match result.goals with
      | [ sym; cong; dep ] ->
          equal_string ~expected:"A" (text sym.type_);
          assert_eq
            ~expected:
              [
                ("ℓ", "Level", None);
                ("A", "Set ℓ", None);
                ("x", "A", None);
                ("y", "A", None);
                ("p", "x ≡ y", None);
                ("i", "I", None);
              ]
            (context sym);
          assert_eq
            ~expected:[ "i = i0 ⊢ y"; "i = i1 ⊢ x" ]
            (List.map text sym.boundary);
          (* Later goals are reached although the first one's boundary
             equations cannot be solved while it is open. *)
          equal_string ~expected:"f x ≡ f y" (text cong.type_);
          equal_string ~expected:"PathP (λ i → B (p i)) (f x) (f y)"
            (text dep.type_)
      | _ -> Test.fail "expected three goals");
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
