let describe, require, fail = Test.(describe, require, fail)

let equal_int, equal_string, assert_eq =
  Test.(equal_int, equal_string, assert_eq)

let invalid_argument = Test.invalid_argument

exception Searched of Synth.outcome

let nat = "data Nat : Set where\n  zero : Nat\n  suc : Nat → Nat\n"

let () =
  describe "synth" @@ fun it ->
  (* Search at the first goal of [text], abandoning the check there. *)
  let search ?limits ?interrupt ?recursive ?smaller text =
    match
      Check.run
        ~solve:(fun goal _ ->
          raise
            (Searched (Synth.search ?limits ?interrupt ?recursive ?smaller goal)))
        (Source.of_string text)
    with
    | exception Searched outcome -> outcome
    | Ok _ | Error _ -> fail "the check did not reach the goal"
  in
  let texts outcome =
    List.map
      (fun (candidate : Synth.candidate) -> candidate.text)
      outcome.Synth.candidates
  in
  it "should rank candidates by cost, then size" (fun () ->
      let outcome = search (nat ^ "f : Nat → Nat\nf n = ?\n") in
      assert_eq
        ~expected:[ "n"; "zero"; "suc n"; "suc zero" ]
        (List.filteri (fun index _ -> index < 4) (texts outcome));
      let costs =
        List.map
          (fun (candidate : Synth.candidate) -> candidate.cost)
          outcome.candidates
      in
      require (List.sort compare costs = costs) "costs are not increasing");
  it "should keep each text once and stop at the candidate limit" (fun () ->
      let limits = { Synth.default_limits with max_candidates = 3 } in
      let found = texts (search ~limits (nat ^ "f : Nat → Nat\nf n = ?\n")) in
      equal_int ~expected:3 (List.length found);
      equal_int ~expected:3 (List.length (List.sort_uniq compare found)));
  it "should introduce binders without capturing names in scope" (fun () ->
      let outcome =
        search "x : Set₁\nx = Set\nid : (A : Set) → A → A\nid = ?\n"
      in
      equal_string ~expected:"λ A y → y" (List.hd (texts outcome)));
  it "should call a definition being checked only on a smaller variable"
    (fun () ->
      let limits = { Synth.default_limits with max_candidates = 64 } in
      let source =
        nat ^ "two : Nat\ntwo = suc (suc zero)\nf : Nat → Nat\nf n = ?\n"
      in
      require
        (List.mem "two" (texts (search ~limits source)))
        "two is a candidate";
      require
        (not
           (List.mem "two" (texts (search ~limits ~recursive:[ "two" ] source))))
        "a recursive call without a smaller variable";
      let source =
        nat ^ "half : Nat → Nat\nhalf zero = zero\nhalf (suc n) = ?\n"
      in
      let found = texts (search ~limits ~smaller:[ "n" ] source) in
      require (List.mem "half n" found) "half n is a candidate";
      require
        (not (List.mem "half (suc n)" found))
        "half (suc n) does not decrease";
      require
        (not
           (List.exists (String.equal "half n") (texts (search ~limits source))))
        "a call without smaller variables");
  it "should solve type arguments after the arguments that determine them"
    (fun () ->
      let source =
        "data _∨_ (A B : Set) : Set where\n\
        \  inl : A → A ∨ B\n\
        \  inr : B → A ∨ B\n\
         elim : (A B C : Set) → A ∨ B → (A → C) → (B → C) → C\n\
         elim A B C (inl a) f g = f a\n\
         elim A B C (inr b) f g = g b\n\
         swap : (A B : Set) → A ∨ B → B ∨ A\n\
         swap A B x = ?\n"
      in
      let found = texts (search source) in
      require
        (List.mem "elim A B (B ∨ A) x inr inl" found)
        (String.concat ", " found));
  it "should report a step budget or an interrupt as exhausted" (fun () ->
      let source = nat ^ "f : Nat → Nat\nf n = ?\n" in
      let limits = { Synth.default_limits with max_steps = 2 } in
      require (search ~limits source).exhausted "two steps sufficed";
      let polls = ref 0 in
      let interrupt () =
        incr polls;
        true
      in
      let outcome =
        search
          ~limits:{ Synth.default_limits with max_cost = 100 }
          ~interrupt source
      in
      require (outcome.exhausted || !polls = 0) "an interrupt was ignored");
  it "should reject negative limits" (fun () ->
      invalid_argument (fun () ->
          ignore
            (search
               ~limits:{ Synth.default_limits with max_steps = -1 }
               "x : Set₁\nx = ?\n")))

let () =
  describe "candidate limits" @@ fun it ->
  it "should bound the number of distinct proposals" (fun () ->
      let text = "data B : Set where\n  base : B\nf : B → B\nf x = ?" in
      let source = Source.of_string text in
      let offset = String.length text - 1 in
      let search max_candidates =
        let limits = { Synth.default_limits with max_candidates } in
        match Fill.run ~limits ~check:(Fill.checker ()) source ~offset with
        | Error diagnostic -> Test.fail diagnostic.message
        | Ok result ->
            ( result.proposed,
              List.map (fun (f : Fill.fill) -> f.replacement) result.fills
              |> List.sort String.compare )
      in
      assert_eq ~expected:(0, []) (search 0);
      assert_eq ~expected:(1, [ "x" ]) (search 1);
      assert_eq ~expected:(2, [ "base"; "x" ]) (search 2))
