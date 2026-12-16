let describe, require, fail = Test.(describe, require, fail)

let equal_int, equal_string, assert_eq =
  Test.(equal_int, equal_string, assert_eq)

let nat =
  "data Nat : Set where\n\
  \  zero : Nat\n\
  \  suc : Nat → Nat\n\
   data _≡_ {A : Set} (x : A) : A → Set where\n\
  \  refl : x ≡ x\n"

let () =
  describe "fill" @@ fun it ->
  (* Fill the last goal of [text], with every check the default [Check.run]. *)
  let run ?limits ?max_rechecks text =
    let source = Source.of_string text in
    let offset = String.length text - 1 in
    let offset =
      let rec back index =
        if index < 0 then fail "no goal in the test source"
        else if text.[index] = '?' then index
        else back (index - 1)
      in
      back offset
    in
    Fill.run ?limits ?max_rechecks ~check:(Fill.checker ()) source ~offset
  in
  let fills text =
    match run text with
    | Ok result ->
        List.map (fun (fill : Fill.fill) -> fill.replacement) result.fills
    | Error diagnostic -> fail diagnostic.message
  in
  let first text =
    match run text with
    | Ok { fills = fill :: _; _ } -> fill.replacement
    | Ok result ->
        Test.failf "expected a checked fill: %d proposed, %d steps%s; %s"
          result.proposed result.search_steps
          (if result.exhausted then ", exhausted" else "")
          (String.concat "; "
             (List.map
                (fun (rejection : Fill.rejection) ->
                  rejection.candidate ^ ": " ^ rejection.reason)
                result.rejected))
    | Error diagnostic -> fail diagnostic.message
  in
  it "should fill an identity by introduction and assumption" (fun () ->
      equal_string ~expected:"λ A x → x"
        (first "id : (A : Set) → A → A\nid = ?\n"));
  it "should rank a local before a constructor application" (fun () ->
      let found = fills (nat ^ "f : Nat → Nat\nf n = ?\n") in
      equal_string ~expected:"n" (List.hd found);
      require (List.mem "zero" found) "zero is a fill";
      require (List.mem "suc n" found) "suc n is a fill");
  it "should apply a lemma whose result type has the goal's head" (fun () ->
      let source =
        nat
        ^ "sym : {A : Set} {x y : A} → x ≡ y → y ≡ x\n\
           sym refl = refl\n\
           flip : (n m : Nat) → n ≡ m → m ≡ n\n\
           flip n m p = ?\n"
      in
      equal_string ~expected:"sym p" (first source));
  it "should build a record from projections of a local" (fun () ->
      let source =
        "record Pair (A B : Set) : Set where\n\
        \  field\n\
        \    fst : A\n\
        \    snd : B\n\
         open Pair\n\
         swap : {A B : Set} → Pair A B → Pair B A\n\
         swap p = ?\n"
      in
      equal_string ~expected:"record { fst = snd p ; snd = fst p }"
        (first source));
  it "should refute an empty domain with an absurd lambda" (fun () ->
      let source = nat ^ "data ⊥ : Set where\nelim : ⊥ → Nat\nelim = ?\n" in
      equal_string ~expected:"λ ()" (first source));
  it "should parenthesize a fill in argument position" (fun () ->
      let found = fills (nat ^ "two : Nat\ntwo = suc ?\n") in
      equal_string ~expected:"zero" (List.hd found);
      require (List.mem "(suc zero)" found) "an argument is parenthesized");
  it "should offer nothing for an uninhabited goal" (fun () ->
      match run "bad : (A : Set) → A\nbad = ?\n" with
      | Ok result ->
          equal_int ~expected:0 (List.length result.fills);
          require (not result.exhausted) "the bounded search completed"
      | Error diagnostic -> fail diagnostic.message);
  it "should keep other goals opaque and distinct" (fun () ->
      (* Were the two goals the same value, [refl] would check. *)
      let goals = nat ^ "a : Nat\na = ?\nb : Nat\nb = ?\n" in
      equal_string ~expected:"refl" (first (goals ^ "same : a ≡ a\nsame = ?\n"));
      match run (goals ^ "same : a ≡ b\nsame = ?\n") with
      | Ok result ->
          require
            (not
               (List.exists
                  (fun (fill : Fill.fill) -> fill.expression = "refl")
                  result.fills))
            "two open goals were treated as equal"
      | Error diagnostic -> fail diagnostic.message);
  it "should check a goal after earlier goals" (fun () ->
      equal_string ~expected:"zero"
        (first (nat ^ "a : Nat\na = ?\nb : Nat\nb = ?\n")));
  it "should reject every proposal the checker refuses" (fun () ->
      (* [f] is not structurally recursive on [n] in [f n]. *)
      match run (nat ^ "f : Nat → Nat\nf zero = zero\nf (suc n) = f ?\n") with
      | Ok result ->
          List.iter
            (fun (fill : Fill.fill) ->
              let text =
                nat ^ "f : Nat → Nat\nf zero = zero\nf (suc n) = f "
                ^ fill.replacement ^ "\n"
              in
              require
                (Result.is_ok (Check.run (Source.of_string text)))
                ("an offered fill does not check: " ^ fill.replacement))
            result.fills;
          require (result.fills <> []) "n is a fill"
      | Error diagnostic -> fail diagnostic.message);
  it "should read hints from the goal, and Agda's options are no hints"
    (fun () ->
      let tokens =
        Result.get_ok
          (Check.scan (Source.of_string "a = {! ∨-e -c -s 2 ⊥-e !}\n"))
      in
      let goal = List.hd (Fill.goals tokens) in
      assert_eq ~expected:[ "∨-e"; "⊥-e" ] (Fill.hints tokens goal));
  it "should prefer a hinted lemma that fits every goal" (fun () ->
      let source =
        nat
        ^ "data ⊥ : Set where\n\
           ⊥-e : (A : Set) → ⊥ → A\n\
           ⊥-e A ()\n\
           f : ⊥ → Nat\n\
           f b = {! ⊥-e !}\n"
      in
      let offset = String.length source - 6 in
      match
        Fill.run ~check:(Fill.checker ()) (Source.of_string source) ~offset
      with
      | Ok result ->
          require
            (List.exists
               (fun (fill : Fill.fill) -> fill.expression = "⊥-e Nat b")
               result.fills)
            "the hinted lemma is a fill"
      | Error diagnostic -> fail diagnostic.message);
  it "should apply a recursive call to what its computed type takes" (fun () ->
      let source =
        nat
        ^ "data Ty : Set where\n\
          \  nat : Ty\n\
          \  arr : Ty → Ty → Ty\n\
           El : Ty → Set\n\
           El nat = Nat\n\
           El (arr a b) = El a → El b\n\
           data Tm : Ty → Set where\n\
          \  lit : Nat → Tm nat\n\
          \  app : ∀ {a b} → Tm (arr a b) → Tm a → Tm b\n\
           ev : ∀ {a} → Tm a → El a\n\
           ev (lit n) = n\n\
           ev (app f x) = ?\n"
      in
      equal_string ~expected:"ev f (ev x)" (first source));
  it "should check a fill in its declaration when a later one fails" (fun () ->
      let text = nat ^ "f : Nat → Nat\nf n = ?\nbad : Nat\nbad = undefined\n" in
      let offset = String.index text '?' in
      match
        Fill.run ~check:(Fill.checker ()) (Source.of_string text) ~offset
      with
      | Ok { fills = fill :: _; _ } -> (
          equal_string ~expected:"n" fill.expression;
          match fill.scope with
          | Fill.Declaration diagnostic ->
              require (diagnostic.start > offset) "the error is after the goal"
          | Fill.Document -> fail "the document does not check")
      | Ok _ -> fail "no fill"
      | Error diagnostic -> fail diagnostic.message);
  it "should refuse a fill when its own declaration fails" (fun () ->
      let text =
        nat
        ^ "f : Nat → Nat\n\
           f zero = ?\n\
           f (suc n) = undefined\n\
           g : Nat\n\
           g = zero\n"
      in
      let offset = String.index text '?' in
      match
        Fill.run ~check:(Fill.checker ()) (Source.of_string text) ~offset
      with
      | Ok result -> equal_int ~expected:0 (List.length result.fills)
      | Error diagnostic -> fail diagnostic.message);
  it "should report an exhausted search budget" (fun () ->
      let limits = { Synth.default_limits with max_steps = 1 } in
      match run ~limits (nat ^ "f : Nat → Nat\nf n = ?\n") with
      | Ok result -> require result.exhausted "a 1-step search completed"
      | Error diagnostic -> fail diagnostic.message);
  it "should bound the candidates it checks again" (fun () ->
      match run ~max_rechecks:1 (nat ^ "f : Nat → Nat\nf n = ?\n") with
      | Ok result ->
          equal_int ~expected:1 (List.length result.fills);
          require result.exhausted "unchecked proposals remain"
      | Error diagnostic -> fail diagnostic.message);
  it "should refuse a position outside every goal" (fun () ->
      match
        Fill.run ~check:(Fill.checker ())
          (Source.of_string "x : Set₁\nx = Set\n")
          ~offset:0
      with
      | Error diagnostic ->
          equal_string ~expected:"no goal at this position" diagnostic.message
      | Ok _ -> fail "a fill without a goal");
  it "should list goals in source order" (fun () ->
      let tokens =
        Result.get_ok
          (Check.scan (Source.of_string "a = ?\nb = {! x !}\nc = ?\n"))
      in
      assert_eq ~expected:[ 4; 10; 22 ]
        (List.map (fun (goal : Fill.goal) -> goal.start) (Fill.goals tokens)))

let () =
  describe "fill texts" @@ fun it ->
  it "should keep only proposals the checker accepts" (fun () ->
      let text =
        "data Nat : Set where\n\
        \  zero : Nat\n\
        \  suc : Nat → Nat\n\
         f : Nat → Nat\n\
         f n = suc ?\n"
      in
      let offset = String.length text - 2 in
      match
        Fill.check_texts ~check:(Fill.checker ()) (Source.of_string text)
          ~offset
          [ "n"; "Set"; "suc n"; "(suc zero)"; "undefined" ]
      with
      | Ok result ->
          Test.assert_eq
            ~expected:[ "n"; "(suc n)"; "(suc zero)" ]
            (List.map (fun (fill : Fill.fill) -> fill.replacement) result.fills);
          Test.assert_eq ~expected:[ "Set"; "undefined" ]
            (List.map
               (fun (rejection : Fill.rejection) -> rejection.candidate)
               result.rejected)
      | Error diagnostic -> Test.fail diagnostic.message)
