let require, equal_string, fail = Test.(require, equal_string, fail)

open Core

let () =
  Test.describe "kernel" @@ fun it ->
  (* Candidate terms for goals reach the kernel checker; a goal is filled only
   when the checker accepts the candidate's type. *)
  let propose candidate text =
    let solve goal _ = candidate goal in
    match Check.run ~solve (Source.of_string text) with
    | Ok _ -> true
    | Error diagnostic ->
        equal_string ~expected:"unsolved goal" diagnostic.message;
        false
  in

  let variable index _ = Some (Var index) in

  let nat = "data N : Set where\n  z : N\n  s : N → N\n" in
  let z = Con (Check.Hir.first_definition + 1) in
  let s = Con (Check.Hir.first_definition + 2) in

  let a_variable_of_the_goal's_type_is_accepted () =
    require (propose (variable 0) "f : (A : Set) → A → A\nf A x = ?\n") "x : A";
    require
      (not (propose (variable 1) "f : (A : Set) → A → A\nf A x = ?\n"))
      "A : A";
    require
      (not (propose (variable 5) "f : (A : Set) → A → A\nf A x = ?\n"))
      "an unbound variable"
  in
  it "should ensure that a variable of the goal's type is accepted"
    a_variable_of_the_goal's_type_is_accepted;
  it "should ensure that lambdas are checked against function types" (fun () ->
      let identity _ = Some (Lam (Core.explicit "y", Var 0)) in
      require (propose identity "f : (A : Set) → A → A\nf A = ?\n") "λ y → y";
      let constant _ = Some (Lam (Core.explicit "y", Var 1)) in
      require
        (not (propose constant "f : (A : Set) → A → A\nf A = ?\n"))
        "a lambda returning a type";
      require (not (propose identity "f : Set₁\nf = ?\n")) "a lambda at a sort");
  it "should ensure that constructors take their parameters from the goal"
    (fun () ->
      let zero _ = Some z in
      let one _ = Some (App (s, z)) in
      let ill _ = Some (App (s, s)) in
      require (propose zero (nat ^ "x : N\nx = ?\n")) "z : N";
      require (propose one (nat ^ "x : N\nx = ?\n")) "s z : N";
      require (not (propose ill (nat ^ "x : N\nx = ?\n"))) "s s : N";
      require (not (propose zero (nat ^ "x : Set\nx = ?\n"))) "z : Set";
      (* An under-applied constructor is a function. *)
      let successor _ = Some s in
      require (propose successor (nat ^ "x : N → N\nx = ?\n")) "s : N → N";
      require (not (propose zero (nat ^ "x : N → N\nx = ?\n"))) "z : N → N");
  it "should ensure that applications and sorts are inferred" (fun () ->
      let applied _ = Some (App (Var 1, Var 0)) in
      require
        (propose applied "f : (A : Set) (g : A → A) (x : A) → A\nf A g x = ?\n")
        "g x : A";
      let misapplied _ = Some (App (Var 0, Var 1)) in
      require
        (not
           (propose misapplied
              "f : (A : Set) (g : A → A) (x : A) → A\nf A g x = ?\n"))
        "x g";
      let universe _ = Some (Sort (Universe (Def level_zero))) in
      require (propose universe "u : Set₁\nu = ?\n") "Set : Set₁";
      require (not (propose universe "u : Set\nu = ?\n")) "Set : Set";
      let arrow _ = Some (Pi (Core.explicit "_", Var 0, Var 1)) in
      require (propose arrow "t : (A : Set) → Set\nt A = ?\n") "A → A : Set";
      require (not (propose arrow "t : (A : Set) → A\nt A = ?\n")) "A → A : A");
  it "should check a path body and both endpoints of a proposed lambda"
    (fun () ->
      let path endpoints body =
        let candidate _ = Some (Lam (explicit "i", body)) in
        propose candidate
          ("{-# OPTIONS --cubical #-}\nopen import Agda.Builtin.Cubical.Path\n"
         ^ "p : (A : Set) (x y : A) → " ^ endpoints ^ "\np A x y = ?\n")
      in
      (* Under i the context, newest first, is i, y, x, A. *)
      require (path "x ≡ x" (Var 2)) "constant path at x";
      require (not (path "y ≡ x" (Var 2))) "wrong left endpoint";
      require (not (path "x ≡ y" (Var 2))) "wrong right endpoint";
      require (not (path "x ≡ x" (Var 0))) "interval as a path body of type A");
  it "should match a path constructor to its higher inductive family" (fun () ->
      let circle =
        "{-# OPTIONS --cubical #-}\n\
         open import Agda.Builtin.Cubical.Path\n\
         data S¹ : Set where\n\
        \  base : S¹\n\
        \  loop : base ≡ base\n\
         data Point : Set where\n\
        \  pt : Point\n"
      in
      let check target =
        propose
          (fun goal ->
            let core = goal.goal_core in
            let rec loop id =
              if id = global_count core then fail "missing loop constructor"
              else if String.ends_with ~suffix:".loop" (global core id).name
              then Some (Con id)
              else loop (id + 1)
            in
            loop 0)
          (circle ^ "p : " ^ target ^ "\np = ?\n")
      in
      require (check "base ≡ base") "circle loop";
      require (not (check "pt ≡ pt")) "loop in another family";
      require (not (check "Point")) "loop as a point");
  it "should assign each proposed sort its own successor" (fun () ->
      List.iter
        (fun (option, sort, expected, wrong) ->
          let candidate _ = Some (Sort sort) in
          let check target =
            propose candidate
              (Printf.sprintf
                 "{-# OPTIONS %s #-}\n\
                  open import Agda.Primitive\n\
                  u : %s\n\
                  u = ?\n"
                 option target)
          in
          require (check expected) expected;
          require (not (check wrong)) wrong)
        [
          ("--two-level", Strict (Def level_zero), "SSet₁", "Set₁");
          ("--two-level", Strict_omega 0, "SSetω₁", "Setω₁");
          ("--sized-types", Size_universe, "Setω", "Set₁");
          ("--two-level --cubical", Interval_universe, "SSet₁", "Set₁");
          ("--level-universe", Level_universe, "Set₁", "Set");
        ]);
  it "should check proposed literals against their registered builtin types"
    (fun () ->
      List.iter
        (fun (module_, type_, literal) ->
          let candidate _ = Some (Lit literal) in
          require
            (not (propose candidate "answer : Set₁\nanswer = ?\n"))
            "accepted a literal without its builtin type";
          let source =
            Printf.sprintf
              "open import Agda.Builtin.%s\nanswer : %s\nanswer = ?\n" module_
              type_
          in
          require (propose candidate source)
            "the builtin literal did not fill its goal")
        [
          ("Nat", "Nat", Nat 0);
          ("String", "String", text "abc");
          ("Char", "Char", Character 0x41);
          ("Word", "Word64", Word { high = 1; low = 0 });
          ("Reflection", "Name", Name (Defined_name level_type));
          ("Reflection", "Meta", Metavariable 0);
        ]);
  it
    "should refuse ill-scoped variables and ill-formed eliminations from a \
     solver" (fun () ->
      let reject text term =
        require
          (not (propose (fun _ -> Some term) text))
          "an ill-typed proposal filled its goal"
      in
      let identity = "id : (A : Set) → A → A\nid A x = ?\n" in
      reject identity (Var (-1));
      reject identity (Proj (Var 0, 0, 0));
      reject "{-# OPTIONS --level-universe #-}\nf : (A : Set) → Set\nf A = ?\n"
        (Pi (explicit "_", Var 0, Def level_type));
      reject "answer : Set₁\nanswer = ?\n" (Sort (Omega 0));
      let local = nat ^ "answer : N\nanswer = ?\n" in
      reject local (App (z, z));
      reject local (Proj (App (s, z), 0, 0));
      reject (nat ^ "answer : N → N\nanswer = ?\n") (App (z, z));
      reject (nat ^ "answer : N → Set₁\nanswer = ?\n") s;
      reject "open import Agda.Builtin.Nat\nanswer : Set₁\nanswer = ?\n"
        (Pi (explicit "_", Lit (Nat 0), Sort (Universe (Def level_zero)))));
  it "should ensure that a goal without a candidate stays unsolved" (fun () ->
      require (not (propose (fun _ -> None) "x : Set₁\nx = ?\n")) "no candidate";
      match Check.run (Source.of_string "x : Set₁\nx = ?\n") with
      | Error diagnostic ->
          equal_string ~expected:"unsolved goal" diagnostic.message
      | Ok _ -> fail "a goal checked without a solver")
