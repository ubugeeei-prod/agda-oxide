let require, assert_eq = Test.(require, assert_eq)

let set, add, install, function_, datatype, complete =
  Eval_fixture_test.(set, add, install, function_, datatype, complete)

let naturals, numeral = Eval_fixture_test.(naturals, numeral)

(* A unit type [T] with its constructor [tt], and [walk : ℕ → T], which
   recurses through its argument before returning [tt]. *)
let unit_walk st =
  let nat, zero, suc, _ = naturals st in
  let unit = add st "T" set (datatype ()) in
  let tt =
    add st "tt" (Term.Def unit)
      (Term.Constructor
         {
           Term.datatype = unit;
           Term.ordinal = 0;
           Term.parameters = 0;
           Term.fields = 0;
           Term.index_fields = None;
         })
  in
  complete st unit [| tt |] [||];
  let walk =
    add st "walk"
      (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def unit))
      (function_ ())
  in
  install st walk
    (Term.Bind
       (Term.Split
          {
            slot = 0;
            data = nat;
            index_refinements = None;
            branches =
              [:
                Some (0, Term.Body (Term.Con tt));
                Some (1, Term.Body (Term.App (Term.Def walk, Term.Var 0)));
              :];
          }));
  (zero, suc, tt, walk)

let cost st term =
  let before = Term.remaining_steps st in
  let value = Eval.eval st [] term in
  (value, before - Term.remaining_steps st)

let register it =
  it "should skip a checked closed call whose result has one constructor"
    (fun () ->
      let st = Term.create ~max_depth:100_000 ~max_steps:10_000_000 () in
      let zero, suc, tt, walk = unit_walk st in
      let call = Term.App (Term.Def walk, numeral zero suc 2_000) in
      let unchecked, slow = cost st call in
      assert_eq ~expected:(Term.VCon (tt, [])) unchecked;
      Eval.record_checked st walk;
      let checked, fast = cost st call in
      assert_eq ~expected:(Term.VCon (tt, [])) checked;
      require (slow > 2_000) "the unchecked call recursed";
      require (fast < 50) "the checked call ran");
  it "should evaluate a call whose argument is a variable" (fun () ->
      let st = Term.create ~max_depth:100_000 ~max_steps:10_000_000 () in
      let _, _, _, walk = unit_walk st in
      Eval.record_checked st walk;
      match
        Eval.eval st
          [ { Term.operand_raw = Term.VRigid (0, []) } ]
          (Term.App (Term.Def walk, Term.Var 0))
      with
      | Term.VCon _ -> Test.fail "a rigid argument reduced to the constructor"
      | _ -> ());
  it "should evaluate a call that reaches a postulate" (fun () ->
      let st = Term.create ~max_depth:100_000 ~max_steps:10_000_000 () in
      let _, _, tt, _ = unit_walk st in
      let unit = (Term.constructor_info st tt).Term.datatype in
      let axiom = add st "axiom" (Term.Def unit) Term.Axiom in
      let through = add st "through" (Term.Def unit) (function_ ()) in
      install st through (Term.Body (Term.Def axiom));
      Eval.record_checked st through;
      match Eval.eval st [] (Term.Def through) with
      | Term.VCon _ -> Test.fail "a postulate reduced to the constructor"
      | _ -> ());
  it "should evaluate a call that reaches a sealed definition" (fun () ->
      let st = Term.create ~max_depth:100_000 ~max_steps:10_000_000 () in
      let zero, suc, tt, walk = unit_walk st in
      let unit = (Term.constructor_info st tt).Term.datatype in
      let nat =
        match (Term.global st walk).Term.type_ with
        | Term.Pi (_, domain, _) -> domain
        | _ -> Test.fail "walk takes a natural"
      in
      let again =
        add st "again"
          (Term.Pi (Term.explicit "n", nat, Term.Def unit))
          (function_ ())
      in
      install st again
        (Term.Bind (Term.Body (Term.App (Term.Def walk, Term.Var 0))));
      Eval.record_checked st walk;
      Eval.record_checked st again;
      let call = Term.App (Term.Def again, numeral zero suc 5) in
      assert_eq ~expected:(Term.VCon (tt, [])) (Eval.eval st [] call);
      (* Sealing withholds the clauses and starts a new epoch. *)
      let walk_global = Term.global st walk in
      (match walk_global.Term.definition with
      | Term.Function fn -> fn.Term.tree <- None
      | _ -> ());
      walk_global.sealed <- true;
      Term.withhold_definitions st;
      match Eval.eval st [] call with
      | Term.VCon _ -> Test.fail "a sealed call reduced to the constructor"
      | _ -> ())
