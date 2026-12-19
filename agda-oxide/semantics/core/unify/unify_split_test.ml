let assert_eq = Test.assert_eq
let variable = Unify_fixture_test.variable

let register it =
  it "should apply the split to each wall at its own point and witness"
    (fun () ->
      let st = Term.create ~max_steps:10_000 () in
      let walls = Unify.Split.map_sides st (variable 0) (variable 1) in
      let observe point proof =
        Eval.quote st 4
          (Eval.apply st
             (Eval.apply st walls (variable point))
             (variable proof))
      in
      let open Term in
      assert_eq
        ~expected:(App (Var 3, App (App (Var 2, Var 1), Var 0)))
        (observe 2 3);
      assert_eq
        ~expected:(App (Var 3, App (App (Var 2, Var 0), Var 1)))
        (observe 3 2))
