let equal_int, assert_eq = Test.(equal_int, assert_eq)
let naturals, function_of = Unify_fixture_test.(naturals, function_of)
let on_nat, variable = Unify_fixture_test.(on_nat, variable)

(* [f zero = zero] and [f (suc n) = suc (suc n)]. *)
let raised st =
  let nat, zero, suc = naturals st in
  let successor n = Term.App (Term.Con suc, n) in
  let type_ = Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat) in
  let tree =
    on_nat nat (Term.Body (Term.Con zero))
      (Term.Body (successor (successor (Term.Var 0))))
  in
  let id = function_of st "raised" type_ tree in
  let apply value = Eval.apply_global st id [ value ] in
  let suc value = Term.VCon (suc, [ { Term.operand_raw = value } ]) in
  (apply, Term.VCon (zero, []), suc)

let register it =
  it "should solve an argument by the pattern of the only possible clause"
    (fun () ->
      let st = Term.create () in
      let apply, zero, suc = raised st in
      let n = variable 0 in
      let solve result expected =
        let hole = Term.VFlex (Term.fresh_meta st, Term.spine_of [ n ]) in
        Unify.equate st 1 (apply hole) result;
        assert_eq ~expected:true (Unify.convertible st 1 hole expected);
        assert_eq ~expected:[] (Term.postponed st)
      in
      solve zero zero;
      solve (suc (suc n)) (suc n);
      solve (suc (suc zero)) (suc zero));
  it "should undo the assignments of a clause that cannot give the result"
    (fun () ->
      let st = Term.create () in
      let apply, zero, suc = raised st in
      let meta = Term.fresh_meta st in
      let call = apply (Term.VFlex (meta, [])) in
      assert_eq ~expected:Unify.Different
        (Unify.probe_equate st 0 call (suc zero));
      assert_eq ~expected:false (Term.meta_solved st meta);
      equal_int ~expected:0 (Term.solved_count st);
      equal_int ~expected:1 (Term.meta_count st);
      equal_int ~expected:0 st.inversion_depth)
