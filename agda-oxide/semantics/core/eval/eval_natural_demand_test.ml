let equal_int, raises, assert_eq = Test.(equal_int, raises, assert_eq)
let install, naturals, normal = Eval_fixture_test.(install, naturals, normal)

let register it =
  let wide = Term.natural_add (Term.Nat max_int) (Term.Nat 1) in
  (* [carry 3 (n , n + 0)] passes the pair down three calls. Addition
     has no builtin here and splits on the wide argument. *)
  let carried st field =
    let add, function_, set, glue_fixture =
      Eval_fixture_test.(add, function_, set, glue_fixture)
    in
    let nat, zero, suc, plus = naturals st in
    Term.bind_naturals st ~zero ~suc;
    let _, pair, kit = glue_fixture st in
    let carry = add st "carry" set (function_ ()) in
    let outer = add st "outer" set (function_ ()) in
    let call id a b = Term.App (Term.App (Term.Def id, a), b) in
    let projection = if field = 0 then kit.Term.fst else kit.snd in
    install st carry
      (Term.Bind
         (Term.Bind
            (Term.Split
               {
                 slot = 0;
                 data = nat;
                 index_refinements = None;
                 branches =
                   [:
                     Some
                       (0, Term.Body (Term.Proj (Term.Var 0, field, projection)));
                     Some (1, Term.Body (call carry (Term.Var 0) (Term.Var 1)));
                   :];
               })));
    let sum = call plus (Term.Var 0) (Term.Lit (Term.Nat 0)) in
    let record = Term.App (Term.App (Term.Con pair, Term.Var 0), sum) in
    install st outer
      (Term.Bind (Term.Body (call carry (Term.Lit (Term.Nat 3)) record)));
    Term.App (Term.Def outer, Term.Lit wide)
  in
  it "should project a wide witness without forcing its threaded proof"
    (fun () ->
      List.iter
        (fun eval_mode ->
          let st = Term.create ~eval_mode ~max_steps:1_000 ~max_depth:32 () in
          let term = carried st 0 in
          assert_eq ~expected:(Term.Lit wide) (normal st term);
          equal_int ~expected:0 (Term.depth st))
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should still charge the recursion of the selected field" (fun () ->
      let st = Term.create ~max_steps:5_000 ~max_depth:32 () in
      let term = carried st 1 in
      raises ~expected:"selected recursive field"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> ignore (normal st term)));
  it "should fall back on a neutral and reread solutions on later calls"
    (fun () ->
      let st = Term.create () in
      let id = Term.fresh_meta st in
      let outer =
        Eval_fixture_test.add st "outer" Eval_fixture_test.set
          (Eval_fixture_test.function_ ())
      in
      let identity = Term.Lam (Term.explicit "x", Term.Var 0) in
      install st outer
        (Term.Bind (Term.Body (Term.App (identity, Term.Meta id))));
      let call = Term.App (Term.Def outer, Term.Lit wide) in
      let read solution expected =
        st.Term.metas.(id).Term.solution <- solution;
        assert_eq ~expected (normal st call);
        equal_int ~expected:0 (Term.depth st)
      in
      read None (Term.Meta id);
      read (Some (Term.VLit wide)) (Term.Lit wide);
      read None (Term.Meta id))
