let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let cells, install, naturals, numeral, normal =
  Eval_fixture_test.(cells, install, naturals, numeral, normal)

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
      read None (Term.Meta id));
  it "should ensure that literals are the canonical naturals" (fun () ->
      let st = Term.create () in
      let _, zero, suc, plus = naturals st in
      Term.bind_naturals st ~zero ~suc;
      require
        (normal st (numeral zero suc 3) = Term.Lit (Term.Nat 3))
        "constructors did not fold";
      require
        (normal st
           (Term.App
              ( Term.App (Term.Def plus, Term.Lit (Term.Nat 2)),
                numeral zero suc 3 ))
        = Term.Lit (Term.Nat 5))
        "the clauses do not compute on literals";
      (match (Term.global st plus).Term.definition with
      | Term.Function fn -> fn.Term.builtin <- Some Term.Nat_plus
      | _ -> fail "not a function");
      require
        (normal st
           (Term.App
              ( Term.App (Term.Def plus, Term.Lit (Term.Nat 1_000_000)),
                Term.Lit (Term.Nat 1_000_000) ))
        = Term.Lit (Term.Nat 2_000_000))
        "the literal fast path disagrees";
      (* 2^128 - 1 plus one leaves the old 128-bit range exactly. *)
      let past_128 =
        Term.natural_result (Term.Wide.of_digits ~radix:16 (String.make 32 'f'))
      in
      require
        (normal st
           (Term.App
              ( Term.App (Term.Def plus, Term.Lit past_128),
                Term.Lit (Term.Nat 1) ))
        = Term.Lit
            (Term.natural_result
               (Term.Wide.of_digits ~radix:16 ("1" ^ String.make 32 '0'))))
        "a sum past 2^128 is not exact";
      let largest =
        Term.natural_result
          (Term.Wide.of_digits ~radix:16
             (String.make (2 * Term.Wide.max_bytes) 'f'))
      in
      raises ~expected:"literal overflow"
        ~matches:(function
          | Term.Resource_exhausted Term.Literal -> true | _ -> false)
        (fun () ->
          ignore
            (Eval.eval st []
               (Term.App
                  ( Term.App (Term.Def plus, Term.Lit largest),
                    Term.Lit (Term.Nat 1) )))));
  it "should expose one successor of an open literal sum on demand" (fun () ->
      let st = Term.create ~max_depth:16 ~max_steps:256 () in
      let _, zero, suc, plus = naturals st in
      Term.bind_naturals st ~zero ~suc;
      (match (Term.global st plus).Term.definition with
      | Term.Function fn -> fn.Term.builtin <- Some Term.Nat_plus
      | _ -> fail "not a function");
      let sum n =
        Term.App (Term.App (Term.Def plus, Term.Lit (Term.Nat n)), Term.Var 0)
      in
      let term = sum 1_000_000_000 in
      let value = Eval.eval st (cells [ Term.VRigid (0, []) ]) term in
      assert_eq ~expected:term (Eval.quote st 1 value);
      (match Eval.force st value with
      | Term.VCon (head, [ tail ]) ->
          let tail = Eval.force_operand st tail in
          equal_int ~expected:suc head;
          assert_eq ~expected:(sum 999_999_999) (Eval.quote st 1 tail)
      | _ -> fail "the leading successor did not reduce");
      assert_eq ~expected:(Term.VLit (Term.Nat 1_000_000_007))
        (Eval.eval st
           (cells [ Term.VLit (Term.Nat 7) ])
           (Eval.quote st 1 value));
      st.Term.fuel <- 0;
      raises ~expected:"successor step"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Eval.force st value)));
  it "should keep right-recursive addition blocked on its open argument"
    (fun () ->
      let st = Term.create ~max_depth:16 ~max_steps:256 () in
      let nat, zero, suc, plus = naturals st in
      Term.bind_naturals st ~zero ~suc;
      (match (Term.global st plus).Term.definition with
      | Term.Function fn -> fn.Term.builtin <- Some Term.Nat_plus
      | _ -> fail "not a function");
      let recursive =
        Term.App (Term.App (Term.Def plus, Term.Var 2), Term.Var 0)
      in
      install st plus
        (Term.Bind
           (Term.Bind
              (Term.Split
                 {
                   slot = 1;
                   data = nat;
                   index_refinements = None;
                   branches =
                     [:
                       Some (0, Term.Body (Term.Var 1));
                       Some (1, Term.Body (Term.App (Term.Con suc, recursive)));
                     :];
                 })));
      let term =
        Term.App
          ( Term.App (Term.Def plus, Term.Lit (Term.Nat 1_000_000_000)),
            Term.Var 0 )
      in
      match
        Eval.force st (Eval.eval st (cells [ Term.VRigid (0, []) ]) term)
      with
      | Term.VBlocked (head, _, blocker) ->
          equal_int ~expected:plus head;
          equal_int ~expected:Term.rigid blocker
      | _ -> fail "exposed a successor on the wrong argument")
