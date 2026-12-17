let require, equal_int, raises, assert_eq =
  Test.(require, equal_int, raises, assert_eq)

let cells, set, transport_fixture =
  Eval_fixture_test.(cells, set, transport_fixture)

let register it =
  it "should defer the checked Pi in a dependent pair filler" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, id = transport_fixture st in
        let p = Term.explicit "i" in
        let point = Term.VRigid (1, []) in
        let zero = Term.VDef (names.endpoints.zero, []) in
        let one = Term.VDef (names.endpoints.one, []) in
        let level = Eval.Fields.constant_line Term.zero_level in
        let base = Eval.eval st [] (Term.Lam (p, Term.Var 0)) in
        let fill op fn =
          let at = Term.App (Term.App (Term.Def op, Term.Var 1), Term.Var 0) in
          let env = cells [ point; level; fn; base; zero ] in
          Term.VLam (p, { Term.env; body = Term.App (Term.Var 3, at) })
        in
        let close term = Term.VLam (p, { Term.env = []; body = term }) in
        let along body = fill names.endpoints.min (close body) in
        let pi b = Term.Pi (b, Term.Var 0, set) in
        let apply fn = Term.App (fn, Term.Def names.interval) in
        let beta b = apply (Term.Lam (p, pi b)) in
        let exercise levels =
          let binder = { (Term.explicit "x") with transport_levels = levels } in
          let family = along (beta binder) in
          let args = [ level; family; zero; base ] in
          let move st face =
            Eval.transport st id names level family face base []
              [ level; family; face; base ]
          in
          let before = st.fuel in
          let fast = move st zero in
          let spent = before - st.fuel in
          let before = st.fuel in
          let full =
            Eval.Transport.transport_open_line Eval.engine st id names ~level
              ~source:family ~family ~face:zero ~base ~rest:[] args
          in
          require
            (spent < before - st.fuel)
            "opened the type before application";
          assert_eq ~expected:full fast;
          (match fast with
          | Term.VLam (b, _) -> require (b == binder) "lost the checked binder"
          | _ -> Test.fail "expected suspended function");
          assert_eq ~expected:base (move st one);
          List.iter
            (fun x ->
              let applied =
                Eval.transport st id names level family zero base [ x ]
                  (args @ [ x ])
              in
              assert_eq ~expected:applied (Eval.apply st fast x);
              assert_eq ~expected:x applied)
            [ zero; one; point ];
          let limited = Term.fork st ~fuel:(spent - 1) in
          raises ~expected:"filler budget"
            ~matches:(function
              | Term.Resource_exhausted Term.Steps -> true | _ -> false)
            (fun () -> ignore (move limited zero))
        in
        exercise (Term.Closed_levels (0, 0));
        exercise
          (Term.Open_levels (Term.Def Term.level_zero, Term.Def Term.level_zero));
        let known =
          { p with Term.transport_levels = Term.Closed_levels (0, 0) }
        in
        let good = along (beta known) in
        let decline family rest =
          match Eval.Transport.delayed_binder st names family rest with
          | Null -> ()
          | This _ -> Test.fail "unexpected delayed function"
        in
        decline good [ point ];
        decline (fill names.endpoints.max (close (beta known))) [];
        decline (along (beta p)) [];
        decline (along (Term.Lam (p, pi known))) [];
        decline (along (apply (beta known))) [];
        decline (along (Term.Var 0)) [];
        decline (fill names.endpoints.min point) [];
        decline
          (along
             (List.fold_left
                (fun body _ -> apply (Term.Lam (p, body)))
                (beta known) (List.init 64 Fun.id)))
          [];
        Eval.with_operand_capture st ~quotation:Term.erased ~return:None
          (fun () -> decline good []);
        st.call_inference <- Term.Lossy;
        decline good [];
        st.call_inference <- Term.Marked Term.Inference_ids.empty;
        decline good [];
        st.call_inference <- Term.Unique;
        st.rewriting <-
          { Term.no_rewriting with heads = [: id :]; rules = [: [] :] };
        decline good [];
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ])
