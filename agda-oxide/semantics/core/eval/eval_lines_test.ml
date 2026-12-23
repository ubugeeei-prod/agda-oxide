let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let cells, set, add, datatype, complete =
  Eval_fixture_test.(cells, set, add, datatype, complete)

let naturals, transport_fixture = Eval_fixture_test.(naturals, transport_fixture)

let register it =
  it "should reopen a nested family with shared independent captures" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let head = add st "pair" set Term.Axiom in
        let values = Array.init 8 (fun i -> Term.VRigid (i, [])) in
        let at = Term.VRigid (8, []) in
        let body =
          Term.App (Term.App (Term.Def head, Term.Var 1), Term.Var 2)
        in
        let rec nest n =
          if n = 0 then at
          else
            let env = cells [ values.((n - 1) mod 8); nest (n - 1) ] in
            Term.VLam (Term.explicit "x", { Term.env; body })
        in
        let close = Eval.close_transport_line st 8 (fun _ -> at) in
        let family = nest 16 in
        let line = close family in
        (match line with
        | Term.VLam (_, closure) ->
            equal_int ~expected:8 (List.length closure.env)
        | _ -> fail "unexpected readback");
        let ordinary = Eval.abstract_line st 8 family in
        List.iter
          (fun point ->
            let read line = Eval.quote st 9 (Eval.apply st line point) in
            assert_eq ~expected:(read ordinary) (read line))
          [ at; values.(0); Term.VLit (Term.Nat 7) ];
        assert_eq ~expected:at (close (nest 17))
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should capture only independent parts of an open universe line" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let head = add st "pair" set Term.Axiom in
        let point = Term.VRigid (1, []) and fixed = Term.VRigid (0, []) in
        let binder = Term.explicit "x" in
        let pair x y = Term.App (Term.App (Term.Def head, x), y) in
        let wall =
          Term.VLam
            ( binder,
              {
                Term.env = cells [ point; fixed ];
                body = pair (Term.Var 1) (Term.Var 2);
              } )
        in
        let value = Eval.apply_global st head [ wall; point ] in
        let ordinary = Eval.abstract_line st 1 in
        let fast value =
          Eval.close_transport_line st 1
            (fun _ -> fail "unexpected readback")
            value
        in
        let line = fast value in
        List.iter
          (fun at ->
            let read line = Eval.quote st 2 (Eval.apply st line at) in
            assert_eq ~expected:(read (ordinary value)) (read line))
          [ fixed; point; Term.VLit (Term.Nat 1) ];
        require (Eval.apply st (fast wall) fixed <> wall) "lost the point";
        let fallback value =
          Eval.close_transport_line st 1 (fun _ -> fixed) value
        in
        let nested =
          Term.VLam
            (binder, { Term.env = cells [ fixed; point ]; body = Term.Var 2 })
        in
        assert_eq ~expected:fixed
          (Eval.apply st (Eval.apply st (fast nested) fixed) point);
        assert_eq ~expected:fixed (fallback (Term.VRigid (2, [])));
        assert_eq ~expected:fixed
          (Eval.with_operand_capture st ~quotation:head ~return:None (fun () ->
               fallback value));
        st.call_inference <- Term.Lossy;
        assert_eq ~expected:fixed (fallback value)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it
    "should preserve dependent domains, annotations and constructor fields \
     while closing a line" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let _, _, suc, _ = naturals st in
        let point = Term.VRigid (1, []) and fixed = Term.VRigid (0, []) in
        let binder =
          {
            (Term.explicit "x") with
            Term.tactic = Some (Term.Var 1);
            transport_levels = Term.Open_levels (Term.Var 0, Term.Var 1);
          }
        in
        let env = cells [ fixed; point ] in
        let domain = Term.VCon (suc, [ { Term.operand_raw = point } ]) in
        let value =
          Term.VPi (binder, domain, { Term.env; body = Term.Var 2 })
        in
        let ordinary = Eval.abstract_line st 1 value in
        let line =
          Eval.close_transport_line st 1
            (fun _ -> fail "unexpected readback")
            value
        in
        List.iter
          (fun at ->
            let read line = Eval.quote st 2 (Eval.apply st line at) in
            assert_eq ~expected:(read ordinary) (read line))
          [ fixed; point; Term.VLit (Term.Nat 7) ];
        let long =
          Term.VLam
            ( Term.explicit "x",
              {
                Term.env = cells (List.init 41 (fun _ -> point));
                body = Term.Var 41;
              } )
        in
        assert_eq ~expected:fixed
          (Eval.close_transport_line st 1 (fun _ -> fixed) long)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should preserve independent captures when transporting a Glue field"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, transp = transport_fixture st in
        let a, pair, kit = Eval_fixture_test.glue_fixture st in
        let tree = Eval_fixture_test.shared_tree st pair in
        let glue =
          add st "Glue" set
            (Term.Primitive (Term.Kan (Term.Glue_type kit, names)))
        in
        let base = Term.VRigid (0, []) and extent = Term.VRigid (1, []) in
        let point = Term.VRigid (2, []) in
        let binder = Term.explicit "x" in
        let split height =
          let equiv =
            Term.VLam (binder, { Term.env = cells [ base ]; body = tree height })
          in
          let side =
            Term.VLam (binder, { Term.env = cells [ point ]; body = Term.Var 1 })
          in
          Eval.apply_global st glue
            [
              Term.zero_level;
              Term.zero_level;
              Term.VDef (a, []);
              point;
              side;
              equiv;
            ]
        in
        let move st arg =
          let start = Term.remaining_steps st in
          let value =
            Eval.transport_field st transp 2 extent Term.zero_level arg
              { Term.operand_raw = base }
          in
          let cost = start - Term.remaining_steps st in
          equal_int ~expected:0 (Term.depth st);
          match value with
          | Term.VDef
              ( id,
                [ Term.EApp b; Term.EApp f; Term.EApp line; Term.EApp levels ]
              ) ->
              equal_int ~expected:transp id;
              assert_eq ~expected:base (Eval.force_operand st b);
              assert_eq ~expected:extent (Eval.force_operand st f);
              (cost, Eval.force_operand st line, Eval.force_operand st levels)
          | _ -> fail "expected a neutral field transport"
        in
        let arg = split 8 in
        let cost, line, levels = move st arg in
        let small, _, _ = move st (split 0) in
        equal_int ~expected:small cost;
        (Term.global st glue).sealed <- true;
        let ordinary, expected, _ = move st arg in
        (Term.global st glue).sealed <- false;
        require (cost < ordinary) "expanded the independent equivalence";
        st.call_inference <- Term.Marked Term.Inference_ids.empty;
        let _, marked, _ = move st arg in
        st.call_inference <- Term.Unique;
        assert_eq ~expected marked;
        List.iter
          (fun p ->
            assert_eq ~expected:Term.zero_level (Eval.apply st levels p);
            let read f = Eval.quote st 3 (Eval.apply st f p) in
            assert_eq ~expected:(read expected) (read line))
          [
            Term.VDef (names.endpoints.zero, []);
            Term.VDef (names.endpoints.one, []);
            point;
          ];
        let limited = Term.fork st ~fuel:(cost - 1) in
        raises ~expected:"Glue field step limit"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (move limited arg))
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should close a long Pi environment through the last body or level read"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let point = Term.VRigid (1, []) and fixed = Term.VRigid (0, []) in
        let env =
          cells (List.init 63 (function 1 | 39 -> point | _ -> fixed))
        in
        let binder = Term.explicit "x" in
        let pi d k body =
          Term.VPi
            ( {
                binder with
                Term.transport_levels = Term.Open_levels (Term.Var d, Term.Var k);
              },
              point,
              { Term.env; body } )
        in
        let close = Eval.close_transport_line st 1 (fun _ -> fixed) in
        let compare value =
          let line = close value in
          let ordinary = Eval.abstract_line st 1 value in
          List.iter
            (fun at ->
              let read line = Eval.quote st 2 (Eval.apply st line at) in
              assert_eq ~expected:(read ordinary) (read line))
            [ fixed; point; Term.VLit (Term.Nat 7) ]
        in
        compare (Term.VLam (binder, { Term.env; body = Term.Var 40 }));
        compare (pi 1 0 (Term.Var 40));
        compare (pi 39 1 (Term.Var 1));
        compare (pi 0 39 (Term.Var 2));
        compare (Term.VPi (binder, point, { Term.env; body = Term.Var 0 }));
        let fallback v = assert_eq ~expected:fixed (close v) in
        fallback (pi 1 0 (Term.Var 41));
        fallback (pi 40 0 (Term.Var 2));
        fallback (pi 1 40 (Term.Var 2));
        fallback (pi 0 1 (Term.Var 63));
        fallback
          (Term.VPi
             ( { binder with tactic = Some (Term.Var 41) },
               point,
               { Term.env; body = Term.Var 1 } ));
        let rec long n body =
          if n = 0 then body else long (n - 1) (Term.Lam (binder, body))
        in
        fallback (pi 1 0 (long 65 (Term.Var 0)))
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ])
