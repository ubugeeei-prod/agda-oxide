let assert_eq = Test.assert_eq
let spine, pair = Rename_fixture_test.(spine, pair)

let register it =
  it "should separate disjoint binary paths to depth eight" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let at fields =
        Term.VRigid (0, List.rev_map (fun i -> Term.EProj (i, 100 + i)) fields)
      in
      let solve args value =
        Term.restore_depth st 0;
        match Rename.rename_pattern st meta 1 (spine args) value with
        | Some { arity; body } -> Some (arity, body)
        | None -> None
        | exception Exit -> None
      in
      let reject args =
        assert_eq ~expected:true (Rename.invert st (spine args) = None)
      in
      List.iter
        (fun depth ->
          let count = 1 lsl depth in
          let path n =
            List.init depth (fun i -> (n lsr (depth - i - 1)) land 1)
          in
          let all = List.init count (fun n -> at (path n)) in
          List.iteri
            (fun i arg ->
              assert_eq
                ~expected:(Some (count, Term.Var (count - i - 1)))
                (solve all arg);
              for prefix = 0 to depth do
                let parent = at (List.take prefix (path i)) in
                reject [ arg; parent ];
                reject [ parent; arg ]
              done)
            all)
        [ 3; 4; 5; 6; 7; 8 ];
      let tail = at [ 1; 1; 1 ] in
      let key path =
        match Rename.invert st (spine [ at path ]) with
        | Some (1, [ (key, 0) ]) -> key
        | _ -> Test.fail "missing projection key"
      in
      assert_eq ~expected:true
        (Rename.nested_key 0 4095 4095 > key [ 0; 0; 0 ]
        && key [ 1; 1; 1; 1 ] > Rename.projected_key 1 0
        && key (List.init 8 (fun _ -> 1)) > Rename.projected_key 1 0);
      assert_eq
        ~expected:(Some (2, Term.Var 0))
        (solve [ at [ 1; 0 ]; tail ] tail);
      assert_eq
        ~expected:(Some (1, Term.Proj (Term.Var 0, 0, 100)))
        (solve [ tail ] (at [ 1; 1; 1; 0 ]));
      assert_eq ~expected:None (solve [ tail ] (at [ 1; 1; 0 ]));
      assert_eq ~expected:None (solve [ tail ] (at [ 1; 1 ]));
      assert_eq ~expected:None (solve [ tail ] (Rename_fixture_test.variable 1));
      List.iter
        (fun path -> reject [ at path ])
        [
          [ 0; 0; 2 ];
          [ 2; 0; 1 ];
          [ 0; 2; 1 ];
          [ 1; 1; 1; 1; 2 ];
          List.init 9 (fun _ -> 1);
        ];
      let deep = at [ 1; 1; 1; 1; 1 ] in
      assert_eq ~expected:(Some (1, Term.Var 0)) (solve [ deep ] deep);
      assert_eq ~expected:None (solve [ deep ] tail);
      reject [ tail; deep ];
      reject [ deep; tail ];
      Eval.with_operand_capture st ~quotation:Term.erased ~return:None
        (fun () -> reject [ tail ]);
      let _, _, first, _ = pair st in
      let rule =
        Term.add_rewrite_rule st
          {
            Term.proof = Term.erased;
            head = first;
            uninvertible = true;
            patterns = [ Term.Rewrite_variable 0 ];
            arity = 1;
            variables = 1;
            rhs = Term.Var 0;
          }
      in
      Term.activate_rewrite_rules st [ rule ];
      reject [ tail ])
