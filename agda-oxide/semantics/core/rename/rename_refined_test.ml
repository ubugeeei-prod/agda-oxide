let assert_eq = Test.assert_eq

let cells, variable, spine, set_value, escapes =
  Rename_fixture_test.(cells, variable, spine, set_value, escapes)

let register it =
  it "should pass a shared refinement intact to a nested metavariable"
    (fun () ->
      let check mode =
        let st = Term.create ~eval_mode:mode () in
        let meta = Term.fresh_meta st and other = Term.fresh_meta st in
        let add name definition =
          let type_ = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
          Term.add_global st ~name ~type_ ~type_value:set_value definition
        in
        let make datatype fields =
          Term.Constructor
            {
              datatype;
              ordinal = 0;
              parameters = 0;
              fields;
              index_fields = None;
            }
        in
        let shape record projections =
          {
            Term.parameters = 0;
            indices = 0;
            constructors = [||];
            record;
            eta = record;
            projections;
            transport_parameters = [||];
            irrelevant = Array.make (Array.length projections) false;
            positive = [||];
            defined = true;
          }
        in
        let tag = shape false [||] in
        let typ = add "Tag" (Term.Datatype tag) in
        let zero = add "zero" (make typ 0) in
        tag.constructors <- [| zero |];
        let first = add "first" Term.Axiom
        and split = add "split" Term.Axiom
        and last = add "last" Term.Axiom in
        let info = shape true [| first; split; last |] in
        let record = add "Config" (Term.Datatype info) in
        let con = add "config" (make record 3) in
        info.constructors <- [| con |];
        let field i p = Term.VRigid (0, [ Term.EProj (i, p) ]) in
        let init = field 0 first and tail = field 2 last in
        let value v =
          Term.VCon (con, cells [ v; Term.VCon (zero, []); init ])
        in
        let config = value tail in
        let p = variable 1 in
        let args = spine [ config; p; p ] in
        let result v = Term.VDef (typ, spine [ v ]) in
        let nested v = result (Term.VFlex (other, spine [ v ])) in
        let body rhs =
          Term.restore_depth st 0;
          match Rename.refined_solution ~fixed:true st meta 2 args rhs with
          | Some { arity; body } ->
              assert_eq ~expected:3 arity;
              body
          | None -> Test.fail "missing refined inverse"
        in
        let apply arg = Term.App (Term.Def typ, arg) in
        assert_eq
          ~expected:(apply (Term.App (Term.Meta other, Term.Var 2)))
          (body (nested config));
        assert_eq
          ~expected:(apply (Term.Proj (Term.Var 2, 0, first)))
          (body (result init));
        List.iter
          (fun rhs -> escapes (fun () -> body rhs))
          [
            result tail;
            result p;
            result (variable 0);
            nested (value (variable 2));
          ];
        Term.restore_depth st 0;
        (match
           Rename.refined_solution ~fixed:false st meta 2 args (nested config)
         with
        | None -> ()
        | Some _ -> Test.fail "accepted the fixed field during ordinary solving");
        assert_eq ~expected:false (Term.meta_solved st other)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ])
