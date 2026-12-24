let assert_eq = Test.assert_eq

let cells, variable, spine, set_value, escapes =
  Rename_fixture_test.(cells, variable, spine, set_value, escapes)

let register it =
  it "should retain a scoped inner call after an outer argument escapes"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let rec tree n =
        if n = 0 then variable 1
        else
          let child = tree (n - 1) in
          Term.VRigid (1, spine [ child; variable 1; child ])
      in
      let large = tree 16 in
      let inner x = Term.VCall (17, spine [ x ], large) in
      let outer args =
        Term.VCall (18, spine [ variable 0 ], Term.VRigid (1, spine args))
      in
      let read args = Rename.rename st meta 1 2 [ (1, 0) ] (outer args) in
      let call = inner (variable 1) in
      assert_eq
        ~expected:(Term.App (Term.Var 0, Term.App (Term.Def 17, Term.Var 0)))
        (read [ call ]);
      assert_eq ~expected:0 (Term.depth st);
      let refuse args =
        escapes (fun () -> read args);
        Term.restore_depth st 0;
        assert_eq ~expected:false (Term.meta_solved st meta)
      in
      refuse [ inner (variable 0) ];
      refuse [ inner (Term.VFlex (meta, [])) ];
      refuse [ call; variable 0 ];
      refuse [ call; Term.VFlex (meta, []) ];
      refuse [ call; large ]);
  it "should recheck a partial function after pruning section parameters"
    (fun () ->
      let st = Term.create () in
      st.call_inference <- Term.Lossy;
      let meta = Term.fresh_meta st in
      let type_ = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
      let tree = Some (Term.Bind (Term.Bind (Term.Body (Term.Var 1)))) in
      let add name tree =
        Term.add_global st ~name ~type_ ~type_value:set_value
          (Term.Function { tree; builtin = None; constant = None })
      in
      let fn = add "first" tree and opaque = add "unknown" None in
      let read head arg =
        Term.restore_depth st 0;
        let partial = Term.VDef (head, spine [ arg ]) in
        let call = Term.VCall (17, spine [ variable 0; variable 1 ], partial) in
        Rename.rename st meta 2 3 [ (1, 1); (2, 0) ] call
      in
      assert_eq
        ~expected:(Term.App (Term.Def fn, Term.Var 0))
        (read fn (variable 1));
      assert_eq ~expected:0 (Term.depth st);
      escapes (fun () -> read fn (variable 0));
      escapes (fun () -> read opaque (variable 1));
      Rename_fixture_test.mismatch (fun () -> read fn (Term.VFlex (meta, [])));
      assert_eq ~expected:false (Term.meta_solved st meta));
  it "should pass a shared refinement intact to a family or nested metavariable"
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
        assert_eq ~expected:(apply (Term.Var 2)) (body (result config));
        let family =
          add "Family"
            (Term.Function { tree = None; builtin = None; constant = None })
        in
        let call blocker arg = Term.VBlocked (family, spine [ arg ], blocker) in
        let opaque = call (Term.undefined family) in
        escapes (fun () -> body (opaque config));
        (Term.global st family).sealed <- true;
        assert_eq
          ~expected:(Term.App (Term.Def family, Term.Var 2))
          (body (opaque config));
        assert_eq
          ~expected:(apply (Term.App (Term.Meta other, Term.Var 2)))
          (body (nested config));
        assert_eq
          ~expected:(apply (Term.Proj (Term.Var 2, 0, first)))
          (body (result init));
        (* The constant may be the fixed field, or the constant itself. *)
        (match
           Rename.refined_solution ~fixed:true st meta 2 args
             (result (Term.VCon (zero, [])))
         with
        | None -> ()
        | Some _ -> Test.fail "chose between a field and its fixed constant");
        List.iter
          (fun rhs -> escapes (fun () -> body rhs))
          [
            result tail;
            result p;
            result (variable 0);
            result (value tail);
            result (value (variable 2));
            opaque tail;
            opaque (value tail);
            call (Term.undefined typ) config;
            call other config;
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
