module TransportedPaths = Eval.TransportedPaths

let assert_eq = Test.assert_eq
let set, add, transport_fixture = Eval_fixture_test.(set, add, transport_fixture)

let register it =
  it "should expose a projected line only for a transported path off its face"
    (fun () ->
      let st = Term.create () in
      let names, transp = transport_fixture st in
      let path_elim = add st "apply" set (Term.Primitive Term.Path_apply) in
      let field = add st "field" set Term.Axiom in
      st.faces <- { st.faces with path_elim; transport = transp };
      let neutral level =
        Term.EApp { Term.operand_raw = Term.VRigid (level, []) }
      in
      let line =
        Term.VDef
          (path_elim, Term.EProj (0, field) :: List.init 6 (fun i -> neutral i))
      in
      let unchanged face line =
        TransportedPaths.project_transported_path Eval.engine st 8 face line
        == line
      in
      let zero = Term.VDef (names.Term.endpoints.zero, []) in
      assert_eq ~expected:true (unchanged zero line);
      assert_eq ~expected:true (unchanged (Term.VRigid (7, [])) line);
      assert_eq ~expected:true (unchanged zero (Term.VRigid (0, [])));
      assert_eq ~expected:0 (Term.depth st))
