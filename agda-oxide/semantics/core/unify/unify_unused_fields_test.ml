let equal_int, assert_eq = Test.(equal_int, assert_eq)
let set, eval, variable = Unify_fixture_test.(set, eval, variable)
let pair = Unify_fixture_test.pair

let register it =
  it "should drop only a projection absent from the entire path" (fun () ->
      let check ?(eta = true) ?(irrelevant = false) ?(whole = false)
          ?(used = false) ?(registered = true) expected =
        let st = Term.create ~max_steps:4096 () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (Term.constructor_info st constructor).Term.datatype in
        (Term.datatype_info st data).Term.eta <- eta;
        let projection id = if id = second then Some (data, 1) else None in
        let path =
          Term.add_global st ~name:"PathP" ~type_:set
            ~type_value:(eval st [] set) Term.Axiom
        in
        if registered then st.faces <- { st.faces with Term.path };
        let record = variable 0 in
        let fst = Term.VRigid (0, [ Term.EProj (0, first) ]) in
        let snd = Term.VRigid (0, [ Term.EProj (1, second) ]) in
        let meta = Term.fresh_meta st in
        let left = Term.VFlex (meta, Term.spine_of [ record; snd ]) in
        let endpoint = if whole then record else if used then snd else fst in
        let right =
          Term.VDef
            ( path,
              Term.spine_of [ Term.zero_level; eval st [] set; fst; endpoint ]
            )
        in
        Unify.equate st 1 left right;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then (
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:true (Unify.convertible st 1 left right))
      in
      check true;
      check ~eta:false false;
      check ~irrelevant:true false;
      check ~whole:true false;
      check ~used:true false;
      check ~registered:false false);
  it "should prune an applied eta field only when its sibling suffices"
    (fun () ->
      let check ?(eta = true) ?(irrelevant = false) ?(whole = true)
          ?(same = false) ?(capture = false) ?(nested = false) ~expected () =
        let st = Term.create () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (Term.constructor_info st constructor).Term.datatype in
        (Term.datatype_info st data).Term.eta <- eta;
        let projection id = if id = first then Some (data, 0) else None in
        let meta = Term.fresh_meta st in
        let parent = if nested then [ Term.EProj (0, first) ] else [] in
        let argument =
          Term.VRigid
            ( 0,
              Term.EApp { Term.operand_raw = variable 1 }
              :: Term.EProj (0, first)
              :: parent )
        in
        let inputs =
          if whole then [ Term.EApp { Term.operand_raw = variable 0 } ] else []
        in
        let left =
          Term.VFlex
            ( meta,
              Term.EApp { Term.operand_raw = variable 1 }
              :: Term.EApp { Term.operand_raw = argument }
              :: inputs )
        in
        let field =
          if same then Term.EProj (0, first) else Term.EProj (1, second)
        in
        let extra =
          if capture then
            [
              Term.EApp
                {
                  Term.operand_raw =
                    eval st
                      [ variable 0 ]
                      (Term.Lam
                         (Term.explicit "x", Term.Proj (Term.Var 1, 0, first)));
                };
            ]
          else []
        in
        let right =
          Term.VRigid
            ( 0,
              (Term.EApp { Term.operand_raw = variable 1 } :: extra)
              @ (field :: parent) )
        in
        Unify.equate st 2 left right;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected (Unify.convertible st 2 left right);
        assert_eq ~expected (Term.meta_solved st meta);
        equal_int ~expected:0 (Term.depth st)
      in
      check ~expected:true ();
      check ~eta:false ~expected:false ();
      check ~irrelevant:true ~expected:false ();
      check ~whole:false ~expected:false ();
      check ~same:true ~expected:false ();
      check ~capture:true ~expected:false ();
      check ~nested:true ~expected:true ();
      check ~nested:true ~same:true ~expected:false ();
      (* The lambda mentions the parent field, including both children. *)
      check ~nested:true ~capture:true ~expected:false ());
  it "should separate a bare field from its sibling under a rigid function"
    (fun () ->
      let check ?(eta = true) ?(irrelevant = false) ?(frozen = false)
          ?(whole = true) ?(reverse = false) argument ~expected =
        let st = Term.create () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (Term.constructor_info st constructor).Term.datatype in
        (Term.datatype_info st data).Term.eta <- eta;
        let projection id = if id = second then Some (data, 1) else None in
        let meta = Term.fresh_meta st in
        if frozen then Term.freeze_meta st meta;
        let fst = Term.VRigid (0, [ Term.EProj (0, first) ]) in
        let snd = Term.VRigid (0, [ Term.EProj (1, second) ]) in
        let inputs =
          if whole then [ Term.EApp { Term.operand_raw = variable 0 } ] else []
        in
        let left =
          Term.VFlex
            ( meta,
              Term.EApp { Term.operand_raw = snd }
              :: Term.EApp { Term.operand_raw = variable 1 }
              :: inputs )
        in
        let arg =
          match argument with
          | `First -> fst
          | `Second -> snd
          | `Whole -> variable 0
        in
        let right = Term.VRigid (1, [ Term.EApp { Term.operand_raw = arg } ]) in
        if reverse then Unify.equate st 2 right left
        else Unify.equate st 2 left right;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected (Unify.convertible st 2 left right);
        equal_int ~expected:0 (Term.depth st)
      in
      check `First ~expected:true;
      check ~reverse:true `First ~expected:true;
      check ~eta:false `First ~expected:false;
      check ~irrelevant:true `First ~expected:false;
      check ~frozen:true `First ~expected:false;
      check ~whole:false `First ~expected:false;
      check `Second ~expected:false;
      check `Whole ~expected:false);
  it "should invert a unique projected input beside independent observations"
    (fun () ->
      let check ?(eta = true) ?(irrelevant = false) ?(source = 1)
          ?(duplicate = false) ?(freeze = false) ~expected () =
        let st = Term.create ~max_steps:4096 () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (Term.constructor_info st constructor).Term.datatype in
        (Term.datatype_info st data).Term.eta <- eta;
        let projection id = if id = first then Some (data, 0) else None in
        let meta = Term.fresh_meta st in
        if freeze then Term.freeze_meta st meta;
        let observe field =
          let arg = Term.VRigid (source, [ field ]) in
          Term.VRigid
            (2, [ Term.EApp { Term.operand_raw = arg }; Term.EProj (0, first) ])
        in
        let fields =
          [
            { Term.operand_raw = observe (Term.EProj (1, second)) };
            { Term.operand_raw = observe (Term.EProj (0, first)) };
          ]
        in
        let inputs =
          if duplicate then [ Term.EApp { Term.operand_raw = variable 0 } ]
          else []
        in
        let left =
          Term.VFlex
            ( meta,
              Term.EApp { Term.operand_raw = Term.VCon (constructor, fields) }
              :: Term.EApp { Term.operand_raw = variable 0 }
              :: inputs )
        in
        let right = Term.VRigid (0, [ Term.EProj (0, first) ]) in
        Unify.equate st 3 left right;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected (Unify.convertible st 3 left right);
        assert_eq ~expected (Term.meta_solved st meta);
        equal_int ~expected:0 (Term.depth st)
      in
      check ~expected:true ();
      check ~freeze:true ~expected:false ();
      check ~source:0 ~expected:false ();
      check ~duplicate:true ~expected:false ();
      check ~eta:false ~expected:false ();
      check ~irrelevant:true ~expected:false ())
