let equal_int, assert_eq = Test.(equal_int, assert_eq)
let set, eval, variable = Unify_fixture_test.(set, eval, variable)
let naturals, addition, pair = Unify_fixture_test.(naturals, addition, pair)

let register it =
  it "should reconstruct an eta pair after extending the second field"
    (fun () ->
      let check ?(eta = true) ?(irrelevant = false) ?(erased = false)
          ?(frozen = false) ?(same = true) ?(receiver = 0) ?(payload = 2)
          ?(pending = false) ?(missing = false) ?(swapped = false)
          ?(reverse = false) expected =
        let st = Term.create ~max_steps:4096 () in
        let nat, _, suc = naturals st in
        let nat = Term.Def nat in
        let set = Unify_fixture_test.set in
        let add name type_ definition =
          Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
            definition
        in
        let tree =
          add "Tree" set
            (Term.Datatype
               {
                 Term.parameters = 0;
                 indices = 0;
                 constructors = [||];
                 record = false;
                 eta = false;
                 projections = [||];
                 transport_parameters = [||];
                 irrelevant = [||];
                 positive = [||];
                 defined = true;
               })
        in
        let ty = Term.Def tree in
        let pi name a b = Term.Pi (Term.explicit name, a, b) in
        let node =
          add "node"
            (pi "i" nat
               (pi "t" ty
                  (Term.Pi ({ (Term.explicit "n") with erased }, nat, ty))))
            (Term.Constructor
               {
                 Term.datatype = tree;
                 ordinal = 0;
                 parameters = 0;
                 fields = 3;
                 index_fields = None;
               })
        in
        (Term.datatype_info st tree).constructors <- [| node |];
        let proj type_ id = pi "p" (Term.Def id) type_ in
        let data, _ =
          Unify_fixture_test.record_fixture st ~name:"Context" ~parameters:0 set
            (fun id -> pi "n" nat (pi "t" ty (Term.Def id)))
            [ ("first", false, proj nat); ("second", irrelevant, proj ty) ]
        in
        let info = Term.datatype_info st data in
        info.eta <- eta;
        let first, second = (info.projections.(0), info.projections.(1)) in
        let projection id =
          List.assoc_opt id [ (first, (data, 0)); (second, (data, 1)) ]
        in
        let meta = Term.fresh_meta st in
        if frozen then Term.freeze_meta st meta;
        let args same =
          Term.spine_of
            [ variable 0; variable 1; variable (if same then 2 else 3) ]
        in
        let left = Term.VFlex (meta, Term.EProj (0, first) :: args true) in
        let right = Term.VFlex (meta, Term.EProj (1, second) :: args same) in
        let x = Term.VRigid (0, [ Term.EProj (0, first) ]) in
        let sibling =
          Term.VRigid
            (receiver, [ Term.EProj (1, if swapped then first else second) ])
        in
        let n =
          if pending then Term.VFlex (Term.fresh_meta st, [])
          else variable payload
        in
        let next = Term.VCon (suc, Unify_fixture_test.cells [ n ]) in
        let y =
          Term.VCon
            (node, Unify_fixture_test.cells [ next; sibling; variable 1 ])
        in
        let postpone a b =
          if reverse then Unify.postpone st Unify.Solve 4 b a
          else Unify.postpone st Unify.Solve 4 a b
        in
        postpone left x;
        if not missing then postpone right y;
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then (
          assert_eq ~expected:true (Unify.convertible st 4 left x);
          assert_eq ~expected:true (Unify.convertible st 4 right y);
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:[] (Term.postponed st))
      in
      check true;
      check ~reverse:true true;
      check ~eta:false false;
      check ~irrelevant:true false;
      check ~erased:true false;
      check ~frozen:true false;
      check ~same:false false;
      check ~receiver:2 false;
      check ~payload:3 false;
      check ~pending:true false;
      check ~missing:true false;
      check ~swapped:true false);
  it "should check a projected call's companion equation before assignment"
    (fun () ->
      let check ?(irrelevant = false) ?(freeze = false) ?(preserve = false)
          ?(escape = false) ?(wrong = false) ?(swapped = false) expected =
        let st = Term.create ~max_steps:4096 () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (Term.constructor_info st constructor).Term.datatype in
        let projection id = if id = first then Some (data, 0) else None in
        let nat, _, suc = naturals st in
        let add = addition st ~name:"plus" ~builtin:None nat suc in
        let meta = Term.fresh_meta st in
        if freeze then Term.freeze_meta st meta;
        let type_ = Term.Pi (Term.explicit "k", Term.Def nat, Term.Def data) in
        let f =
          Term.add_global st ~name:"f" ~type_ ~type_value:(eval st [] type_)
            (Term.Function
               { Term.tree = None; Term.constant = None; Term.builtin = None })
        in
        let k = variable 0 and x = variable 2 and y = variable 3 in
        let field index id =
          Term.VBlocked
            (f, Term.EProj (index, id) :: Term.spine_of [ k ], Term.undefined f)
        in
        let fst = field 0 first and snd = field 1 second in
        let at a b = Term.VFlex (meta, Term.spine_of [ k; a; b; x ]) in
        let observe level left right =
          {
            Term.level;
            left;
            right;
            origin = 0;
            inversion = 0;
            arguments = 0;
            guarded = false;
          }
        in
        let call = if swapped then at snd fst else at fst snd in
        st.Term.postponed <-
          [
            observe 3 call (add x (if escape then variable 1 else x));
            observe 4 (at x y) (add x (if wrong then k else x));
          ];
        let solve () = Unify.try_stuck_family ~projection st in
        let solved =
          if preserve then Term.preserve_meta_scope st meta solve else solve ()
        in
        assert_eq ~expected solved;
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then (
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:[] st.postponed);
        equal_int ~expected:0 (Term.depth st)
      in
      check true;
      check ~irrelevant:true false;
      check ~freeze:true false;
      check ~preserve:true false;
      check ~escape:true false;
      check ~wrong:true false;
      check ~swapped:true false);
  it "should give the unknown fields of a record the name of a finished call"
    (fun () ->
      let check ?(lossy = true) ?(completed = true) ?(eta = true)
          ?(irrelevant = false) ?(frozen = false) ?(same = false)
          ?(known = false) ?(repeated = false) ?(reverse = false)
          ?(large = true) expected =
        let st = Term.create ~max_steps:65536 () in
        if lossy then st.call_inference <- Term.Lossy;
        st.retain_calls <- true;
        let nat, _, _ = naturals st in
        let constructor, _, _ = pair st ~irrelevant in
        let data = (Term.constructor_info st constructor).Term.datatype in
        (Term.datatype_info st data).eta <- eta;
        let build =
          Unify_fixture_test.function_of st "build"
            (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def data))
            (Term.Bind
               (Term.Body
                  (Term.App
                     (Term.App (Term.Con constructor, Term.Var 0), Term.Var 0))))
        in
        if completed then st.scope.completed_globals <- Term.global_count st;
        let x = variable 0 and y = variable 1 in
        let args = Term.spine_of [ x ] in
        (* The size of the image decides, so it need not be the real one. *)
        let field = if large then Unify_fixture_test.rigid_tree 13 else x in
        let image =
          Term.VCon (constructor, Unify_fixture_test.cells [ field; field ])
        in
        let call = Term.VCall (build, args, image) in
        let first = Term.fresh_meta st in
        let second = if same then first else Term.fresh_meta st in
        if frozen then Term.freeze_meta st second;
        let hole meta =
          Term.VFlex
            (meta, Term.spine_of (if repeated then [ x; x ] else [ x; y ]))
        in
        let pending = if known then variable 0 else hole second in
        let written =
          Term.VCon
            (constructor, Unify_fixture_test.cells [ pending; hole first ])
        in
        let left, right =
          if reverse then (call, written) else (written, call)
        in
        let count = st.solved in
        assert_eq ~expected (Unify.name_fields st (fun () -> true) 2 left right);
        assert_eq ~expected (Term.meta_solved st first);
        equal_int ~expected:0 (Term.depth st);
        Test.require
          (Term.remaining_steps st > 32768)
          "should keep part of the step budget";
        if expected then (
          equal_int ~expected:(count + 2) st.solved;
          (* The solutions follow the definition, not the copied image. *)
          assert_eq ~expected:x (Eval.force st (hole first));
          assert_eq ~expected:x (Eval.force st (hole second));
          assert_eq ~expected:[] st.postponed)
        else equal_int ~expected:count st.solved
      in
      check true;
      check ~reverse:true true;
      check ~large:false false;
      check ~lossy:false false;
      check ~completed:false false;
      check ~eta:false false;
      check ~irrelevant:true false;
      check ~frozen:true false;
      check ~same:true false;
      check ~known:true false;
      check ~repeated:true false)
