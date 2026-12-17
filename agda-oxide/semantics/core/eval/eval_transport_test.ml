let require, equal_int, raises, assert_eq =
  Test.(require, equal_int, raises, assert_eq)

let cells, set, add, datatype, complete =
  Eval_fixture_test.(cells, set, add, datatype, complete)

let install, function_, transport_fixture =
  Eval_fixture_test.(install, function_, transport_fixture)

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
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should keep the record family suspended until a field is projected"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, transp = transport_fixture st in
        let binder = Term.explicit "i" in
        let record =
          add st "R"
            (Term.Pi (binder, set, set))
            (datatype ~record:true ~eta:true ~parameters:1 ())
        in
        let field = add st "get" set Term.Axiom in
        complete st record [||] [| field |];
        (Term.datatype_info st record).transport_parameters <-
          [| Term.Type_parameter 0 |];
        let a = add st "A" set (datatype ()) in
        complete st a [||] [||];
        let family_id = add st "F" set (function_ ()) in
        let body = Term.App (Term.Def record, Term.Var 1) in
        install st family_id (Term.Bind (Term.Bind (Term.Body body)));
        let ty = Term.VDef (a, []) in
        let named =
          Term.VDef (family_id, [ Term.EApp { Term.operand_raw = ty } ])
        in
        let lambda =
          Term.VLam (binder, { Term.env = [ { Term.operand_raw = ty } ]; body })
        in
        let path_elim = add st "apply" set (Term.Primitive Term.Path_apply) in
        st.faces <- { st.faces with path = path_elim; path_elim };
        let endpoint = Term.App (Term.Def record, Term.Def a) in
        let wrapped =
          let body =
            List.fold_left
              (fun fn x -> Term.App (fn, x))
              (Term.Def path_elim)
              [ set; set; endpoint; endpoint; Term.Var 1; Term.Var 0 ]
          in
          Term.VLam
            (binder, { Term.env = [ { Term.operand_raw = lambda } ]; body })
        in
        let level =
          Eval.eval st [] (Term.Lam (binder, Term.Def Term.level_zero))
        in
        let base = Term.VRigid (2, []) in
        let zero = Term.VDef (names.Term.endpoints.zero, []) in
        let one = Term.VDef (names.endpoints.one, []) in
        let args family face = [ level; family; face; base ] in
        let move st family face =
          Eval.apply_global st transp (args family face)
        in
        List.iter
          (fun family ->
            let before = st.fuel in
            let value = move st family zero in
            equal_int ~expected:1 (before - st.fuel);
            assert_eq
              ~expected:(Term.VDef (transp, Term.spine_of (args family zero)))
              value;
            assert_eq
              ~expected:(Term.VRigid (2, [ Term.EProj (0, field) ]))
              (Eval.project st value 0 field);
            assert_eq ~expected:base (move st family one);
            let meta = Term.fresh_meta st in
            let face = Term.VFlex (meta, []) in
            assert_eq
              ~expected:
                (Term.VBlocked (transp, Term.spine_of (args family face), meta))
              (move st family face);
            let captured =
              Eval.with_operand_capture st ~quotation:Term.erased ~return:None
                (fun () ->
                  let before = st.fuel in
                  let value = move st family zero in
                  require (before - st.fuel > 1) "skipped operand capture";
                  value)
            in
            assert_eq ~expected:value captured;
            equal_int ~expected:0 (Term.depth st))
          [ lambda; named; wrapped ];
        let limited = Term.fork st ~fuel:0 in
        raises ~expected:"transport budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (move limited named zero));
        let rule =
          Term.add_rewrite_rule st
            {
              Term.proof = Term.erased;
              Term.head = record;
              Term.uninvertible = true;
              Term.patterns = [ Term.Rewrite_variable 0 ];
              Term.arity = 1;
              Term.variables = 1;
              Term.rhs = Term.Def a;
            }
        in
        Term.activate_rewrite_rules st [ rule ];
        assert_eq ~expected:base (move st lambda zero);
        assert_eq ~expected:base (move st named zero);
        assert_eq ~expected:base (move st wrapped zero)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);

  it "should require an exact record application after the final binder"
    (fun () ->
      let st = Term.create () in
      let record = add st "R" set (datatype ~record:true ~parameters:1 ()) in
      let id = add st "F" set (function_ ()) in
      let app = Term.EApp { Term.operand_raw = Term.VRigid (0, []) } in
      let accepts spine =
        Eval.applied_record_family st (Term.VDef (id, spine))
      in
      let body = Term.App (Term.Def record, Term.Var 0) in
      let rec bind n =
        if n = 0 then Term.Body body else Term.Bind (bind (n - 1))
      in
      install st id (bind 2);
      assert_eq ~expected:false (accepts [ app ]);
      complete st record [||] [||];
      assert_eq ~expected:true (accepts [ app ]);
      assert_eq ~expected:false (accepts []);
      assert_eq ~expected:false (accepts [ app; app ]);
      assert_eq ~expected:false (accepts [ Term.EProj (0, record) ]);
      (Term.global st record).sealed <- true;
      assert_eq ~expected:false (accepts [ app ]);
      (Term.global st record).sealed <- false;
      install st id (Term.Bind (Term.Bound (set, bind 1)));
      assert_eq ~expected:false (accepts [ app ]);
      install st id (Term.Bind (Term.Body (Term.Def record)));
      assert_eq ~expected:false (accepts []);
      install st id (Term.Bind (Term.Body (Term.App (body, Term.Var 0))));
      assert_eq ~expected:false (accepts []);
      let check n =
        install st id (bind n);
        accepts (List.init (n - 1) (fun _ -> app))
      in
      assert_eq ~expected:true (check 32);
      assert_eq ~expected:false (check 33));
  it "should keep two costly subtree bounds across cheap bucket collisions"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let tree count level =
        Term.VCon
          ( Term.erased,
            List.init count (fun i ->
                let level = if i = count - 1 then level else 0 in
                { Term.operand_raw = Term.VRigid (level, []) }) )
      in
      let first = tree 64 40 and second = tree 65 41 in
      let read value level cost =
        equal_int
          ~expected:(Hashtbl.hash first land 63)
          (Hashtbl.hash value land 63);
        let before = st.Term.fuel in
        equal_int ~expected:(level + 1) (Eval.transport_bound st value);
        equal_int ~expected:cost (before - st.fuel)
      in
      Eval.with_record_lines st (fun () ->
          ignore (Eval.transport_bound st (tree 256 0));
          read first 40 65;
          read second 41 66;
          for i = 1 to 5 do
            read (tree 63 i) i 64
          done;
          read first 40 1;
          read (tree 64 42) 42 65;
          read second 41 1;
          read first 40 65);
      Eval.with_record_lines st (fun () ->
          ignore (Eval.transport_bound st (tree 256 0));
          let trees = Array.init 4 (tree 64) in
          Array.iteri (fun i t -> read t i 65) trees;
          Array.iteri (fun i t -> read t i 1) trees;
          read (tree 63 9) 9 64;
          read trees.(1) 1 1;
          read (tree 63 8) 8 64;
          read trees.(2) 2 1;
          read trees.(3) 3 1;
          read trees.(1) 1 65));
  it "should open a transport above the live levels of nested closures"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let binder = Term.explicit "i" in
      let env =
        [
          { Term.operand_raw = Term.VRigid (2, []) };
          { Term.operand_raw = Term.VRigid (17, []) };
          { Term.operand_raw = Term.VRigid (5, []) };
        ]
      in
      let family body = Term.VLam (binder, { Term.env; Term.body }) in
      let body =
        Term.Pi
          ( binder,
            Term.Sort (Term.Universe (Term.Var 1)),
            Term.Lam (binder, Term.App (Term.Var 5, Term.Var 0)) )
      in
      let line = family body in
      equal_int ~expected:18 (Eval.rigid_bound st line);
      List.iter
        (fun eval_mode ->
          let st = Term.create ~eval_mode () in
          equal_int ~expected:6 (Eval.transport_bound st line);
          equal_int ~expected:18
            (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
               (fun () -> Eval.transport_bound st line)))
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ];
      equal_int ~expected:0 (Eval.transport_bound st (family (Term.Var 0)));
      let use =
        Term.App (Term.Meta (Term.fresh_meta st), Term.Proj (Term.Var 2, 0, 0))
      in
      equal_int ~expected:18 (Eval.transport_bound st (family use));
      let levels =
        {
          binder with
          Term.transport_levels = Term.Open_levels (Term.Var 1, Term.Var 2);
        }
      in
      equal_int ~expected:18
        (Eval.transport_bound st (family (Term.Pi (levels, set, set))));
      equal_int ~expected:18
        (Eval.transport_bound st
           (Term.VPi
              (levels, Eval.eval st [] set, { Term.env; Term.body = Term.Var 0 })));
      let tactic = { binder with Term.tactic = Some (Term.Var 2) } in
      equal_int ~expected:18
        (Eval.transport_bound st (family (Term.Pi (tactic, set, set))));
      equal_int ~expected:18
        (Eval.transport_bound st
           (Term.VPi
              (tactic, Eval.eval st [] set, { Term.env; Term.body = Term.Var 0 })));
      let rec nest n term =
        if n = 0 then term else nest (n - 1) (Term.Lam (binder, term))
      in
      equal_int ~expected:0
        (Eval.transport_bound st (family (nest 63 (Term.Var 0))));
      equal_int ~expected:18
        (Eval.transport_bound st (family (nest 64 (Term.Var 0))));
      let long =
        List.init Sys.int_size (fun level -> Term.VRigid (level, []))
      in
      let distant =
        Term.VLam
          (binder, { Term.env = cells long; Term.body = Term.Var Sys.int_size })
      in
      equal_int ~expected:Sys.int_size (Eval.transport_bound st distant);
      equal_int ~expected:0 (Term.depth st));
  it "should keep a dependent function base neutral under universe transport"
    (fun () ->
      let st = Term.create () in
      let names, transp = transport_fixture st in
      st.Term.transp_proof <- true;
      let hcomp =
        add st "hcomp" set
          (Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)))
      in
      let a = add st "A" set Term.Axiom in
      let b =
        add st "B" (Term.Pi (Term.explicit "_", Term.Def a, set)) Term.Axiom
      in
      let point = Term.Var 0 in
      let face =
        Term.App
          ( Term.App (Term.Def names.Term.endpoints.max, point),
            Term.App (Term.Def names.negation, point) )
      in
      let constant body = Term.Lam (Term.explicit "i", body) in
      let applied id =
        List.fold_left (fun f x -> Term.App (f, x)) (Term.Def id)
      in
      let move codomain =
        let fn = Term.Pi (Term.explicit "x", Term.Def a, codomain) in
        let value = add st "f" fn Term.Axiom in
        let family =
          applied hcomp
            [
              Term.App (Term.Def Term.level_suc, Term.Def Term.level_zero);
              set;
              face;
              constant (constant fn);
              fn;
            ]
        in
        Eval.eval st []
          (applied transp
             [
               constant (Term.Def Term.level_zero);
               constant family;
               Term.Def names.endpoints.zero;
               Term.Def value;
             ])
      in
      require
        (match move (Term.App (Term.Def b, Term.Var 0)) with
        | Term.VDef (id, _) -> id = transp
        | _ -> false)
        "the dependent transport must retain its shared family";
      require
        (match move (Term.Def a) with Term.VLam _ -> true | _ -> false)
        "a nondependent function should still transport");
  it "should resume constructor transport when the field type or base is solved"
    (fun () ->
      let st = Term.create () in
      let names, transp = transport_fixture st in
      let zero = names.Term.endpoints.zero in
      let data = add st "D" set (datatype ()) in
      let element = add st "d" (Term.Def data) Term.Axiom in
      let box =
        add st "Box"
          (Term.Pi (Term.explicit "A", set, set))
          (datatype ~parameters:1 ())
      in
      let wrap =
        add st "wrap"
          (Term.Pi
             ( Term.explicit "A",
               set,
               Term.Pi
                 ( Term.explicit "x",
                   Term.Var 0,
                   Term.App (Term.Def box, Term.Var 1) ) ))
          (Term.Constructor
             {
               Term.datatype = box;
               Term.ordinal = 0;
               Term.parameters = 1;
               Term.fields = 1;
               Term.index_fields = None;
             })
      in
      complete st box [| wrap |] [||];
      let move type_ base =
        let constant body = Term.Lam (Term.explicit "i", body) in
        Eval.eval st []
          (List.fold_left
             (fun fn x -> Term.App (fn, x))
             (Term.Def transp)
             [
               constant (Term.Def Term.level_zero);
               constant (Term.App (Term.Def box, type_));
               Term.Def zero;
               base;
             ])
      in
      let value = Term.App (Term.Con wrap, Term.Def element) in
      let resume meta result solution =
        require
          (match result with
          | Term.VBlocked (id, _, blocker) -> id = transp && blocker = meta
          | _ -> false)
          "transport must track its blocker";
        st.Term.metas.(meta).Term.solution <- Some (Eval.eval st [] solution);
        assert_eq ~expected:value (Eval.quote st 0 result)
      in
      let field = Term.fresh_meta st in
      resume field (move (Term.Meta field) value) (Term.Def data);
      let base = Term.fresh_meta st in
      resume base (move (Term.Def data) (Term.Meta base)) value);
  (* The Kan operations read the types of the heads in a function's domain.
     Each case here keeps a transport stuck, or opens a line whose
     environment holds every kind of value, and checks the result. *)
  it "should keep transp stuck where the sort of a domain is unknown" (fun () ->
      let st = Term.create () in
      let names, transp = transport_fixture st in
      let { Term.interval; Term.endpoints = { Term.zero; Term.one; _ }; _ } =
        names
      in
      let data = add st "D" set (datatype ()) in
      let element = add st "d" (Term.Def data) Term.Axiom in
      let family =
        add st "F" (Term.Pi (Term.explicit "_", set, set)) Term.Axiom
      in
      let path = add st "PathP.apply" set (Term.Primitive Term.Path_apply) in
      let helper =
        add st "f" set
          (Term.Function
             { Term.tree = None; Term.constant = None; Term.builtin = None })
      in
      let constant body = Term.Lam (Term.explicit "i", body) in
      let arrow domain codomain =
        Term.Pi (Term.explicit "_", domain, codomain)
      in
      let level = constant (Term.Def Term.level_zero) in
      let transport ?(env = []) line argument =
        Eval.eval st env
          (Term.App
             ( Term.App
                 ( Term.App
                     ( Term.App
                         (Term.App (Term.Def transp, level), constant line),
                       Term.Def zero ),
                   Term.Def helper ),
               argument ))
      in
      let stuck ?env line =
        match transport ?env line (Term.Def element) with
        | Term.VDef (id, _) | Term.VBlocked (id, _, _) -> id = transp
        | _ -> false
      in
      (* A line that is no lambda. *)
      require
        (match
           Eval.eval st
             (cells [ Term.VRigid (0, []) ])
             (Term.App
                ( Term.App
                    ( Term.App (Term.App (Term.Def transp, level), Term.Var 0),
                      Term.Def zero ),
                  Term.Var 0 ))
         with
        | Term.VDef (id, _) -> id = transp
        | _ -> false)
        "a line that is no lambda is stuck";
      (* Domains whose sort agx cannot read. *)
      require
        (stuck (arrow (Term.Def element) (Term.Def data)))
        "a type of type D";
      require
        (stuck
           (arrow (Term.App (Term.Def data, Term.Def data)) (Term.Def data)))
        "a type applied beyond its telescope";
      require
        (stuck
           (arrow (Term.App (Term.Def helper, Term.Def data)) (Term.Def data)))
        "a stuck function";
      require
        (stuck
           (arrow
              (Term.App
                 ( Term.App
                     ( Term.App
                         ( Term.App
                             ( Term.App
                                 ( Term.App (Term.Def path, level),
                                   constant (Term.Def data) ),
                               Term.Def element ),
                           Term.Def element ),
                       Term.Def element ),
                   Term.Def zero ))
              (Term.Def data)))
        "a path in D";
      require
        (stuck (arrow (Term.App (Term.Def path, level)) (Term.Def data)))
        "a partial path application";
      (* Keep the point neutral so that path application cannot reduce to
         an endpoint before the domain's sort is checked. *)
      let along_path level family endpoint =
        let domain =
          List.fold_left
            (fun fn argument -> Term.App (fn, argument))
            (Term.Def path)
            [
              level; constant family; endpoint; endpoint; Term.Var 2; Term.Var 1;
            ]
        in
        stuck
          ~env:(cells [ Term.VRigid (1, []); Term.VRigid (0, []) ])
          (arrow domain (Term.Def data))
      in
      let zero_level = Term.Def Term.level_zero in
      require
        (along_path zero_level (Term.Def data) (Term.Def element))
        "a path of elements";
      require
        (not
           (along_path
              (Term.App (Term.Def Term.level_suc, zero_level))
              set (Term.Def data)))
        "a path of types";
      require
        (not (stuck (arrow (arrow (Term.Def interval) set) (Term.Def data))))
        "an interval-indexed family";
      require
        (stuck (arrow (arrow (Term.Def data) (Term.Var 1)) (Term.Def data)))
        "a function into a variable";
      require
        (not
           (stuck
              (arrow
                 (arrow (arrow (Term.Def data) (Term.Def data)) (Term.Def data))
                 (Term.Def data))))
        "a function of functions is in a universe";
      require
        (not
           (stuck
              (arrow
                 (Term.App (Term.Def family, Term.Def data))
                 (Term.Def data))))
        "an applied postulate is in a universe";
      st.Term.level_universe <- true;
      require
        (stuck (arrow (Term.Def Term.level_type) (Term.Def data)))
        "Level is outside Set under --level-universe";
      st.level_universe <- false;
      require
        (not (stuck (arrow (Term.Def Term.level_type) (Term.Def data))))
        "Level is in Set otherwise";
      (* The fresh variable is above every rigid variable of the line's
         environment, whatever values hold them. *)
      let env =
        [
          {
            Term.operand_raw =
              Term.VCon (element, [ { Term.operand_raw = Term.VRigid (3, []) } ]);
          };
          {
            Term.operand_raw = Term.VSort (Term.VUniverse (Term.VRigid (5, [])));
          };
          { Term.operand_raw = Term.VLevel (1, [ (Term.VRigid (7, []), 0) ]) };
          { Term.operand_raw = Term.VRigid (2, [ Term.EProj (0, element) ]) };
        ]
      in
      require
        (not (stuck ~env (arrow (Term.Def data) (Term.Def data))))
        "a line with a rich environment still reduces";
      assert_eq ~expected:8
        (Eval.rigid_bound st
           (Term.VLam (Term.explicit "i", { Term.env; Term.body = Term.Var 0 })));
      let rec shared n value =
        if n = 0 then value
        else
          shared (n - 1)
            (Term.VCon
               ( element,
                 [ { Term.operand_raw = value }; { Term.operand_raw = value } ]
               ))
      in
      let bounded = Term.create ~max_steps:4096 () in
      assert_eq ~expected:24
        (Eval.rigid_bound bounded
           (Term.VCon
              ( element,
                [
                  { Term.operand_raw = shared 20 (Term.VRigid (7, [])) };
                  { Term.operand_raw = Term.VRigid (23, []) };
                ] )));
      (* [hcomp] at a function type whose domain sort is unknown. *)
      let hcomp =
        add st "hcomp" set
          (Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)))
      in
      require
        (match
           Eval.eval st []
             (Term.App
                ( Term.App
                    ( Term.App
                        ( Term.App
                            ( Term.App
                                ( Term.App
                                    (Term.Def hcomp, Term.Def Term.level_zero),
                                  arrow (Term.Def element) (Term.Def data) ),
                              Term.Def zero ),
                          Term.Def element ),
                      Term.Def element ),
                  Term.Def element ))
         with
        | Term.VDef (id, _) -> id = hcomp
        | _ -> false)
        "hcomp at a function of unknown domain is stuck";
      (* [comp] is the side at i1 on a total face, and otherwise the [hcomp]
         of forward transports. *)
      let comp =
        add st "comp" set
          (Term.Primitive
             (Term.Kan
                ( Term.Composition { transport = transp; composition = hcomp },
                  names )))
      in
      let compose face extra =
        Eval.eval st
          (cells [ Term.VRigid (0, []) ])
          (List.fold_left
             (fun fn argument -> Term.App (fn, argument))
             (Term.Def comp)
             ([
                level;
                constant (Term.Def data);
                face;
                Term.Lam
                  ( Term.explicit "i",
                    Term.Lam (Term.explicit "o", Term.Def element) );
                Term.Var 0;
              ]
             @ extra))
      in
      assert_eq ~expected:(Term.VDef (element, [])) (compose (Term.Def one) []);
      (match compose (Term.Def zero) [] with
      | Term.VDef (id, [ Term.EApp base; _; Term.EApp face; _; _ ]) ->
          let base = Eval.force_operand st base in
          let face = Eval.force_operand st face in
          assert_eq ~expected:hcomp id;
          assert_eq ~expected:(Term.VDef (zero, [])) face;
          (* The base [transp (λ _ → D) i0 x] is [x]. *)
          assert_eq ~expected:(Term.VRigid (0, [])) base
      | _ -> failwith "comp should unfold to hcomp");
      (* Extra arguments apply the result, and a partial application stays
         as it is. *)
      require
        (match compose (Term.Def one) [ Term.Def element ] with
        | Term.VDef (id, [ Term.EApp _ ]) -> id = element
        | _ -> false)
        "the side is applied to the extra argument";
      (* A stuck union applied to a proof keeps the canonical proof. *)
      let union =
        add st "por" set
          (Term.Primitive (Term.Partial_union names.Term.endpoints))
      in
      let unite extra =
        Eval.eval st
          (cells [ Term.VRigid (0, []) ])
          (List.fold_left
             (fun fn argument -> Term.App (fn, argument))
             (Term.Def union)
             ([
                Term.Def Term.level_zero;
                Term.Var 0;
                Term.Var 0;
                Term.Def data;
                Term.Def element;
                Term.Def element;
              ]
             @ extra))
      in
      require
        (match unite [ Term.Var 0 ] with
        | Term.VDef (id, Term.EApp proof :: _) ->
            let proof = Eval.force_operand st proof in
            id = union && proof = Term.VDef (Term.erased, [])
        | _ -> false)
        "the proof becomes the canonical one";
      require
        (match unite [] with Term.VDef (id, _) -> id = union | _ -> false)
        "a union without a proof stays as it is";
      require
        (match
           Eval.eval st []
             (Term.App
                (Term.App (Term.Def comp, level), constant (Term.Def data)))
         with
        | Term.VDef (id, [ _; _ ]) -> id = comp
        | _ -> false)
        "a partial application of comp is stuck")
