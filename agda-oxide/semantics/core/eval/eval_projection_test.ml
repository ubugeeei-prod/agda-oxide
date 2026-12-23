let equal_int, raises, fail, assert_eq =
  Test.(equal_int, raises, fail, assert_eq)

let set, add, install, function_, naturals =
  Eval_fixture_test.(set, add, install, function_, naturals)

let booleans = Eval_fixture_test.booleans

let register it =
  it "should transport just the nested record selected by a field" (fun () ->
      let module Fixture = Eval_fixture_test in
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, id = Fixture.transport_fixture st in
        let b = Term.explicit "x" in
        let pi d k = Term.Pi (b, d, k) in
        let record name parameters ty =
          let r =
            add st name ty
              (Fixture.datatype ~eta:true ~record:true ~parameters ())
          in
          let field = add st (name ^ ".get") set Term.Axiom in
          Fixture.complete st r [||] [| field |];
          (r, field)
        in
        let outer, field =
          record "Outer" 3
            (pi set (pi (Term.Sort (Term.Universe (Term.Var 0))) (pi set set)))
        in
        let info = Term.datatype_info st outer in
        info.transport_parameters <- [| Term.Type_parameter 1 |];
        let inner, _ = record "Inner" 1 (pi set set) in
        let pair = add st "pair" set Term.Axiom in
        let app f x = Term.App (f, x) in
        let at i = app (app (Term.Def pair) (Term.Var 1)) i in
        let selected = app (Term.Def inner) (at (Term.Var 0)) in
        let body level ty rest =
          app (app (app (Term.Def outer) level) ty) rest
        in
        let env = Eval.Identity_environment.make 3 in
        let family env body = Term.VLam (b, { Term.env; body }) in
        let source = body (Term.Var 2) selected set in
        let line = family env source in
        let base = Term.VRigid (2, []) in
        let zero = Term.VDef (names.endpoints.zero, []) in
        let one = Term.VDef (names.endpoints.one, []) in
        let spine line = Term.spine_of [ Term.zero_level; line; zero; base ] in
        let project st line =
          Eval.project st (Term.VDef (id, spine line)) 0 field
        in
        let parts = function
          | Term.VDef
              ( head,
                [
                  Term.EApp arg; Term.EApp face; Term.EApp ty; Term.EApp height;
                ] ) ->
              equal_int ~expected:id head;
              assert_eq ~expected:zero (Eval.force_operand st face);
              assert_eq
                ~expected:(Term.VRigid (2, [ Term.EProj (0, field) ]))
                (Eval.force_operand st arg);
              (Eval.force_operand st ty, Eval.force_operand st height)
          | _ -> fail "missing inner transport"
        in
        let before = st.fuel in
        let fast, level = parts (project st line) in
        let spent = before - st.fuel in
        (match fast with
        | Term.VLam (_, c) ->
            Test.require
              (c.body == selected && c.env == env)
              "rebuilt the selected type"
        | _ -> fail "missing parameter line");
        let slow, height =
          parts
            (Eval.project_transport_line st ~defer:true id (spine line) line
               zero base 0 field)
        in
        List.iter
          (fun point ->
            let read f = Eval.quote st 4 (Eval.apply st f point) in
            assert_eq ~expected:(read slow) (read fast);
            assert_eq ~expected:(read height) (read level);
            assert_eq ~expected:(Term.Var 2) (read level))
          [ zero; one; Term.VRigid (3, []) ];
        let rest =
          List.fold_left (fun acc _ -> at acc) set (List.init 40 Fun.id)
        in
        let deep = family env (body (Term.Var 2) selected rest) in
        let before = st.fuel in
        ignore (parts (project st deep));
        equal_int ~expected:spent (before - st.fuel);
        let limited = Term.fork st ~fuel:(spent - 1) in
        raises ~expected:"projection budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (project limited line));
        let decline l p =
          match
            Eval.TransportedFields.project_parameter Eval.engine st id l zero
              base 0 p
          with
          | Null -> ()
          | This _ -> fail "unexpected parameter shortcut"
        in
        decline line pair;
        decline (family (List.map Fun.id env) source) field;
        decline (family env (body (Term.Var 0) selected set)) field;
        decline (family env (body (at (Term.Var 0)) selected set)) field;
        decline (family env (body (Term.Var 2) (Term.Def inner) set)) field;
        decline (family env (app source set)) field;
        (Term.global st inner).sealed <- true;
        decline line field;
        (Term.global st inner).sealed <- false;
        (Term.global st outer).sealed <- true;
        decline line field;
        (Term.global st outer).sealed <- false;
        Eval.with_operand_capture st ~quotation:Term.erased ~return:None
          (fun () -> decline line field);
        st.call_inference <- Term.Lossy;
        decline line field;
        st.call_inference <- Term.Marked Term.Inference_ids.empty;
        decline line field;
        st.call_inference <- Term.Unique;
        info.transport_parameters <- [| Term.Needs_filler |];
        decline line field;
        info.transport_parameters <- [| Term.Type_parameter 1 |];
        st.rewriting <-
          { Term.no_rewriting with heads = [: outer :]; rules = [: [] :] };
        decline line field;
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should project compositions through a computed record type" (fun () ->
      let module Fixture = Eval_fixture_test in
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, _ = Fixture.transport_fixture st in
        let hcomp =
          add st "hcomp" set
            (Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)))
        in
        st.faces <- { st.faces with Term.hcomp; endpoints = names.endpoints };
        let ty = Term.Pi (Term.explicit "A", set, set) in
        let box =
          add st "Box" ty
            (Fixture.datatype ~eta:true ~record:true ~parameters:1 ())
        in
        let field = add st "field" set Term.Axiom in
        Fixture.complete st box [||] [| field |];
        (match (Term.global st box).definition with
        | Term.Datatype info ->
            info.transport_parameters <- [| Term.Type_parameter 0 |]
        | _ -> fail "missing Box");
        let app value = Term.EApp { Term.operand_raw = value } in
        let carrier = Term.VDef (box, [ app Term.set_zero ]) in
        let rigid i = Term.VRigid (i, []) in
        let project carrier =
          let spine =
            List.map app
              [ rigid 0; rigid 1; rigid 2; carrier; Term.VLevel (1, []) ]
          in
          Eval.project st (Term.VDef (hcomp, spine)) 0 field
        in
        let expected = project carrier in
        (match expected with
        | Term.VDef
            ( id,
              [
                Term.EApp _; Term.EApp _; Term.EApp _; Term.EApp _; Term.EApp _;
              ] ) ->
            equal_int ~expected:hcomp id
        | _ -> fail "composition did not reduce to a field");
        let alias = add st "alias" ty (function_ ()) in
        assert_eq ~expected
          (project (Term.VCall (alias, [ app Term.set_zero ], carrier)));
        let meta = Term.fresh_meta st in
        let pending = Term.VFlex (meta, []) in
        (match project pending with
        | Term.VDef (_, Term.EProj (0, id) :: _) -> equal_int ~expected:field id
        | _ -> fail "unresolved carrier reduced");
        st.metas.(meta).solution <- Some carrier;
        assert_eq ~expected (project pending);
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);

  it "should return call arguments and constructor fields through slot aliases"
    (fun () ->
      let trial mode =
        let st = Term.create ~eval_mode:mode () in
        let nat, zero, suc, _ = naturals st in
        Term.bind_naturals st ~zero ~suc;
        let fn = add st "select" set (function_ ()) in
        (* Split on an alias of the first argument. Bind the last argument
         only after the split. The successor field precedes the old slots. *)
        let split yes =
          Term.Bind
            (Term.Bound
               ( Term.Var 0,
                 Term.Bind
                   (Term.Split
                      {
                        slot = 1;
                        data = nat;
                        index_refinements = None;
                        branches =
                          [:
                            Some (0, Term.Bind (Term.Body (Term.Var 0)));
                            Some
                              ( 1,
                                Term.Bind
                                  (Term.Bound
                                     (Term.Var 1, Term.Body (Term.Var yes))) );
                          :];
                      }) ))
        in
        install st fn (split 0);
        let num n = Term.VLit (Term.Nat n) in
        let apply s x = Eval.apply_global s fn [ x; num 8; num 42 ] in
        let before = Term.remaining_steps st in
        let values =
          List.map (apply st)
            [
              num 0;
              num 18;
              Term.VCon (suc, [ { Term.operand_raw = num 9 } ]);
              Term.VCon (zero, []);
            ]
        in
        assert_eq ~expected:(List.map num [ 42; 17; 9; 42 ]) values;
        equal_int ~expected:4 (before - Term.remaining_steps st);
        let hits_before = Term.projection_hits st in
        let original = Term.fork st ~fuel:8 in
        equal_int ~expected:0 (Term.projection_hits original);
        install st fn (split 1);
        assert_eq ~expected:(num 42) (apply st (num 18));
        assert_eq ~expected:(num 17) (apply original (num 18));
        let neutral = Term.VRigid (0, []) in
        let misses = [ Eval.apply_global st fn [ num 0 ]; apply st neutral ] in
        equal_int
          ~expected:(if mode = Term.Projection then 4 else 0)
          hits_before;
        equal_int
          ~expected:(if mode = Term.Projection then 5 else 0)
          (Term.projection_hits st);
        let call =
          Term.App
            ( Term.App
                ( Term.App (Term.Def fn, Term.Lit (Term.Nat 18)),
                  Term.Lit (Term.Nat 8) ),
              Term.Lit (Term.Nat 42) )
        in
        assert_eq ~expected:(num 42) (Eval.eval st [] call);
        equal_int
          ~expected:(if mode = Term.Projection then 6 else 0)
          (Term.projection_hits st);
        st.Term.fuel <- 0;
        raises ~expected:"body step"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (apply st (num 0)));
        st.depth <- st.max_depth;
        raises ~expected:"call depth"
          ~matches:(function
            | Term.Resource_exhausted Term.Depth -> true | _ -> false)
          (fun () -> ignore (apply st (num 18)));
        misses
      in
      assert_eq ~expected:(trial Term.Reference) (trial Term.Projection));
  it
    "should defer extra arguments, unsolved metas and computed aliases to the \
     evaluator" (fun () ->
      let trial mode =
        let st = Term.create ~eval_mode:mode () in
        let nat, zero, suc, _ = naturals st in
        Term.bind_naturals st ~zero ~suc;
        let fn = add st "pick" set (function_ ()) in
        let g = add st "other" set (function_ ()) in
        install st g (Term.Body (Term.Lit (Term.Nat 19)));
        install st fn
          (Term.Bind
             (Term.Split
                {
                  slot = 0;
                  data = nat;
                  index_refinements = None;
                  branches =
                    [:
                      Some (0, Term.Bind (Term.Body (Term.Var 0)));
                      Some (1, Term.Bound (Term.Def g, Term.Body (Term.Var 0)));
                    :];
                }));
        let num n = Term.VLit (Term.Nat n) in
        let call args = Eval.apply_global st fn args in
        let identity =
          Eval.eval st [] (Term.Lam (Term.explicit "x", Term.Var 0))
        in
        assert_eq ~expected:(num 9) (call [ num 0; identity; num 9 ]);
        let fuel = Term.remaining_steps st in
        assert_eq ~expected:(num 19) (call [ num 2 ]);
        equal_int ~expected:2 (fuel - Term.remaining_steps st);
        let meta = Term.fresh_meta st in
        let blocked = call [ Term.VFlex (meta, []); num 42 ] in
        (match blocked with
        | Term.VBlocked (_, _, m) when m = meta -> ()
        | _ -> fail "expected blocked split");
        st.Term.metas.(meta).Term.solution <- Some (num 0);
        assert_eq ~expected:(num 42) (Eval.force st blocked);
        equal_int ~expected:0 (Term.projection_hits st);
        Term.remaining_steps st
      in
      equal_int ~expected:(trial Term.Reference) (trial Term.Projection));
  it "should keep a call returning an eta record after a case projection"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let bool, yes, _ = booleans st in
        let box =
          add st "Box" set
            (Eval_fixture_test.datatype ~eta:true ~record:true ())
        in
        let wrap =
          add st "wrap" set
            (Term.Constructor
               {
                 datatype = box;
                 ordinal = 0;
                 parameters = 0;
                 fields = 1;
                 index_fields = None;
               })
        in
        let field = add st "field" set Term.Axiom in
        Eval_fixture_test.complete st box [| wrap |] [| field |];
        let pick = add st "pick" set (function_ ()) in
        let leaf = Some (0, Term.Body (Term.Var 0)) in
        install st pick
          (Term.Bind
             (Term.Bind
                (Term.Split
                   {
                     slot = 0;
                     data = bool;
                     index_refinements = None;
                     branches = [: leaf; leaf :];
                   })));
        let arg = Term.App (Term.Con wrap, Term.Con yes) in
        let call = Term.App (Term.App (Term.Def pick, Term.Con yes), arg) in
        let expected = Eval.eval st [] arg in
        assert_eq ~expected (Eval.eval st [] call);
        st.retain_calls <- true;
        (match Eval.eval st [] call with
        | Term.VCall (id, [ Term.EApp record; Term.EApp flag ], value) ->
            equal_int ~expected:pick id;
            assert_eq ~expected record.operand_raw;
            assert_eq ~expected:(Term.VCon (yes, [])) flag.operand_raw;
            assert_eq ~expected value
        | _ -> fail "lost the record call");
        equal_int
          ~expected:(if eval_mode = Term.Projection then 2 else 0)
          (Term.projection_hits st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should fall back beyond the projection plan slot bound" (fun () ->
      let st = Term.create ~eval_mode:Term.Projection () in
      let bool, yes, _ = booleans st in
      let fn = add st "last" set (function_ ()) in
      let call n =
        let leaf = Some (0, Term.Body (Term.Var 0)) in
        let split =
          Term.Split
            {
              slot = 0;
              data = bool;
              index_refinements = None;
              branches = [: leaf; leaf :];
            }
        in
        let args =
          List.init n (function
            | 0 -> Term.VCon (yes, [])
            | i -> Term.VLit (Term.Nat i))
        in
        install st fn (List.fold_left (fun tree _ -> Term.Bind tree) split args);
        assert_eq
          ~expected:(Term.VLit (Term.Nat (n - 1)))
          (Eval.apply_global st fn args)
      in
      call 32;
      call 33;
      equal_int ~expected:1 (Term.projection_hits st))
