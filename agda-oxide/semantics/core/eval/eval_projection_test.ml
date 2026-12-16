let equal_int, raises, fail, assert_eq =
  Test.(equal_int, raises, fail, assert_eq)

let set, add, install, function_, naturals =
  Eval_fixture_test.(set, add, install, function_, naturals)

let booleans = Eval_fixture_test.booleans

let register it =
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
