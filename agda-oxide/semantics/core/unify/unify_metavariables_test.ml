let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let set, set_value, eval, variable =
  Unify_fixture_test.(set, set_value, eval, variable)

let mismatch, record_fixture, pair =
  Unify_fixture_test.(mismatch, record_fixture, pair)

let register it =
  it "should infer a constant family on a reversed fresh interval" (fun () ->
      let st = Term.create () in
      let zero, one, meet, _, negate = Unify_fixture_test.interval st in
      let x, y, z, i = (variable 0, variable 1, variable 2, variable 3) in
      let reversed = negate i in
      let check a b point target expected =
        let meta = Term.fresh_meta st in
        let spine point = Term.spine_of [ a; b; point ] in
        assert_eq ~expected
          (Unify.Metavariables.assign st 4 meta (spine point) target);
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then
          List.iter
            (fun point ->
              let line = Term.VFlex (meta, spine point) in
              let expected = Eval.quote st 4 target in
              assert_eq ~expected (Eval.quote st 4 line))
            [ zero; one; i ]
      in
      List.iter (fun v -> check x y reversed v true) [ x; y ];
      let nat, _, _ = Unify_fixture_test.naturals st in
      check x y reversed (Term.VDef (nat, [])) true;
      check x y (negate y) (Term.VDef (nat, [])) false;
      check x z reversed (Eval.apply st z x) true;
      List.iter (fun v -> check x z reversed v false) [ y; i ];
      let family z = Eval.apply st y (Eval.apply st x z) in
      check x y reversed (family x) true;
      List.iter
        (fun v -> check x y reversed v false)
        [ family i; family z; i; z ];
      List.iter (fun p -> check x y p y false) [ zero; meet i reversed ];
      check x y (negate y) x false;
      check x x reversed x false);
  it "should defer a record argument with no independently invertible fields"
    (fun () ->
      let st = Term.create () in
      let constructor, first, second = pair st ~irrelevant:false in
      let original = variable 0 in
      let left = Eval.project st original 0 first in
      let right = Eval.project st original 1 second in
      let check other expected =
        let meta = Term.fresh_meta st in
        let record =
          Term.VCon
            ( constructor,
              [ { Term.operand_raw = other }; { Term.operand_raw = left } ] )
        in
        let arguments =
          [
            Term.EApp { Term.operand_raw = record };
            Term.EApp { Term.operand_raw = original };
          ]
        in
        assert_eq ~expected
          (Unify.Metavariables.assign st 2 meta arguments left);
        assert_eq ~expected (Term.meta_solved st meta)
      in
      check right false;
      check (variable 1) true);
  it "should recover an independent parameter beside a reconstructed pair"
    (fun () ->
      let st = Term.create () in
      let constructor, first, second = pair st ~irrelevant:false in
      let project v = Eval.project st v 0 first in
      let p = variable 0 and q = variable 1 in
      let operand value = { Term.operand_raw = value } in
      let record =
        Term.VCon
          ( constructor,
            [ operand (Eval.project st p 1 second); operand (project p) ] )
      in
      let args = List.map (fun v -> Term.EApp (operand v)) [ record; q; p ] in
      let check target expected =
        let meta = Term.fresh_meta st in
        let solved = Unify.Metavariables.assign st 3 meta args target in
        assert_eq ~expected solved;
        assert_eq ~expected (Term.meta_solved st meta);
        if solved then
          assert_eq ~expected:(Eval.quote st 3 target)
            (Eval.quote st 3 (Term.VFlex (meta, args)))
      in
      check q true;
      check (project q) true;
      check p false;
      check (project p) false;
      check (variable 2) false);
  it "should recover a uniquely supplied generalizable parameter" (fun () ->
      let st = Term.create () in
      let parameter = Term.fresh_meta st in
      Term.keep_meta st parameter;
      let expected = Term.VFlex (parameter, []) in
      let literal = Term.VLit (Term.Nat 1) in
      let fresh = Term.fresh_meta st in
      let term =
        Term.VFlex
          ( fresh,
            [
              Term.EApp { Term.operand_raw = literal };
              Term.EApp { Term.operand_raw = expected };
            ] )
      in
      Unify.equate st 0 term expected;
      require
        (Term.meta_solved st fresh)
        "the family did not return its parameter";
      require
        (not (Term.meta_solved st parameter))
        "the parameter was specialized";
      let first_argument = Term.VLit (Term.Nat 4) in
      let applied =
        Term.VFlex
          ( fresh,
            [
              Term.EApp { Term.operand_raw = literal };
              Term.EApp { Term.operand_raw = first_argument };
            ] )
      in
      require
        (Unify.convertible st 0 applied first_argument)
        "the solution did not project the supplied argument";
      let duplicate = Term.fresh_meta st in
      let term =
        Term.VFlex
          ( duplicate,
            [
              Term.EApp { Term.operand_raw = expected };
              Term.EApp { Term.operand_raw = literal };
              Term.EApp { Term.operand_raw = expected };
            ] )
      in
      (* The parameter occurs under the other metavariable, so the
         equation waits instead of failing the occurs check. *)
      Unify.equate st 0 term expected;
      require (Term.postponed st <> []) "the ambiguous equation did not wait";
      require
        (not (Term.meta_solved st duplicate))
        "ambiguous projection was chosen");
  it "should recover fields of a frozen generalizable parameter in either order"
    (fun () ->
      let check reverse =
        let st = Term.create () in
        let record, constructor =
          record_fixture st ~name:"Box" ~parameters:0 set
            (fun id -> Term.Pi (Term.explicit "x", set, Term.Def id))
            [
              ( "value",
                false,
                fun id -> Term.Pi (Term.explicit "b", Term.Def id, set) );
            ]
        in
        let projection = (Term.datatype_info st record).Term.projections.(0) in
        let p = Term.fresh_meta st and family = Term.fresh_meta st in
        Term.keep_meta st p;
        Term.freeze_meta st p;
        let parameter = Term.VFlex (p, []) in
        let call arg =
          Term.VFlex
            ( family,
              [
                Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 2) };
                Term.EApp { Term.operand_raw = arg };
              ] )
        in
        let box =
          Term.VCon (constructor, [ { Term.operand_raw = call parameter } ])
        in
        let left, right =
          if reverse then (box, parameter) else (parameter, box)
        in
        assert_eq ~expected:Unify.Fits (Unify.probe_equate st 0 left right);
        assert_eq ~expected:0 (Term.solved_count st);
        Unify.equate st 0 left right;
        assert_eq ~expected:false (Term.meta_solved st p);
        assert_eq ~expected:true (Term.meta_solved st family);
        assert_eq ~expected:[] (Term.postponed st);
        assert_eq
          ~expected:(Term.VRigid (0, [ Term.EProj (0, projection) ]))
          (Eval.force st (call (variable 0)))
      in
      check true;
      check false);
  it "should preserve the order of nested fields and reject ambiguous slots"
    (fun () ->
      let st = Term.create () in
      let p = Term.fresh_meta st and family = Term.fresh_meta st in
      Term.keep_meta st p;
      let parameter = Term.VFlex (p, []) in
      let call x =
        Term.VFlex
          ( family,
            [
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = parameter };
            ] )
      in
      let literal = Term.VLit (Term.Nat 0) in
      let fields = [ Term.EProj (1, 20); Term.EProj (0, 10) ] in
      let target = Term.VFlex (p, fields) in
      let waits term rhs =
        assert_eq ~expected:Unify.Waits (Unify.probe_equate st 0 term rhs);
        assert_eq ~expected:0 (Term.solved_count st)
      in
      waits (call literal) target;
      Term.freeze_meta st p;
      waits (call parameter) target;
      waits (call literal)
        (Term.VFlex
           ( p,
             Term.EProj (1, 20)
             :: Term.EApp { Term.operand_raw = literal }
             :: fields ));
      Unify.equate st 0 (call literal) target;
      assert_eq
        ~expected:(Term.VRigid (0, fields))
        (Eval.force st
           (Term.VFlex
              ( family,
                [
                  Term.EApp { Term.operand_raw = literal };
                  Term.EApp { Term.operand_raw = variable 0 };
                ] ))));
  it "should bound field selection before installing a solution" (fun () ->
      let check st limit =
        let p = Term.fresh_meta st and family = Term.fresh_meta st in
        Term.keep_meta st p;
        Term.freeze_meta st p;
        let spine =
          [
            Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 2) };
            Term.EApp { Term.operand_raw = Term.VFlex (p, []) };
          ]
        in
        let fields = List.init 32 (fun _ -> Term.EProj (0, 10)) in
        raises ~expected:"projection budget"
          ~matches:(function
            | Term.Resource_exhausted actual -> actual = limit | _ -> false)
          (fun () ->
            ignore (Unify.assign st 0 family spine (Term.VFlex (p, fields))));
        assert_eq ~expected:0 (Term.solved_count st)
      in
      check (Term.create ~max_steps:12 ()) Term.Steps;
      check (Term.create ~max_depth:8 ()) Term.Depth);
  it "should postpone projection of a kept parameter outside its allowed scope"
    (fun () ->
      let check ~older ~kept_result ~supplied =
        let st = Term.create ~max_steps:1024 () in
        let first = Term.fresh_meta st and second = Term.fresh_meta st in
        let parameter, family =
          if older then (first, second) else (second, first)
        in
        Term.keep_meta st parameter;
        Term.freeze_meta st parameter;
        if kept_result then Term.keep_meta st family;
        let parameter = Term.VFlex (parameter, []) in
        let literal = Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 1) } in
        let arguments =
          if supplied then
            [ literal; Term.EApp { Term.operand_raw = parameter } ]
          else [ literal ]
        in
        let call = Term.VFlex (family, arguments) in
        let expected =
          if older && (not kept_result) && supplied then Unify.Fits
          else Unify.Waits
        in
        assert_eq ~expected (Unify.probe_equate st 0 call parameter)
      in
      check ~older:true ~kept_result:false ~supplied:true;
      check ~older:false ~kept_result:false ~supplied:true;
      check ~older:true ~kept_result:true ~supplied:true;
      check ~older:true ~kept_result:false ~supplied:false);
  it "should ensure that a frozen metavariable is not solved" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let other = Term.fresh_meta st in
      Term.freeze_meta st meta;
      let x = variable 0 in
      Unify.equate st 1
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]))
        x;
      require
        (not (Term.meta_solved st meta))
        "a frozen metavariable was solved";
      require (Term.postponed st <> []) "the equation was dropped";
      (* It is equal to itself, and another metavariable may be solved to it. *)
      Unify.equate st 1
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]))
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]));
      Unify.equate st 1
        (Term.VFlex (other, [ Term.EApp { Term.operand_raw = x } ]))
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]));
      require
        (Term.meta_solved st other)
        "nothing may be solved to a frozen one";
      require
        (not (Term.meta_solved st meta))
        "a frozen metavariable was solved";
      (* As an argument it is as good as a variable:
     ?n (?frozen x) x =?= ?frozen x is solved by the first projection. *)
      let st = Term.create () in
      let frozen = Term.fresh_meta st in
      let solvable = Term.fresh_meta st in
      Term.freeze_meta st frozen;
      let fixed = Term.VFlex (frozen, [ Term.EApp { Term.operand_raw = x } ]) in
      Unify.equate st 1
        (Term.VFlex
           ( solvable,
             [
               Term.EApp { Term.operand_raw = x };
               Term.EApp { Term.operand_raw = fixed };
             ] ))
        fixed;
      require (Term.meta_solved st solvable) "a frozen argument was no pattern";
      require
        (Eval.quote st 0 (eval st [] (Term.Meta solvable))
        = Term.Lam (Term.explicit "x", Term.Lam (Term.explicit "x", Term.Var 1))
        )
        "the wrong solution was recorded");
  it "should solve an argument equation once its common head is frozen"
    (fun () ->
      let st = Term.create () in
      let family = Term.fresh_meta st and index = Term.fresh_meta st in
      let variable = variable 0 in
      let hole =
        Term.VFlex (index, [ Term.EApp { Term.operand_raw = variable } ])
      in
      let apply argument =
        Term.VFlex (family, [ Term.EApp { Term.operand_raw = argument } ])
      in
      Unify.equate st 1 (apply hole) (apply variable);
      assert_eq ~expected:false (Term.meta_solved st index);
      Term.freeze_meta st family;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:true (Unify.convertible st 1 hole variable);
      assert_eq ~expected:false (Term.meta_solved st family));
  it
    "should keep applied definitions shared across full solutions and \
     evaluation" (fun () ->
      let run eval_mode =
        let st = Term.create ~eval_mode () in
        let head =
          Term.add_global st ~name:"R" ~type_:set ~type_value:set_value
            Term.Axiom
        in
        st.Term.faces <- { st.faces with Term.path = head };
        let rec tower n v =
          if n = 0 then v
          else
            tower (n - 1)
              (Term.VDef
                 ( head,
                   [
                     Term.EApp { Term.operand_raw = v };
                     Term.EApp { Term.operand_raw = v };
                   ] ))
        in
        let rhs = tower 18 (variable 0) in
        let meta = Term.fresh_meta st in
        let before = Gc.allocated_bytes () in
        Unify.equate st 1
          (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = variable 0 } ]))
          rhs;
        let value =
          Eval.apply st (Option.get st.metas.(meta).Term.solution) (variable 2)
        in
        require
          (Gc.allocated_bytes () -. before < 12_000_000.)
          "expanded a shared application";
        let rec check n = function
          | Term.VDef (id, [ Term.EApp x; Term.EApp y ]) when id = head && n > 0
            ->
              let x = Eval.force_operand st x in
              let y = Eval.force_operand st y in
              if n = 18 then
                require (x == y) "evaluated the shared argument twice";
              check (n - 1) x
          | v ->
              equal_int ~expected:0 n;
              assert_eq ~expected:(variable 2) v
        in
        check 18 value;
        equal_int ~expected:0 st.depth
      in
      List.iter run
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should leave invalid neutral solutions to the ordinary occurrence checks"
    (fun () ->
      let st = Term.create () in
      let head =
        Term.add_global st ~name:"R" ~type_:set ~type_value:set_value Term.Axiom
      in
      st.Term.faces <- { st.faces with Term.path = head };
      let meta = Term.fresh_meta st
      and spine = [ Term.EApp { Term.operand_raw = variable 0 } ] in
      let test arg =
        Unify.probe_equate st 1
          (Term.VFlex (meta, spine))
          (Term.VDef (head, [ Term.EApp { Term.operand_raw = arg } ]))
      in
      assert_eq ~expected:Unify.Different (test (Term.VFlex (meta, spine)));
      assert_eq ~expected:Unify.Waits (test (variable 1));
      assert_eq ~expected:Unify.Waits (test (variable (-1)));
      assert_eq ~expected:Unify.Fits (test (variable 0));
      assert_eq ~expected:false (Term.meta_solved st meta);
      assert_eq ~expected:[] st.postponed;
      equal_int ~expected:0 st.depth);
  it "should share large constructor solutions only under the same binders"
    (fun () ->
      let check level eval_mode ~capture ~rewrite =
        let st = Term.create ~eval_mode () in
        let constructor, first, _ = pair st ~irrelevant:false in
        st.Term.faces <- { st.faces with Term.path = constructor };
        (if rewrite then
           let rule =
             Term.add_rewrite_rule st
               {
                 Term.proof = Term.erased;
                 Term.head = first;
                 Term.uninvertible = true;
                 Term.patterns = [ Term.Rewrite_variable 0 ];
                 Term.arity = 1;
                 Term.variables = 1;
                 Term.rhs = Term.Var 0;
               }
           in
           Term.activate_rewrite_rules st [ rule ]);
        let rec graph n =
          if n = 0 then variable 0
          else
            let child = graph (n - 1) in
            Term.VDef
              ( Term.erased,
                [
                  Term.EApp { Term.operand_raw = child };
                  Term.EApp { Term.operand_raw = child };
                  Term.EApp { Term.operand_raw = Term.VLit (Term.Nat n) };
                ] )
        in
        let shared = graph 14 in
        let under =
          Term.VLam
            ( Term.explicit "i",
              {
                Term.env = [ { Term.operand_raw = shared } ];
                Term.body = Term.Var 1;
              } )
        in
        let rhs =
          Term.VCon
            ( constructor,
              [
                { Term.operand_raw = under };
                {
                  Term.operand_raw =
                    Term.VCon
                      ( constructor,
                        [
                          { Term.operand_raw = shared };
                          { Term.operand_raw = shared };
                        ] );
                };
              ] )
        in
        let expected = Rename.rename_full st (-1) 1 rhs in
        let meta = Term.fresh_meta st in
        let solve () =
          Unify.equate st level
            (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = variable 0 } ]))
            rhs
        in
        if capture then
          Eval.with_operand_capture st ~quotation:Term.erased ~return:None solve
        else solve ();
        match st.metas.(meta).Term.solution with
        | Some
            (Term.VLam
              ( _,
                {
                  Term.body =
                    Term.App
                      ( Term.App (_, Term.App (Term.App (_, first), second)),
                        Term.Lam (_, inner) ) as body;
                  _;
                } )) ->
            assert_eq ~expected body;
            assert_eq ~expected:(not (capture || rewrite)) (first == second);
            require (first != inner) "reused a term under a different binder"
        | _ -> fail "expected a solution over one variable"
      in
      (* The same one-parameter solution comes from an identity inverse
         at level one and a sparse inverse under an extra variable. *)
      List.iter
        (fun level ->
          List.iter
            (fun mode -> check level mode ~capture:false ~rewrite:false)
            [ Term.Reference; Term.Projection; Term.Cached; Term.Native ];
          check level Term.Native ~capture:true ~rewrite:false;
          check level Term.Native ~capture:false ~rewrite:true)
        [ 1; 2 ]);
  it
    "should preserve occurrence, projection and scope checks in constructor \
     solutions" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let constructor, first, _ = pair st ~irrelevant:false in
        st.Term.faces <- { st.faces with Term.path = constructor };
        let meta = Term.fresh_meta st in
        let spine = [ Term.EApp { Term.operand_raw = variable 0 } ] in
        let try_field field =
          Unify.probe_equate st 1
            (Term.VFlex (meta, spine))
            (Term.VCon
               ( constructor,
                 [
                   { Term.operand_raw = field };
                   { Term.operand_raw = variable 0 };
                 ] ))
        in
        assert_eq ~expected:Unify.Different
          (try_field (Term.VFlex (meta, spine)));
        assert_eq ~expected:Unify.Waits
          (try_field (Term.VFlex (meta, Term.EProj (0, first) :: spine)));
        assert_eq ~expected:Unify.Waits (try_field (variable 1));
        assert_eq ~expected:Unify.Waits (try_field (variable (-1)));
        assert_eq ~expected:Unify.Fits (try_field (variable 0));
        equal_int ~expected:0 st.depth;
        assert_eq ~expected:[] st.postponed;
        assert_eq ~expected:false (Term.meta_solved st meta)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it
    "should discard an unrepresentable transport level without losing the \
     constructor solution" (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let constructor, _, _ = pair st ~irrelevant:false in
      st.Term.faces <- { st.faces with Term.path = constructor };
      let meta = Term.fresh_meta st in
      let b =
        {
          (Term.explicit "x") with
          Term.transport_levels =
            Term.Open_levels (Term.Meta meta, Term.Def Term.level_zero);
        }
      in
      let family =
        Term.VPi (b, set_value, { Term.env = []; Term.body = set })
      in
      Unify.equate st 0
        (Term.VFlex (meta, []))
        (Term.VCon
           ( constructor,
             [ { Term.operand_raw = family }; { Term.operand_raw = set_value } ]
           ));
      match Eval.force st (Term.VFlex (meta, [])) with
      | Term.VCon (_, { Term.operand_raw = Term.VPi (binder, _, _) } :: _) ->
          assert_eq ~expected:Term.Unknown_levels binder.Term.transport_levels
      | _ -> fail "missing function field");
  it "should propagate depth exhaustion during a constructor assignment"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native ~max_depth:32 () in
      let constructor, _, _ = pair st ~irrelevant:false in
      st.Term.faces <- { st.faces with Term.path = constructor };
      let meta = Term.fresh_meta st in
      let rec nest n =
        if n = 0 then set_value
        else
          Term.VCon
            ( constructor,
              [
                { Term.operand_raw = nest (n - 1) };
                { Term.operand_raw = set_value };
              ] )
      in
      let rhs = nest (st.max_depth + 1) in
      raises ~expected:"depth budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> Unify.equate st 0 (Term.VFlex (meta, [])) rhs);
      assert_eq ~expected:false (Term.meta_solved st meta));
  it "should leave a constructor assignment uninstalled on fuel exhaustion"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let constructor, _, _ = pair st ~irrelevant:false in
      st.Term.faces <- { st.faces with Term.path = constructor };
      let meta = Term.fresh_meta st in
      let b = Term.explicit "x" in
      let id =
        Term.add_global st ~name:"identity"
          ~type_:(Term.Pi (b, set, set))
          ~type_value:(eval st [] (Term.Pi (b, set, set)))
          (Term.Function
             {
               Term.tree = Some (Term.Bind (Term.Body (Term.Var 0)));
               Term.constant = None;
               Term.builtin = None;
             })
      in
      let body = Term.App (Term.Def id, Term.Var 0) in
      let rhs =
        Term.VCon
          ( constructor,
            [
              { Term.operand_raw = Term.VLam (b, { Term.env = []; Term.body }) };
              { Term.operand_raw = set_value };
            ] )
      in
      st.fuel <- 1;
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> Unify.equate st 0 (Term.VFlex (meta, [])) rhs);
      assert_eq ~expected:false (Term.meta_solved st meta));
  it "should ensure that solutions stay in scope and acyclic" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      (* ?m =?= x: the variable is not an argument of ?m, so it would escape. *)
      Unify.equate st 1 (Term.VFlex (meta, [])) (variable 0);
      require (not (Term.meta_solved st meta)) "a variable escaped its scope";
      equal_int ~expected:1 (List.length (Term.postponed st));
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let applied = Term.VFlex (meta, Term.spine_of [ variable 0 ]) in
      mismatch (fun () ->
          Unify.equate st 1 applied
            (Term.VPi
               (Term.explicit "_", applied, { Term.env = []; Term.body = set }))));
  it "should ensure that undecided equations are postponed, not guessed"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      (* ?m Set =?= Set: both λ _. Set and λ x. x are solutions. *)
      Unify.equate st 0
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = set_value } ]))
        set_value;
      require
        (not (Term.meta_solved st meta))
        "a non-pattern equation was guessed";
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 0
        (Term.VFlex (meta, []))
        (eval st [] (Term.Lam (Term.explicit "x", Term.Var 0)));
      require (Unify.retry st = None) "the postponed equation failed";
      equal_int ~expected:0 (List.length (Term.postponed st));
      (* A postponed equation that turns out false is reported by retry. *)
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      Unify.equate st 0
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = set_value } ]))
        set_value;
      Unify.equate st 0
        (Term.VFlex (meta, []))
        (eval st [] (Term.Lam (Term.explicit "x", Term.Def Term.level_type)));
      require (Unify.retry st <> None) "a false postponed equation was accepted")
