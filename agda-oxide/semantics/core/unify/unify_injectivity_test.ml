let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let set, set_value, eval, variable =
  Unify_fixture_test.(set, set_value, eval, variable)

let selection, naturals = Unify_fixture_test.(selection, naturals)

let enumeration, function_of, on_nat =
  Unify_fixture_test.(enumeration, function_of, on_nat)

let register it =
  it
    "should infer an unused input even when both long calls return the same \
     variable" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        st.retain_calls <- true;
        let nat, _, _ = naturals st in
        let pi t body = Term.Pi (Term.explicit "x", t, body) in
        let rec bind n tree =
          if n = 0 then tree else Term.Bind (bind (n - 1) tree)
        in
        let rec arrow n body =
          if n = 0 then body else pi set (arrow (n - 1) body)
        in
        (* Only the other branch returns the first argument. *)
        let cases = Iarray.of_list [ (Term.Nat 0, Term.Body (Term.Var 4)) ] in
        let split =
          Term.Split_literal
            { slot = 5; cases; fallback = Term.Body (Term.Var 5) }
        in
        let id =
          function_of st "pick" (arrow 5 (pi (Term.Def nat) set)) (bind 6 split)
        in
        st.scope.completed_globals <- Term.global_count st;
        let x = variable 0 and y = variable 1 in
        let call first =
          let args = [ first; y; y; y; y; Term.VLit (Term.Nat 0) ] in
          let image = Eval.force st (Eval.apply_global st id args) in
          assert_eq ~expected:y image;
          Term.VCall (id, Term.spine_of args, image)
        in
        let m = Term.fresh_meta st in
        let hole = Term.VFlex (m, Term.spine_of [ x; y ]) in
        Unify.equate st 2 (call hole) (call x);
        assert_eq ~expected:x (Eval.force st hole);
        Unify_fixture_test.mismatch (fun () -> Unify.equate st 2 hole y);
        assert_eq ~expected:[] st.postponed
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should recheck all builder inputs after solving a record argument"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        st.retain_calls <- true;
        let arrow result = Term.Pi (Term.explicit "x", set, result) in
        let field name = (name, false, fun _ -> set) in
        let data, make =
          Unify_fixture_test.record_fixture st ~name:"Triple" ~parameters:0 set
            (fun id -> arrow (arrow (arrow (Term.Def id))))
            [ field "fst"; field "snd"; field "third" ]
        in
        let body =
          List.fold_left
            (fun t i -> Term.App (t, Term.Var i))
            (Term.Con make) [ 3; 2; 1 ]
        in
        let builder =
          function_of st "build"
            (arrow (arrow (arrow (arrow (Term.Def data)))))
            (Term.Bind (Term.Bind (Term.Bind (Term.Bind (Term.Body body)))))
        in
        st.scope.completed_globals <- Term.global_count st;
        let x = variable 0 and y = variable 1 in
        let call head last =
          let args = [ head; x; y; last ] in
          let image = Eval.force st (Eval.apply_global st builder args) in
          Term.VCall (builder, Term.spine_of args, image)
        in
        (* Reject the image fallback to isolate the argument check. *)
        let engine =
          { Unify.engine with unify = (fun _ _ _ _ _ -> raise Term.Mismatch) }
        in
        let attempt ~expected last =
          let m = Term.fresh_meta st in
          let unknown = Term.VFlex (m, Term.spine_of [ x; y ]) in
          let #(ok, _, _) =
            Unify.Injectivity.compare_calls engine st 2 (call unknown last)
              (call x x)
          in
          assert_eq ~expected ok;
          assert_eq ~expected (Term.meta_solved st m);
          assert_eq ~expected:[] st.postponed;
          equal_int ~expected:0 st.depth;
          equal_int ~expected:0 st.argument_depth
        in
        attempt ~expected:false y;
        attempt ~expected:true x
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should compare the arguments of a known record only to infer one"
    (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let record_type, make =
        Unify_fixture_test.record_fixture st ~name:"Order" ~parameters:0 set
          (fun id -> Term.Pi (Term.explicit "below", set, Term.Def id))
          [ ("below", false, fun _ -> set) ]
      in
      let below = (Term.datatype_info st record_type).projections.(0) in
      (Term.global st below).projection_status <- Term.Projection_at 0;
      let record value = Term.VCon (make, Unify_fixture_test.cells [ value ]) in
      let hole () = Term.VFlex (Term.fresh_meta st, []) in
      let x = variable 0 and y = variable 1 in
      let same ?(left = record x) ?(right = record x) ?(rest = [ y ]) argument =
        Unify.same_known_record st below
          (Term.spine_of (left :: argument :: rest))
          (Term.spine_of (right :: x :: rest))
      in
      assert_eq ~expected:false (same (hole ()));
      st.call_inference <- Term.Lossy;
      assert_eq ~expected:true (same (hole ()));
      assert_eq ~expected:true (same ~rest:[] (hole ()));
      (* Nothing is unknown, so the arguments can hold unrelated proofs. *)
      assert_eq ~expected:false (same y);
      assert_eq ~expected:false (same ~left:(record y) (hole ()));
      assert_eq ~expected:false (same ~left:(hole ()) (hole ()));
      (* Two copies of a closed lambda agree. Reading a captured cell or
         having another body keeps them apart. *)
      let lambda env index =
        record
          (Term.VLam
             ( Term.explicit "p",
               {
                 Term.env = Unify_fixture_test.cells env;
                 body = Term.App (Term.Var index, Term.Var index);
               } ))
      in
      let lambdas left right = same ~left ~right (hole ()) in
      assert_eq ~expected:true (lambdas (lambda [ x ] 0) (lambda [] 0));
      assert_eq ~expected:false (lambdas (lambda [ x ] 1) (lambda [ y ] 1));
      assert_eq ~expected:false (lambdas (lambda [ x ] 0) (lambda [ x ] 1));
      equal_int ~expected:0 st.solved);
  it "should compare a call exposed by a solution before computing polarity"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        st.retain_calls <- true;
        let nat, _, _ = naturals st in
        let pi t body = Term.Pi (Term.explicit "x", t, body) in
        let type_ = pi set (pi (Term.Def nat) (pi set set)) in
        let body = Term.Body (Term.Var 0) in
        let cases = Iarray.init 128 (fun n -> (Term.Nat n, body)) in
        let split = Term.Split_literal { slot = 1; cases; fallback = body } in
        let id =
          function_of st "pick" type_ (Term.Bind (Term.Bind (Term.Bind split)))
        in
        let app x =
          Term.VCall
            (id, Term.spine_of [ variable 0; Term.VLit (Term.Nat 2); x ], x)
        in
        let meta = Term.fresh_meta st in
        let hole =
          Term.VFlex (meta, Term.spine_of [ variable 0; variable 1 ])
        in
        let lam t = Term.Lam (Term.explicit "x", t) in
        let fn = Term.App (Term.Def id, Term.Var 1) in
        let fn = Term.App (fn, Term.Lit (Term.Nat 2)) in
        let value = eval st [] (lam (lam (Term.App (fn, Term.Var 0)))) in
        Unify.set_solution st meta value;
        (match Eval.expose_solution st hole with
        | Term.VCall (f, _, _) when f = id -> ()
        | _ -> fail "missing retained call");
        let start = st.fuel in
        Unify.equate st 3 (app (variable 1)) hole;
        Unify.equate st 3 hole (app (variable 1));
        require (start - st.fuel < 96) "expanded a matching call";
        Unify_fixture_test.mismatch (fun () ->
            Unify.equate st 3 hole (app (variable 2)));
        assert_eq ~expected:[] st.postponed;
        assert_eq ~expected:0 st.depth
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should check both applications before inverting a projected selector"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let nat, _, _ = naturals st in
        let pair, first, second =
          Unify_fixture_test.pair st ~irrelevant:false
        in
        let data = Term.Def (Term.constructor_info st pair).datatype in
        let arrow d c = Term.Pi (Term.explicit "_", d, c) in
        let tree =
          Term.Split
            {
              slot = 2;
              data = nat;
              branches =
                [:
                  Some (0, Term.Body (Term.Var 2));
                  Some (1, Term.Body (Term.Var 2));
                :];
              index_refinements = None;
            }
        in
        let pick =
          function_of st "pick"
            (arrow data (arrow data (arrow (Term.Def nat) data)))
            (Term.Bind (Term.Bind (Term.Bind tree)))
        in
        let hole = Term.fresh_meta st in
        let args last = Term.spine_of [ variable 0; variable 1; last ] in
        let field = Term.EProj (0, first) in
        let input = Term.VFlex (hole, Term.spine_of [ variable 2 ]) in
        let lhs = field :: args input in
        let rhs proj =
          Term.VBlocked (pick, proj :: args (variable 2), Term.rigid)
        in
        let try_field proj =
          Unify.use_injectivity st 3 pick lhs hole (rhs proj)
        in
        assert_eq ~expected:false (try_field (Term.EProj (1, second)));
        assert_eq ~expected:false
          (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
             (fun () -> try_field field));
        st.inversion_depth <- st.max_inversion_depth;
        assert_eq ~expected:false (try_field field);
        st.inversion_depth <- 0;
        assert_eq ~expected:false (Term.meta_solved st hole);
        assert_eq ~expected:Unify.Fits
          (Unify.trial ~commit:false st (fun () ->
               assert_eq ~expected:true (try_field field)));
        assert_eq ~expected:false (Term.meta_solved st hole);
        assert_eq ~expected:true (try_field field);
        assert_eq ~expected:(variable 2) (Eval.force st input);
        assert_eq ~expected:0 st.inversion_depth;
        assert_eq ~expected:[] st.postponed
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it
    "should defer an expensive prefix when a later split still needs a solution"
    (fun () ->
      let check eval_mode reverse =
        let st = Term.create ~eval_mode () in
        let select, chosen =
          selection ~result_type:(fun data -> Term.Def data) st
        in
        let data =
          match chosen with
          | Term.VCon (id, _) -> (Term.constructor_info st id).Term.datatype
          | _ -> fail "missing choice constructor"
        in
        (* [pick A chosen x = x]. Inversion cannot pick a clause when
           the result could be another application of [pick]. *)
        let arrow a b = Term.Pi (Term.explicit "_", a, b) in
        let split =
          Term.Split
            {
              slot = 1;
              data;
              branches = [: Some (0, Term.Body (Term.Var 0)) :];
              index_refinements = None;
            }
        in
        let pick =
          function_of st "pick"
            (arrow set (arrow (Term.Def data) (arrow set set)))
            (Term.Bind (Term.Bind (Term.Bind split)))
        in
        let call x y =
          let args =
            List.init 128 (fun i ->
                Term.EApp { Term.operand_raw = Term.VLit (Term.Nat i) })
          in
          Eval.apply_global st pick [ Term.VRigid (0, args); x; y ]
        in
        let alias = Term.fresh_meta st and m = Term.fresh_meta st in
        let stuck = call (select (variable 1) chosen) (variable 2) in
        let blocked = call (Term.VFlex (alias, [])) stuck in
        Unify.set_solution st alias (Term.VFlex (m, []));
        let left, right =
          if reverse then (stuck, blocked) else (blocked, stuck)
        in
        Term.set_origin st 17;
        let before = st.Term.fuel in
        Unify.equate st 3 left right;
        require (before - st.fuel < 64) "read the prefix before postponing";
        require
          (match st.scope.flexible_scrutinee with
          | Null -> true
          | This _ -> false)
          "retained a split after postponement";
        assert_eq ~expected:false (Term.meta_solved st m);
        equal_int ~expected:1 (List.length st.postponed);
        let q = List.hd st.postponed in
        require (q.left == left && q.right == right) "lost a postponed operand";
        equal_int ~expected:17 q.origin;
        assert_eq ~expected:Unify.Fits
          (Unify.trial ~commit:false st (fun () ->
               Unify.set_solution st m chosen;
               Unify.wake st));
        assert_eq ~expected:false (Term.meta_solved st m);
        assert_eq ~expected:None (Unify.retry st);
        equal_int ~expected:1 (List.length st.postponed);
        Unify.set_solution st m chosen;
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected:[] st.postponed
      in
      List.iter
        (fun mode ->
          check mode false;
          check mode true)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should bound the read probe and discard its split observation" (fun () ->
      let st = Term.create () in
      let select, chosen = selection st in
      let alias = Term.fresh_meta st and m = Term.fresh_meta st in
      let hole = Term.VFlex (m, []) in
      let apply x =
        Term.VFlex (alias, [ Term.EApp { Term.operand_raw = x } ])
      in
      let input = apply hole in
      Unify.set_solution st alias
        (eval st [] (Term.Lam (Term.explicit "x", Term.Var 0)));
      let probe x n =
        let args y =
          List.init n (fun _ -> Term.EApp { Term.operand_raw = chosen })
          @ [ Term.EApp { Term.operand_raw = y } ]
        in
        Unify.blocked_read st (args x) (args (variable 0))
      in
      let check () =
        assert_eq ~expected:false (probe input 0);
        ignore (select input set_value);
        assert_eq ~expected:true (probe input 7);
        assert_eq ~expected:false (probe input 8);
        assert_eq ~expected:false (probe (apply (variable 0)) 0);
        assert_eq ~expected:true (probe hole 0);
        assert_eq ~expected:false
          (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
             (fun () -> probe input 0));
        assert_eq ~expected:Unify.Fits
          (Unify.trial ~commit:false st (fun () ->
               Unify.set_solution st m chosen;
               assert_eq ~expected:false (probe input 0)));
        assert_eq ~expected:true (probe input 0);
        st.fuel <- 0;
        ignore (probe input 0)
      in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> Eval.with_record_lines st check);
      require
        (match st.scope.flexible_scrutinee with
        | Null -> true
        | This _ -> false)
        "retained a split after exhaustion";
      st.fuel <- 100;
      let rule =
        Term.add_rewrite_rule st
          {
            Term.proof = Term.erased;
            Term.head = Term.level_zero;
            Term.uninvertible = true;
            Term.patterns = [ Term.Rewrite_variable 0 ];
            Term.arity = 1;
            Term.variables = 1;
            Term.rhs = Term.Var 0;
          }
      in
      Eval.with_record_lines st (fun () ->
          Term.activate_rewrite_rules st [ rule ];
          assert_eq ~expected:false (probe hole 0)));
  it "should require an active absurd helper on both sides" (fun () ->
      let st = Term.create () in
      let arrow = Term.Pi (Term.explicit "x", set, set) in
      let helper name =
        function_of st name arrow (Term.Bind Term.Unreachable)
      in
      let a = helper "λ-1" and b = helper "λ-2" in
      let left =
        Term.VBlocked
          (a, [ Term.EApp { Term.operand_raw = variable 0 } ], Term.rigid)
      and right =
        Term.VBlocked
          (b, [ Term.EApp { Term.operand_raw = variable 1 } ], Term.rigid)
      in
      let compare expected =
        assert_eq ~expected (Unify.convertible st 2 left right)
      in
      compare false;
      (Term.global st a).Term.absurd_lambda <- true;
      compare false;
      (Term.global st b).Term.absurd_lambda <- true;
      compare true;
      (Term.global st a).Term.sealed <- true;
      compare false);
  it "should group the clauses of a function by the head each returns"
    (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let nat, zero, suc = naturals st in
      let three, constructors = enumeration st in
      let a = constructors.(0) and b = constructors.(1) in
      let arrow = Term.Pi (Term.explicit "n", Term.Def nat, Term.Def three) in
      let inverse tree =
        Unify.clause_inverse st (function_of st "f" arrow tree)
      in
      let heads tree =
        Option.map
          (List.map (fun (clause : Unify.clause) -> clause.result))
          (inverse tree)
      in
      assert_eq
        ~expected:
          (Some
             [
               {
                 Unify.patterns = [ Unify.Constructor (zero, []) ];
                 variables = 0;
                 result = Unify.Head_constant a;
                 arity = 1;
               };
               {
                 patterns = [ Unify.Constructor (suc, [ Unify.Any 0 ]) ];
                 variables = 1;
                 result = Unify.Head_constant b;
                 arity = 1;
               };
             ])
        (inverse (on_nat nat (Term.Body (Term.Con a)) (Term.Body (Term.Con b))));
      (* Without a proper match there is nothing to invert. *)
      assert_eq ~expected:None (heads (Term.Bind (Term.Body (Term.Con a))));
      (* Two clauses with unknown heads make it not injective. *)
      let unknown = Term.Body (Term.Lam (Term.explicit "x", Term.Var 0)) in
      assert_eq ~expected:None (heads (on_nat nat unknown unknown));
      assert_eq
        ~expected:(Some [ Unify.Head_unknown; Unify.Head_constant b ])
        (heads (on_nat nat unknown (Term.Body (Term.Con b))));
      (* A variable bound inside a constructor pattern is not an argument. *)
      assert_eq ~expected:None
        (heads (on_nat nat (Term.Body (Term.Con a)) (Term.Body (Term.Var 0))));
      (* A literal with the natural builtins bound has a constructor head. *)
      assert_eq
        ~expected:(Some [ Unify.Head_constant zero; Unify.Head_constant suc ])
        (heads
           (on_nat nat (Term.Body (Term.Lit (Term.Nat 0)))
              (Term.Body (Term.Lit (Term.Nat 2)))));
      (* Sorts, function types, datatypes, and postulates are rigid heads;
         an argument returned unchanged is a head at its position. *)
      let postulate = function_of st "p" set (Term.Body (Term.Def three)) in
      let axiom =
        Term.add_global st ~name:"q" ~type_:(Term.Def nat)
          ~type_value:(eval st [] (Term.Def nat))
          Term.Axiom
      in
      assert_eq
        ~expected:(Some [ Unify.Head_sort; Unify.Head_pi ])
        (heads
           (on_nat nat (Term.Body set)
              (Term.Body (Term.Pi (Term.explicit "x", set, set)))));
      assert_eq
        ~expected:
          (Some [ Unify.Head_constant three; Unify.Head_constant axiom ])
        (heads
           (on_nat nat (Term.Body (Term.Def postulate))
              (Term.Body (Term.Def axiom))));
      assert_eq
        ~expected:(Some [ Unify.Head_constant a; Unify.Head_argument 0 ])
        (Option.map
           (List.map (fun (clause : Unify.clause) -> clause.result))
           (Unify.clause_inverse st
              (function_of st "g"
                 (Term.Pi
                    ( Term.explicit "n",
                      Term.Def nat,
                      Term.Pi (Term.explicit "m", Term.Def nat, Term.Def nat) ))
                 (Term.Bind
                    (Term.Bind
                       (Term.Split
                          {
                            slot = 1;
                            data = nat;
                            branches =
                              [:
                                Some (0, Term.Body (Term.Con a));
                                Some (1, Term.Body (Term.Var 2));
                              :];
                            index_refinements = None;
                          }))))));
      (* An applied variable has no head, and an impossible clause none at
         all. A single-clause function is unfolded through its argument. *)
      assert_eq
        ~expected:(Some [ Unify.Head_unknown; Unify.Head_constant b ])
        (heads
           (on_nat nat
              (Term.Body (Term.App (Term.Var 0, Term.Lit (Term.Nat 1))))
              (Term.Body (Term.Con b))));
      assert_eq ~expected:(Some [ Unify.Head_constant b ])
        (heads (on_nat nat Term.Unreachable (Term.Body (Term.Con b))));
      let identity =
        function_of st "identity"
          (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat))
          (Term.Bind (Term.Body (Term.Var 0)))
      in
      assert_eq
        ~expected:(Some [ Unify.Head_constant a; Unify.Head_constant b ])
        (heads
           (on_nat nat
              (Term.Body (Term.App (Term.Def identity, Term.Con a)))
              (Term.Body (Term.Con b))));
      (* A literal split on a computed value has an unknown head, and a
         variable matched against a literal has the literal's head. *)
      assert_eq
        ~expected:(Some [ Unify.Head_unknown; Unify.Head_constant b ])
        (heads
           (on_nat nat
              (Term.Bound
                 ( Term.Lit (Term.Nat 0),
                   Term.Split_literal
                     {
                       slot = 1;
                       cases = [::];
                       fallback = Term.Body (Term.Con a);
                     } ))
              (Term.Body (Term.Con b))));
      assert_eq
        ~expected:(Some [ Unify.Head_constant suc; Unify.Head_constant b ])
        (heads
           (Term.Bind
              (Term.Split_literal
                 {
                   slot = 0;
                   cases = [: (Term.Nat 3, Term.Body (Term.Var 0)) :];
                   fallback = Term.Body (Term.Con b);
                 })));
      (* Literal cases and their fallback are clauses of their own. *)
      let literal =
        Term.Bind
          (Term.Split_literal
             {
               slot = 0;
               cases = [: (Term.Nat 3, Term.Body (Term.Con a)) :];
               fallback = Term.Body (Term.Con b);
             })
      in
      assert_eq
        ~expected:
          (Some
             [
               ([ Unify.Literal (Term.Nat 3) ], Unify.Head_constant a);
               ([ Unify.Any 0 ], Unify.Head_constant b);
             ])
        (Option.map
           (List.map (fun (clause : Unify.clause) ->
                (clause.patterns, clause.result)))
           (inverse literal));
      (* A split on a computed value, as with-abstraction makes, and a
         copattern clause have unknown heads. *)
      assert_eq
        ~expected:(Some [ Unify.Head_unknown; Unify.Head_constant b ])
        (heads
           (on_nat nat
              (Term.Bound
                 ( Term.Lit (Term.Nat 0),
                   Term.Split
                     {
                       slot = 1;
                       data = nat;
                       branches = [: Some (0, Term.Body (Term.Con a)) :];
                       index_refinements = None;
                     } ))
              (Term.Body (Term.Con b))));
      assert_eq
        ~expected:(Some [ Unify.Head_unknown; Unify.Head_constant b ])
        (heads
           (on_nat nat
              (Term.Copattern { record = three; fields = [::] })
              (Term.Body (Term.Con b))));
      (* An index refinement makes an earlier variable a dot pattern. *)
      let forced =
        Term.Bind
          (Term.Bind
             (Term.Split
                {
                  slot = 1;
                  data = nat;
                  branches =
                    [:
                      Some (0, Term.Body (Term.Var 1));
                      Some (1, Term.Body (Term.Con b));
                    :];
                  index_refinements =
                    Some
                      [:
                        [ (1, Term.Lit (Term.Nat 0)) ];
                        [ (2, Term.App (Term.Con suc, Term.Var 0)) ];
                      :];
                }))
      in
      assert_eq
        ~expected:
          (Some
             [
               ( [
                   Unify.Dot
                     (Term.Lit (Term.Nat 0), [ Unify.Unused; Unify.Unused ]);
                   Unify.Constructor (zero, []);
                 ],
                 Unify.Head_constant zero );
               ( [
                   Unify.Dot
                     ( Term.App (Term.Con suc, Term.Var 0),
                       [
                         Unify.Pattern (Unify.Any 0); Unify.Unused; Unify.Unused;
                       ] );
                   Unify.Constructor (suc, [ Unify.Any 0 ]);
                 ],
                 Unify.Head_constant b );
             ])
        (Option.map
           (List.map (fun (clause : Unify.clause) ->
                (clause.patterns, clause.result)))
           (Unify.clause_inverse st
              (function_of st "forced"
                 (Term.Pi
                    ( Term.explicit "n",
                      Term.Def nat,
                      Term.Pi (Term.explicit "m", Term.Def nat, Term.Def nat) ))
                 forced))))
