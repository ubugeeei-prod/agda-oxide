let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let cells, set, set_value, eval, variable =
  Unify_fixture_test.(cells, set, set_value, eval, variable)

let mismatch = Unify_fixture_test.mismatch
let naturals, literal_cases = Unify_fixture_test.(naturals, literal_cases)
let function_of = Unify_fixture_test.function_of

(* Parallel declaration checking calls conversion through both routes. *)
let _ @ portable = Unify.equate_types
let _ @ portable = Unify.retry

let register it =
  it "should compare projections using only a sealed function's public type"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode ~max_steps:8192 () in
        let unit, _ = Unify_fixture_test.unit_record st in
        let ctor, fst, snd = Unify_fixture_test.pair st ~irrelevant:false in
        let pair = (Term.constructor_info st ctor).datatype in
        let opaque name domain result =
          let type_ = Term.Pi (Term.explicit "x", domain, Term.Def result) in
          let id =
            Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
              (Term.Function { tree = None; constant = None; builtin = None })
          in
          (Term.global st id).sealed <- true;
          id
        in
        let hidden = opaque "proof" set unit in
        let family = opaque "family" (Term.Def unit) pair in
        let app ?(blocked = -1) id x =
          let blocker = if blocked = -1 then Term.undefined id else blocked in
          Term.VBlocked (id, Term.spine_of [ x ], blocker)
        in
        let field ?(index = 0) ?(projection = fst) ?blocked i =
          Eval.project st
            (app family (app ?blocked hidden (variable i)))
            index projection
        in
        let compare x y =
          Unify.equate_types st
            ~variable_type:Unify_fixture_test.no_variable_type 2 x y
        in
        let left = field 0 and right = field 1 in
        mismatch (fun () -> Unify.equate st 2 left right);
        compare left right;
        mismatch (fun () -> compare left (field ~index:1 ~projection:snd 1));
        mismatch (fun () -> compare left (field ~projection:snd 1));
        let open_ = Term.fresh_meta st in
        mismatch (fun () ->
            Unify.equate_argument st
              ~variable_type:Unify_fixture_test.no_variable_type 2
              (Term.VDef (unit, []))
              (app hidden (variable 0))
              (app ~blocked:open_ hidden (variable 1)));
        (Term.global st family).sealed <- false;
        mismatch (fun () -> compare left right);
        (Term.global st family).sealed <- true;
        (Term.global st hidden).sealed <- false;
        mismatch (fun () -> compare left right);
        (Term.global st hidden).sealed <- true;
        (Term.datatype_info st unit).eta <- false;
        mismatch (fun () -> compare left right);
        assert_eq ~expected:[] st.postponed;
        (Term.datatype_info st unit).eta <- true;
        compare left (field ~blocked:open_ 1);
        equal_int ~expected:1 (List.length st.postponed);
        assert_eq ~expected:false (Term.meta_solved st open_)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should compare rigid calls at their instantiated singleton result"
    (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let nat, zero, _ = naturals st in
      let unit, tt = Unify_fixture_test.unit_record st in
      let compare ty left right =
        Unify.equate_argument st
          ~variable_type:Unify_fixture_test.no_variable_type 0 ty left right
      in
      let functions result constructor =
        let type_ =
          Term.Pi (Term.explicit "n", Term.Def nat, Term.Def result)
        in
        let body = Term.Body (Term.Con constructor) in
        let split name =
          let tree = Unify_fixture_test.on_nat nat body body in
          Term.VDef (function_of st name type_ tree, [])
        in
        (eval st [] type_, split "left", split "right")
      in
      let type_, left, right = functions unit tt in
      compare type_ left right;
      let meta = Term.fresh_meta st in
      let apply f = Eval.apply st f (Term.VFlex (meta, [])) in
      mismatch (fun () ->
          compare (Term.VDef (unit, [])) (apply left) (apply right));
      assert_eq ~expected:false (Term.meta_solved st meta);
      (Term.datatype_info st unit).eta <- false;
      mismatch (fun () -> compare type_ left right);
      let nat_type, f, g = functions nat zero in
      mismatch (fun () -> compare nat_type f g));
  it "should skip an argument that no clause uses in a stuck call" (fun () ->
      (* Upstream polarity makes such an argument [Nonvariant], and
         [compareElims] ignores it: [f x ?m = f x k] leaves [?m] open, and
         [f x y = f x z] holds. A used argument is compared. *)
      let check body ~expected =
        let st = Term.create () in
        let nat, _, _ = naturals st in
        let call =
          literal_cases st nat
            [: (Term.Nat 0, body) :]
            (Term.Body (Term.Lit (Term.Nat 9)))
        in
        let meta = Term.fresh_meta st in
        let context =
          [
            Term.EApp { Term.operand_raw = variable 2 };
            Term.EApp { Term.operand_raw = variable 1 };
            Term.EApp { Term.operand_raw = variable 0 };
          ]
        in
        Unify.equate st 3
          (call (variable 0) (Term.VFlex (meta, context)))
          (call (variable 0) (variable 1));
        assert_eq ~expected (Term.meta_solved st meta);
        Unify.equate st 3
          (call (variable 0) (variable 1))
          (call (variable 0) (variable 2))
      in
      check (Term.Body (Term.Lit (Term.Nat 1))) ~expected:false;
      mismatch (fun () -> check (Term.Body (Term.Var 0)) ~expected:true));
  it "should compare calls of a function that awaits its clauses" (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let nat, _, _ = naturals st in
      let declare name =
        let type_ = Term.Pi (Term.explicit "n", Term.Def nat, set) in
        Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
          (Term.Function
             { Term.tree = None; Term.constant = None; Term.builtin = None })
      in
      let pending = declare "F" and other = declare "G" in
      let call id blocker argument =
        Term.VBlocked
          ( id,
            [ Term.EApp { Term.operand_raw = argument } ],
            Term.undefined blocker )
      in
      let meta = Term.fresh_meta st in
      (* Upstream does not block on missing clauses: it compares arguments. *)
      Unify.equate st 1
        (call pending pending
           (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = variable 0 } ])))
        (call pending pending (variable 0));
      require
        (Unify.convertible st 1
           (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = variable 0 } ]))
           (variable 0))
        "the argument was not compared";
      mismatch (fun () ->
          Unify.equate st 1
            (call pending pending (Term.VLit (Term.Nat 1)))
            (call pending pending (Term.VLit (Term.Nat 0))));
      (* So does a call stuck on another function's missing clauses, as
         [fresh ?x (fromList rs)] while [fromList] is being defined. *)
      let other_meta = Term.fresh_meta st in
      Unify.equate st 1
        (call pending other
           (Term.VFlex
              (other_meta, [ Term.EApp { Term.operand_raw = variable 0 } ])))
        (call pending other (variable 0));
      assert_eq ~expected:true (Term.meta_solved st other_meta);
      (* A call waiting for a metavariable is not compared by arguments. *)
      let blocker = Term.fresh_meta st and waiting = Term.fresh_meta st in
      Unify.equate st 1
        (Term.VBlocked
           ( pending,
             [
               Term.EApp
                 {
                   Term.operand_raw =
                     Term.VFlex
                       (waiting, [ Term.EApp { Term.operand_raw = variable 0 } ]);
                 };
             ],
             blocker ))
        (Term.VBlocked
           (pending, [ Term.EApp { Term.operand_raw = variable 0 } ], blocker));
      assert_eq ~expected:false (Term.meta_solved st waiting));
  it "should count neither own recursive arguments nor solved metavariables"
    (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let nat, _, _ = naturals st in
      let n = Term.Def nat in
      let arrows =
        Term.Pi (Term.explicit "x", n, Term.Pi (Term.explicit "y", n, n))
      in
      let nonvariant ?(type_ = arrows) body =
        let id =
          Term.add_global st ~name:"f" ~type_ ~type_value:(eval st [] type_)
            (Term.Function
               { Term.tree = None; Term.constant = None; Term.builtin = None })
        in
        (match (Term.global st id).Term.definition with
        | Term.Function fn ->
            fn.Term.tree <-
              Some (Term.Bind (Term.Bind (Term.Body (body (Term.Def id)))))
        | _ -> failwith "expected a function");
        Unify.nonvariant_arguments st id
      in
      let call self first second = Term.App (Term.App (self, first), second) in
      (* Upstream's occurrence graph: an argument passed on in its own
         position by a recursive call is unused. *)
      equal_int ~expected:0b11
        (nonvariant (fun self -> call self (Term.Var 1) (Term.Var 0)));
      equal_int ~expected:0
        (nonvariant (fun self -> call self (Term.Var 0) (Term.Var 1)));
      equal_int ~expected:0b10
        (nonvariant (fun self ->
             call self (Term.App (Term.Def nat, Term.Var 1)) (Term.Var 0)));
      (* A metavariable solved after the clauses were checked is read
         through its solution, which here ignores both arguments. *)
      let solved = Term.fresh_meta st in
      Unify.equate st 2
        (Term.VFlex
           ( solved,
             [
               Term.EApp { Term.operand_raw = variable 1 };
               Term.EApp { Term.operand_raw = variable 0 };
             ] ))
        (Term.VLit (Term.Nat 0));
      let applied = call (Term.Meta solved) (Term.Var 1) (Term.Var 0) in
      equal_int ~expected:0b11 (nonvariant (fun _ -> applied));
      let constant = Term.fresh_meta st in
      Unify.equate st 0 (Term.VFlex (constant, [])) (Term.VLit (Term.Nat 0));
      equal_int ~expected:0b11 (nonvariant (fun _ -> Term.Meta constant));
      let open_meta = Term.fresh_meta st in
      equal_int ~expected:0
        (nonvariant (fun _ ->
             call (Term.Meta open_meta) (Term.Var 1) (Term.Var 0)));
      (* So is one in the type of a later argument. *)
      let typed =
        Term.Pi
          ( Term.explicit "x",
            n,
            Term.Pi
              ( Term.explicit "y",
                Term.App (Term.App (Term.Meta solved, Term.Var 0), Term.Var 0),
                n ) )
      in
      equal_int ~expected:0b1 (nonvariant ~type_:typed (fun _ -> Term.Var 0));
      (* Only solved metavariables change; every other form is kept. *)
      let kept =
        Term.Lam
          ( Term.explicit "z",
            Term.Pi
              ( Term.explicit "w",
                Term.Proj (Term.Var 0, 0, 0),
                Term.App
                  ( Term.App
                      ( Term.Sort (Term.Universe (Term.Var 1)),
                        Term.Sort (Term.Proposition (Term.Lit (Term.Nat 1))) ),
                    Term.App
                      ( Term.Sort (Term.Strict (Term.Con 0)),
                        Term.Sort Term.Size_universe ) ) ) )
      in
      assert_eq ~expected:kept (Unify.instantiate_solved st 0 kept);
      assert_eq ~expected:(Term.Lit (Term.Nat 0))
        (Unify.instantiate_solved st 2 applied));
  it "should share unchanged application prefixes when reading solutions"
    (fun () ->
      let st = Term.create () in
      let solved = Term.fresh_meta st and pending = Term.fresh_meta st in
      Unify.equate st 0 (Term.VFlex (solved, [])) (Term.VLit (Term.Nat 17));
      let rec apply n term =
        if n = 0 then term else apply (n - 1) (Term.App (term, Term.Var 0))
      in
      let prefix = apply 512 (Term.Meta pending) in
      let last = Term.App (Term.Var 0, Term.Meta solved) in
      let term = Term.App (prefix, last) in
      (match Unify.instantiate_solved st 1 term with
      | Term.App (fn, argument) ->
          require (fn == prefix) "rebuilt an unchanged application prefix";
          assert_eq
            ~expected:(Term.App (Term.Var 0, Term.Lit (Term.Nat 17)))
            argument
      | _ -> fail "lost an open application");
      assert_eq ~expected:false (Term.meta_solved st pending));
  it "should count only used arguments of a fully applied visible alias"
    (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let binder = Term.explicit "_" in
      let binary = Term.Pi (binder, set, Term.Pi (binder, set, set)) in
      let define name type_ body =
        function_of st name type_ (Term.Bind (Term.Bind (Term.Body body)))
      in
      let second = define "second" binary (Term.Var 0) in
      let call id = Term.App (Term.App (Term.Def id, Term.Var 1), Term.Var 0) in
      let mask term =
        Unify.nonvariant_arguments st (define "caller" binary term)
      in
      equal_int ~expected:0b01 (mask (call second));
      equal_int ~expected:0b10
        (mask (Term.App (Term.App (Term.Def second, Term.Var 0), Term.Var 1)));
      equal_int ~expected:0b10 (mask (Term.App (Term.Def second, Term.Var 1)));
      equal_int ~expected:0 (mask (Term.App (call second, Term.Var 0)));
      let nested = define "nested" binary (call second) in
      equal_int ~expected:0 (mask (call nested));
      let dependent =
        Term.Pi (binder, set, Term.Pi (binder, Term.Var 0, Term.Var 1))
      in
      equal_int ~expected:0
        (mask (call (define "dependent" dependent (Term.Var 0))));
      (Term.global st second).Term.sealed <- true;
      equal_int ~expected:0 (mask (call second)));
  it "should reuse only complete polarity analyses with the same solutions"
    (fun () ->
      let run eval_mode =
        let st = Term.create ~eval_mode () in
        let binder = Term.explicit "_" in
        let binary = Term.Pi (binder, set, Term.Pi (binder, set, set)) in
        let define name body =
          function_of st name binary (Term.Bind (Term.Bind (Term.Body body)))
        in
        let first = define "first" (Term.Var 1) in
        let meta = Term.fresh_meta st in
        let caller =
          define "caller"
            (Term.App
               ( Term.App (Term.Def first, Term.App (Term.Meta meta, Term.Var 1)),
                 Term.Var 0 ))
        in
        let nested =
          define "nested"
            (Term.App (Term.App (Term.Def caller, Term.Var 1), Term.Var 0))
        in
        st.Term.faces <- { st.faces with Term.path = first };
        let read st expected =
          let before = Term.remaining_steps st in
          equal_int ~expected (Unify.nonvariant_arguments st caller);
          before - Term.remaining_steps st
        in
        let cost = read st 0b10 in
        let hit = 1 in
        require (cost > 1) "expected a nontrivial alias";
        Eval.with_record_lines st (fun () ->
            equal_int ~expected:cost (read st 0b10);
            equal_int ~expected:hit (read st 0b10);
            (* Alias analysis stops after a single hop. *)
            equal_int ~expected:0 (Unify.nonvariant_arguments st nested);
            equal_int ~expected:cost (read (Term.fork st ~fuel:1000) 0b10);
            equal_int ~expected:cost
              (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
                 (fun () -> read st 0b10));
            assert_eq ~expected:Unify.Fits
              (Unify.trial ~commit:false st (fun () ->
                   Unify.set_solution st meta
                     (eval st [] (Term.Lam (binder, set)));
                   require (read st 0b11 > 1) "used a speculative mask";
                   require (read st 0b11 > 1) "published a speculative mask"));
            equal_int ~expected:hit (read st 0b10));
        equal_int ~expected:cost (read st 0b10);
        let rule =
          Term.add_rewrite_rule st
            {
              Term.proof = first;
              Term.head = first;
              Term.uninvertible = false;
              Term.patterns = [];
              Term.arity = 0;
              Term.variables = 0;
              Term.rhs = set;
            }
        in
        Term.activate_rewrite_rules st [ rule ];
        Eval.with_record_lines st (fun () ->
            ignore (read st 0);
            ignore (read st 0));
        Term.activate_rewrite_rules st [];
        (Term.global st first).Term.sealed <- true;
        Eval.with_record_lines st (fun () -> ignore (read st 0));
        (Term.global st first).Term.sealed <- false;
        Unify.set_solution st meta (eval st [] (Term.Lam (binder, set)));
        Eval.with_record_lines st (fun () -> ignore (read st 0b11))
      in
      List.iter run
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should evict colliding argument masks and drop them on exhaustion"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let binder = Term.explicit "_" in
      let binary = Term.Pi (binder, set, Term.Pi (binder, set, set)) in
      let define body =
        function_of st "f" binary (Term.Bind (Term.Bind (Term.Body body)))
      in
      let first = define (Term.Var 1) in
      let call a b =
        Term.App (Term.App (Term.Def first, Term.Var a), Term.Var b)
      in
      let left = define (call 1 0) in
      for _ = 1 to Unify.nonvariant_slots - 1 do
        ignore (define (Term.Var 1))
      done;
      let right = define (call 0 1) in
      st.Term.faces <- { st.faces with Term.path = first };
      let check id expected =
        equal_int ~expected (Unify.nonvariant_arguments st id)
      in
      let exhausted action =
        raises ~expected:"step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          action
      in
      exhausted (fun () ->
          Eval.with_record_lines st (fun () ->
              check left 0b10;
              check right 0b01;
              st.fuel <- 1;
              exhausted (fun () -> check left 0b10);
              st.fuel <- 1;
              check right 0b01;
              check right 0b01));
      st.fuel <- 1;
      exhausted (fun () ->
          Eval.with_record_lines st (fun () -> check right 0b01)));
  it "should count the head and all arguments of ordinary calls" (fun () ->
      let st = Term.create () in
      let binder = Term.explicit "_" in
      let binary = Term.Pi (binder, set, Term.Pi (binder, set, set)) in
      let type_ = Term.Pi (binder, binary, binary) in
      let mask name first second =
        let body = Term.App (Term.App (Term.Var 2, first), second) in
        let id =
          function_of st name type_
            (Term.Bind (Term.Bind (Term.Bind (Term.Body body))))
        in
        Unify.nonvariant_arguments st id
      in
      equal_int ~expected:0b100 (mask "left" (Term.Var 1) (Term.Var 1));
      equal_int ~expected:0b010 (mask "right" (Term.Var 0) (Term.Var 0));
      equal_int ~expected:0 (mask "both" (Term.Var 1) (Term.Var 0)));
  it "should stop polarity analysis only after every eligible slot is used"
    (fun () ->
      let st = Term.create () in
      let nat, _, _ = naturals st in
      let n = Term.Def nat in
      let binary =
        Term.Pi (Term.explicit "x", n, Term.Pi (Term.explicit "y", n, n))
      in
      let body i = Term.Body (Term.Var i) in
      let literal fallback later =
        Term.Split_literal
          { slot = 0; fallback; cases = [: (Term.Nat 0, later) :] }
      in
      let split first later =
        Term.Split
          {
            slot = 0;
            data = nat;
            branches = [: Some (0, first); Some (1, later) :];
            index_refinements = None;
          }
      in
      let read fuel tree =
        st.fuel <- 100;
        let id = function_of st "f" binary (Term.Bind (Term.Bind tree)) in
        st.fuel <- fuel;
        Unify.nonvariant_arguments st id
      in
      let exhaust tree =
        raises ~expected:"step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (read 1 tree))
      in
      (* The match uses x. A use of y in the first body decides the
         result in one step, even when there are more alternatives. *)
      equal_int ~expected:0 (read 1 (literal (body 0) (body 1)));
      equal_int ~expected:0 (read 1 (split (body 0) (body 0)));
      (* A later branch may still use y. The successor branch has an
         additional field, so y is now one slot further away. *)
      List.iter
        (fun tree ->
          exhaust tree;
          equal_int ~expected:0 (read 2 tree))
        [ literal (body 1) (body 0); split (body 1) (body 1) ];
      equal_int ~expected:0b10 (read 2 (literal (body 1) (body 1)));
      equal_int ~expected:0b10 (read 2 (split (body 1) (body 0)));
      equal_int ~expected:0 (read 1 (split Term.Unreachable (body 1))));
  it "should compare short stuck spines before walking their clauses" (fun () ->
      let st = Term.create () in
      let argument value = Term.EApp { Term.operand_raw = value } in
      let call head field x =
        [
          Term.EProj (field, 3);
          argument (Term.VCon (head, cells [ variable x ]));
          argument (variable 0);
        ]
      in
      let matches = Unify.matching_spines st (call 8 0 1) in
      assert_eq ~expected:true (matches (call 8 0 1));
      assert_eq ~expected:false (matches (call 7 0 1));
      assert_eq ~expected:false (matches (call 8 1 1));
      assert_eq ~expected:false (matches (call 8 0 2));
      let meta = Term.fresh_meta st in
      let goal = [ argument (Term.VFlex (meta, [])) ] in
      assert_eq ~expected:false
        (Unify.matching_spines st goal [ argument (variable 0) ]);
      assert_eq ~expected:false (Term.meta_solved st meta);
      let long () = List.init 65 (fun i -> argument (variable i)) in
      assert_eq ~expected:false (Unify.matching_spines st (long ()) (long ()));
      assert_eq ~expected:0 (Array.length st.Term.scope.captures));
  it "should compare deferred inputs after solving without opening equal images"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let binder = Term.explicit "x" in
        let arrow a b = Term.Pi (binder, a, b) in
        let fn = arrow set set in
        let rec bind name n ty body =
          if n = 0 then function_of st name ty body
          else bind name (n - 1) (arrow set ty) (Term.Bind body)
        in
        let callee =
          bind "last" 4 (arrow fn fn) (Term.Bind (Term.Body (Term.Var 0)))
        in
        let ty = arrow fn fn in
        let opaque =
          Term.add_global st ~name:"opaque" ~type_:ty
            ~type_value:(eval st [] ty)
            (Term.Function { tree = None; constant = None; builtin = None })
        in
        (Term.global st opaque).sealed <- true;
        let wrapper =
          let applied =
            List.fold_left
              (fun h i -> Term.App (h, Term.Var i))
              (Term.Def callee) [ 4; 3; 2; 1; 0 ]
          in
          bind "wrapped" 4 ty
            (Term.Bind (Term.Body (Term.App (Term.Def opaque, applied))))
        in
        st.scope.completed_globals <- Term.global_count st;
        let eta i =
          eval st
            [ variable i ]
            (Term.Lam (binder, Term.App (Term.Var 1, Term.Var 0)))
        in
        let call wrapped first last =
          let arguments =
            Term.spine_of [ first; variable 0; variable 0; variable 0; last ]
          in
          let reduct = Atomic.make None in
          let image = Term.VPending { callee; arguments; reduct } in
          let id, image =
            if wrapped then
              ( wrapper,
                Term.VBlocked
                  (opaque, Term.spine_of [ image ], Term.undefined opaque) )
            else (callee, image)
          in
          (Term.spine_of [ Term.VCall (id, arguments, image) ], reduct)
        in
        let compare ?(wrapped = false) first i =
          let left, l = call wrapped (variable 0) (variable 1) in
          let right, r = call wrapped first (eta i) in
          let same = Unify.check_spine st Unify.Solve 3 left right in
          (same, Option.is_some (Atomic.get l), Option.is_some (Atomic.get r))
        in
        let m = Term.fresh_meta st in
        Eval.with_record_lines st (fun () ->
            assert_eq ~expected:(true, true, true) (compare (variable 0) 1);
            Unify.set_solution st m set_value;
            assert_eq ~expected:(true, false, false) (compare (variable 0) 1);
            assert_eq ~expected:(false, true, true) (compare (variable 0) 2);
            assert_eq ~expected:(true, true, true) (compare (variable 2) 1);
            let blocked = compare ~wrapped:true in
            assert_eq ~expected:(true, false, false) (blocked (variable 0) 1);
            assert_eq ~expected:(false, true, true) (blocked (variable 0) 2);
            assert_eq ~expected:(true, true, true) (blocked (variable 2) 1);
            st.scope.reading_endpoint <- true;
            assert_eq ~expected:(true, true, true) (blocked (variable 0) 1);
            st.scope.reading_endpoint <- false;
            let hole = Term.fresh_meta st in
            assert_eq ~expected:(true, true, true)
              (blocked (Term.VFlex (hole, [])) 1);
            assert_eq ~expected:(true, true, true)
              (compare (Term.VFlex (hole, [])) 1);
            assert_eq ~expected:false (Term.meta_solved st hole);
            assert_eq ~expected:[] st.postponed;
            equal_int ~expected:0 st.depth)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should space failed probes by work and reset on an exact hit" (fun () ->
      let st = Term.create () in
      let mode = Unify.inspect st in
      let call n last =
        List.init n (fun i -> Term.EProj (i, if i + 1 = n then last else 0))
      in
      let a = call 3 0 and b = call 3 1 and c = call 3 0 in
      let hit = Unify.probe_spines in
      assert_eq ~expected:false (hit st mode a b);
      let before = st.fuel in
      for _ = 1 to 2 do
        assert_eq ~expected:false (hit st mode a c)
      done;
      equal_int ~expected:before st.fuel;
      assert_eq ~expected:false (hit st mode a b);
      for _ = 1 to 4 do
        assert_eq ~expected:false (hit st mode a c)
      done;
      assert_eq ~expected:true (hit st mode a c);
      assert_eq ~expected:false (hit st mode a b);
      assert_eq ~expected:true (hit st Unify.Read a c);
      assert_eq ~expected:true (hit st Unify.Solve a c);
      assert_eq ~expected:true (hit st (Unify.inspect st) a c);
      for _ = 1 to 2 do
        assert_eq ~expected:false (hit st mode a c)
      done;
      assert_eq ~expected:true (hit st mode a c));
  it "should bound the delay and propagate exhaustion on resampling" (fun () ->
      let st = Term.create () in
      let mode = Unify.inspect st in
      let spine n = List.init n (fun i -> Term.EProj (i, 0)) in
      let a = spine 65 and b = spine 65 in
      for i = 0 to 6 do
        let before = st.fuel in
        assert_eq ~expected:false (Unify.probe_spines st mode a b);
        equal_int ~expected:64 (before - st.fuel);
        for _ = 1 to min 255 (64 lsl i) do
          assert_eq ~expected:false (Unify.probe_spines st mode a b)
        done;
        equal_int ~expected:64 (before - st.fuel)
      done;
      st.fuel <- 0;
      match Unify.probe_spines st mode a b with
      | exception Term.Resource_exhausted Term.Steps -> ()
      | _ -> fail "expected step exhaustion");
  it "should still reject different arguments during a probe delay" (fun () ->
      let st = Term.create () in
      let mode = Unify.inspect st in
      let left = Term.spine_of [ variable 0 ]
      and right = Term.spine_of [ variable 1 ] in
      let id =
        Term.add_global st ~name:"A" ~type_:set ~type_value:set_value Term.Axiom
      in
      assert_eq ~expected:false (Unify.probe_spines st mode left right);
      match Unify.unify_stuck_spines st mode 2 id left right with
      | exception Term.Mismatch -> ()
      | _ -> fail "a bypass must compare the arguments")
