let require, equal_int, assert_eq = Test.(require, equal_int, assert_eq)

let set, set_value, eval, variable =
  Unify_fixture_test.(set, set_value, eval, variable)

let no_variable_type, mismatch, unit_record =
  Unify_fixture_test.(no_variable_type, mismatch, unit_record)

let selection, datatype_family, naturals, pair =
  Unify_fixture_test.(selection, datatype_family, naturals, pair)

let register it =
  it "should solve a constant literal line only when both faces agree"
    (fun () ->
      let check swap left right expected =
        let st = Term.create () in
        let add name definition =
          Term.add_global st ~name ~type_:set ~type_value:set_value definition
        in
        let zero = add "i0" (Term.Primitive Term.Interval_zero) in
        let one = add "i1" (Term.Primitive Term.Interval_one) in
        let path_elim = add "apply" (Term.Primitive Term.Path_apply) in
        let endpoints = { Term.zero; one; min = -1; max = -1 } in
        st.faces <-
          { st.faces with endpoints; path_elim; path = add "PathP" Term.Axiom };
        let n k = Term.VLit (Term.Nat k) in
        let m = Term.fresh_meta st in
        let line = Term.VFlex (m, []) in
        let family =
          eval st []
            (Term.Lam (Term.explicit "i", Term.Def (add "N" Term.Axiom)))
        in
        let at =
          Eval.apply_global st path_elim
            [ Term.zero_level; family; n left; n right; line; variable 0 ]
        in
        let lhs, rhs = if swap then (n 0, at) else (at, n 0) in
        ignore (Unify.convertible st 1 lhs rhs);
        assert_eq ~expected:false (Term.meta_solved st m);
        Unify.equate st 1 lhs rhs;
        assert_eq ~expected (Term.meta_solved st m);
        if expected then (
          assert_eq ~expected:[] (Term.postponed st);
          assert_eq ~expected:(n 0)
            (Eval.force st (Eval.apply st line (variable 0))))
      in
      List.iter
        (fun swap ->
          check swap 0 0 true;
          check swap 0 1 false;
          check swap 1 0 false)
        [ false; true ]);
  it "should align sealed path eta with its declared boundary" (fun () ->
      let st = Term.create () in
      let add name definition =
        Term.add_global st ~name ~type_:set ~type_value:set_value definition
      in
      let path = add "PathP" Term.Axiom in
      let apply = add "apply" (Term.Primitive Term.Path_apply) in
      st.faces <- { st.faces with path; path_elim = apply };
      let x = add "x" Term.Axiom and y = add "y" Term.Axiom in
      let family = Term.Lam (Term.explicit "i", set) in
      let type_ =
        List.fold_left
          (fun f a -> Term.App (f, a))
          (Term.Def path)
          [ Term.Def Term.level_zero; family; Term.Def x; Term.Def y ]
      in
      let fn =
        Term.add_global st ~name:"line" ~type_ ~type_value:(eval st [] type_)
          (Term.Function { tree = None; builtin = None; constant = None })
      in
      (Term.global st fn).sealed <- true;
      let reason = Term.undefined fn in
      let line = Term.VBlocked (fn, [], reason) and i = variable 1 in
      let expanded = Term.VBlocked (fn, Term.spine_of [ i ], reason) in
      let at ?(base = eval st [] family) ?(left = x) ?(right = y) point =
        let args =
          [
            Term.zero_level;
            base;
            Term.VDef (left, []);
            Term.VDef (right, []);
            line;
            point;
          ]
        in
        Term.VBlocked (apply, Term.spine_of args, reason)
      in
      let same = Unify.convertible st 2 in
      assert_eq ~expected:true (same expanded (at i));
      assert_eq ~expected:true (same (at i) expanded);
      assert_eq ~expected:false (same (at ~left:y i) expanded);
      assert_eq ~expected:false (same expanded (at ~right:x i));
      assert_eq ~expected:false (same (at (variable 0)) expanded);
      let meta = Term.fresh_meta st in
      let open_family = Term.VFlex (meta, []) in
      assert_eq ~expected:false (same expanded (at ~base:open_family i));
      assert_eq ~expected:false (Term.meta_solved st meta));
  it "should prune a sort's level metavariable of a variable out of scope"
    (fun () ->
      (* As upstream's occurs check: [?B x = Set (?l x a)] drops [a]. *)
      let x = variable 0 and a = variable 1 in
      let check ?(frozen = false) sort =
        let st = Term.create ~max_steps:4096 () in
        let typed = Term.fresh_meta st and level = Term.fresh_meta st in
        if frozen then Term.freeze_meta st typed;
        let inner =
          Term.VFlex
            ( level,
              [
                Term.EApp { Term.operand_raw = a };
                Term.EApp { Term.operand_raw = x };
              ] )
        in
        let value = Term.VSort (sort inner) in
        let solved =
          Unify.try_equate st 2
            (Term.VFlex (typed, [ Term.EApp { Term.operand_raw = x } ]))
            value
        in
        (solved, Term.meta_count st)
      in
      let universe inner = Term.VUniverse inner in
      assert_eq ~expected:(true, 3) (check universe);
      assert_eq ~expected:(true, 3)
        (check (fun inner -> Term.VProposition inner));
      assert_eq ~expected:(true, 3)
        (check (fun inner -> Term.VUniverse (Term.VLevel (1, [ (inner, 0) ]))));
      (* A frozen metavariable stands for a variable and keeps waiting. *)
      assert_eq ~expected:(false, 2) (check ~frozen:true universe));
  it "should restrict a raised level to the context of an outer universe"
    (fun () ->
      let check ?(frozen = false) ?(rigid = 0) ?(reverse = false) ?(shift = 1)
          ~expected () =
        let st = Term.create ~max_steps:4096 () in
        let outside = Term.fresh_meta st and inside = Term.fresh_meta st in
        if frozen then Term.freeze_meta st inside;
        let a = variable 0 in
        let level =
          Term.VFlex
            ( inside,
              [
                Term.EApp { Term.operand_raw = variable 1 };
                Term.EApp { Term.operand_raw = a };
              ] )
        in
        let outer =
          Term.VFlex (outside, [ Term.EApp { Term.operand_raw = a } ])
        in
        let atoms = [ (variable rigid, 0); (level, shift) ] in
        let maximum =
          Term.VLevel (0, if reverse then List.rev atoms else atoms)
        in
        assert_eq ~expected (Unify.try_equate st 2 outer maximum);
        assert_eq ~expected (Term.meta_solved st outside);
        assert_eq ~expected (Term.meta_solved st inside);
        if expected then (
          assert_eq ~expected:true (Unify.try_equate st 2 level Term.zero_level);
          assert_eq ~expected:true
            (Unify.convertible st 2 outer
               (Eval.level_maximum st a
                  (Eval.level_successor st Term.zero_level))));
        assert_eq ~expected:[] (Term.postponed st)
      in
      check ~expected:true ();
      check ~reverse:true ~expected:true ();
      check ~frozen:true ~expected:false ();
      check ~rigid:1 ~expected:false ();
      check ~shift:0 ~expected:false ());
  it "should retain a lambda binder when restricting a datatype argument"
    (fun () ->
      let check ~frozen =
        let st = Term.create ~max_steps:4096 () in
        let pair = datatype_family st in
        let type_ =
          Term.Pi
            ( Term.explicit "A",
              set,
              Term.Pi
                ( Term.explicit "family",
                  Term.Pi (Term.explicit "B", set, set),
                  set ) )
        in
        let shape =
          Term.add_global st ~name:"Shape" ~type_ ~type_value:(eval st [] type_)
            (Term.Datatype
               { (Term.datatype_info st pair) with Term.constructors = [||] })
        in
        let x = variable 0 and outside = variable 1 in
        let inferred = Term.fresh_meta st and family = Term.fresh_meta st in
        if frozen then Term.freeze_meta st family;
        let inferred =
          Term.VFlex (inferred, [ Term.EApp { Term.operand_raw = x } ])
        in
        let binder = Term.explicit "B" in
        let lambda =
          eval st
            [ x; outside; Term.VFlex (family, []) ]
            (Term.Lam
               ( binder,
                 Term.App
                   ( Term.App (Term.App (Term.Var 3, Term.Var 1), Term.Var 2),
                     Term.Var 0 ) ))
        in
        let expected =
          Term.VDef
            ( shape,
              [
                Term.EApp { Term.operand_raw = lambda };
                Term.EApp { Term.operand_raw = x };
              ] )
        in
        if frozen then (
          Unify.equate st 2 inferred expected;
          assert_eq ~expected:false (Term.meta_solved st family);
          equal_int ~expected:2 (Term.meta_count st);
          equal_int ~expected:1 (List.length (Term.postponed st)))
        else (
          assert_eq ~expected:true (Unify.try_equate st 2 inferred expected);
          let input =
            Term.VFlex
              ( family,
                [
                  Term.EApp { Term.operand_raw = variable 2 };
                  Term.EApp { Term.operand_raw = outside };
                  Term.EApp { Term.operand_raw = x };
                ] )
          in
          assert_eq ~expected:true (Unify.try_equate st 3 input (variable 2));
          let identity = eval st [] (Term.Lam (binder, Term.Var 0)) in
          let shape_of_identity =
            Term.VDef
              ( shape,
                [
                  Term.EApp { Term.operand_raw = identity };
                  Term.EApp { Term.operand_raw = x };
                ] )
          in
          assert_eq ~expected:true
            (Unify.convertible st 2 inferred shape_of_identity);
          assert_eq ~expected:[] (Term.postponed st))
      in
      check ~frozen:false;
      check ~frozen:true);
  it "should restore a pruned datatype argument after a failed trial" (fun () ->
      let st = Term.create () in
      let pair = datatype_family st in
      let later = variable 0 in
      let inferred_type = Term.VFlex (Term.fresh_meta st, []) in
      let param = Term.fresh_meta st in
      let found =
        Term.VDef
          ( pair,
            [
              Term.EApp
                {
                  Term.operand_raw =
                    Term.VFlex
                      (param, [ Term.EApp { Term.operand_raw = later } ]);
                };
              Term.EApp { Term.operand_raw = later };
            ] )
      in
      require
        (not (Unify.try_equate st 1 inferred_type found))
        "a rigid variable escaped the scope";
      require (not (Term.meta_solved st param)) "the trial changed an argument";
      equal_int ~expected:2 (Term.meta_count st);
      require (Term.postponed st = []) "the trial left a postponed equation");
  it "should preserve a datatype argument when its spine can be matched"
    (fun () ->
      let st = Term.create () in
      let pair = datatype_family st in
      let _, chosen = selection st in
      let later = variable 0 in
      let inferred_type = Term.VFlex (Term.fresh_meta st, []) in
      let param = Term.fresh_meta st in
      let found =
        Term.VDef
          ( pair,
            [
              Term.EApp
                {
                  Term.operand_raw =
                    Term.VFlex
                      ( param,
                        [
                          Term.EApp { Term.operand_raw = chosen };
                          Term.EApp { Term.operand_raw = later };
                        ] );
                };
              Term.EApp { Term.operand_raw = set_value };
            ] )
      in
      Unify.equate st 1 inferred_type found;
      require
        (not (Term.meta_solved st param))
        "a matchable argument was pruned";
      equal_int ~expected:1 (List.length (Term.postponed st)));
  it "should ensure that two metavariables are solved from either side"
    (fun () ->
      let st = Term.create () in
      let narrow = Term.fresh_meta st in
      let wide = Term.fresh_meta st in
      let x = variable 0 in
      let y = variable 1 in
      (* ?narrow y =?= ?wide x y: only ?wide can hold the other side. *)
      Unify.equate st 2
        (Term.VFlex (narrow, [ Term.EApp { Term.operand_raw = y } ]))
        (Term.VFlex
           ( wide,
             [
               Term.EApp { Term.operand_raw = y };
               Term.EApp { Term.operand_raw = x };
             ] ));
      require (Term.meta_solved st wide) "the wider metavariable was not solved";
      require
        (not (Term.meta_solved st narrow))
        "the narrower metavariable was solved";
      let st = Term.create () in
      let narrow = Term.fresh_meta st in
      let wide = Term.fresh_meta st in
      Unify.equate st 2
        (Term.VFlex
           ( wide,
             [
               Term.EApp { Term.operand_raw = y };
               Term.EApp { Term.operand_raw = x };
             ] ))
        (Term.VFlex (narrow, [ Term.EApp { Term.operand_raw = y } ]));
      require (Term.meta_solved st wide) "the order of the sides mattered");
  it "should ensure that conversion does not solve metavariables" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      require
        (not (Unify.convertible st 0 (Term.VFlex (meta, [])) set_value))
        "an unsolved metavariable is convertible with a sort";
      require
        (not (Term.meta_solved st meta))
        "a conversion test solved a metavariable";
      require
        (Unify.convertible st 0 set_value set_value)
        "a sort differs from itself";
      mismatch (fun () ->
          Unify.equate st 0 set_value (eval st [] (Term.Def Term.level_type))));
  it "should solve a kept metavariable when only its scope admits the equation"
    (fun () ->
      let check reverse =
        let st = Term.create () in
        let wide = Term.fresh_meta st and narrow = Term.fresh_meta st in
        Term.keep_meta st wide;
        let x = variable 0 and y = variable 1 in
        let wide_call =
          Term.VFlex
            ( wide,
              [
                Term.EApp { Term.operand_raw = y };
                Term.EApp { Term.operand_raw = x };
              ] )
        in
        let narrow_call =
          Term.VFlex (narrow, [ Term.EApp { Term.operand_raw = y } ])
        in
        if reverse then Unify.equate st 2 narrow_call wide_call
        else Unify.equate st 2 wide_call narrow_call;
        assert_eq ~expected:true (Unify.convertible st 2 wide_call narrow_call);
        assert_eq ~expected:false (Term.meta_solved st narrow);
        assert_eq ~expected:[] (Term.postponed st)
      in
      check false;
      check true;
      let st = Term.create () in
      let left = Term.fresh_meta st and right = Term.fresh_meta st in
      Term.freeze_meta st left;
      Term.freeze_meta st right;
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 0
           (Term.VFlex (left, []))
           (Term.VFlex (right, []))));
  it "should ensure that functions are equal up to eta" (fun () ->
      let st = Term.create () in
      let f = variable 0 in
      let expanded =
        eval st [ f ]
          (Term.Lam (Term.explicit "x", Term.App (Term.Var 1, Term.Var 0)))
      in
      require
        (Unify.convertible st 1 expanded f)
        "eta expansion changed a function";
      require (Unify.convertible st 1 f expanded) "eta is not symmetric";
      require
        (not (Unify.convertible st 2 f (variable 1)))
        "distinct variables are equal";
      let hidden =
        { (Term.explicit "x") with Term.visibility = Term.Implicit }
      in
      mismatch (fun () ->
          Unify.equate st 0
            (eval st [] (Term.Pi (Term.explicit "x", set, set)))
            (eval st [] (Term.Pi (hidden, set, set))));
      let irrelevant = { (Term.explicit "x") with Term.irrelevant = true } in
      mismatch (fun () ->
          Unify.equate st 0
            (eval st [] (Term.Pi (Term.explicit "x", set, set)))
            (eval st [] (Term.Pi (irrelevant, set, set)))));
  it "should distinguish which variable a nested function returns" (fun () ->
      let st = Term.create () in
      let lambda index =
        eval st []
          (Term.Lam
             (Term.explicit "x", Term.Lam (Term.explicit "y", Term.Var index)))
      in
      assert_eq ~expected:true (Unify.convertible st 0 (lambda 1) (lambda 1));
      assert_eq ~expected:false (Unify.convertible st 0 (lambda 1) (lambda 0)));
  it "should ensure that records are equal up to eta and irrelevance" (fun () ->
      (* p = (fst p , snd p), and nothing else. *)
      let st = Term.create () in
      let constructor, first, second = pair st ~irrelevant:false in
      let p = variable 0 in
      let projected field projection =
        Term.VRigid (0, [ Term.EProj (field, projection) ])
      in
      Unify.equate st 1
        (Term.VCon
           ( constructor,
             [
               { Term.operand_raw = projected 1 second };
               { Term.operand_raw = projected 0 first };
             ] ))
        p;
      Unify.equate st 1 p
        (Term.VCon
           ( constructor,
             [
               { Term.operand_raw = projected 1 second };
               { Term.operand_raw = projected 0 first };
             ] ));
      mismatch (fun () ->
          Unify.equate st 1
            (Term.VCon
               ( constructor,
                 [
                   { Term.operand_raw = set_value };
                   { Term.operand_raw = projected 0 first };
                 ] ))
            p);
      (* An irrelevant field is the same whatever it holds. *)
      let st = Term.create () in
      let constructor, first, _ = pair st ~irrelevant:true in
      Unify.equate st 1
        (Term.VCon
           ( constructor,
             [
               { Term.operand_raw = set_value };
               { Term.operand_raw = projected 0 first };
             ] ))
        p;
      Unify.equate st 1 p
        (Term.VCon
           ( constructor,
             [
               { Term.operand_raw = Term.VDef (Term.erased, []) };
               { Term.operand_raw = projected 0 first };
             ] ));
      mismatch (fun () ->
          Unify.equate st 1
            (Term.VCon
               ( constructor,
                 [
                   { Term.operand_raw = Term.VDef (Term.erased, []) };
                   { Term.operand_raw = set_value };
                 ] ))
            p));
  it "should require a known argument type for unit eta" (fun () ->
      let st = Term.create () in
      let record, _ = unit_record st in
      let unit = Term.datatype_info st record in
      let family_type = Term.Pi (Term.explicit "x", Term.Def record, set) in
      let family =
        Term.add_global st ~name:"Family" ~type_:family_type
          ~type_value:(eval st [] family_type)
          (Term.Datatype
             {
               unit with
               Term.record = false;
               Term.eta = false;
               Term.constructors = [||];
               Term.indices = 1;
             })
      in
      let x = variable 0 and y = variable 1 in
      let at arg =
        Term.VDef (family, [ Term.EApp { Term.operand_raw = arg } ])
      in
      mismatch (fun () -> Unify.equate st 2 x y);
      mismatch (fun () ->
          Unify.equate_types st ~variable_type:no_variable_type 2 x y);
      mismatch (fun () -> Unify.equate st 2 (at x) (at y));
      Unify.equate_types st ~variable_type:no_variable_type 2 (at x) (at y);
      let point =
        Term.add_global st ~name:"point" ~type_:(Term.Def record)
          ~type_value:(Term.VDef (record, []))
          Term.Axiom
      in
      let neutral = Term.VDef (point, []) in
      let compare a b =
        Unify.equate_types st ~variable_type:no_variable_type 2 (at a) (at b)
      in
      compare neutral x;
      compare y neutral;
      mismatch (fun () -> Unify.equate st 2 x neutral);
      unit.Term.eta <- false;
      mismatch (fun () -> compare neutral x);
      mismatch (fun () ->
          Unify.equate_types st ~variable_type:no_variable_type 2 (at x) (at y)));
  it "should use the telescope of an in-scope local type family" (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let unit, _ = unit_record st in
      let family result =
        eval st [] (Term.Pi (Term.explicit "u", Term.Def unit, result))
      in
      let at head arg =
        Term.VRigid (head, [ Term.EApp { Term.operand_raw = variable arg } ])
      in
      let compare variable_type head =
        Unify.equate_types st ~variable_type 3 (at head 1) (at head 2)
      in
      compare (fun _ -> family set) 0;
      mismatch (fun () -> compare no_variable_type 3);
      mismatch (fun () -> compare no_variable_type (-1));
      mismatch (fun () -> compare (fun _ -> family (Term.Def unit)) 0);
      equal_int ~expected:0 (Term.depth st));
  it "should compare applications of one head at its domains" (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let unit, _ = unit_record st in
      let nat, _, _ = naturals st in
      let erased = { (Term.explicit "e") with Term.irrelevant = true } in
      (* Slot 0 is [g : ⊤ → .ℕ → ℕ → ℕ]; slots 1 and 2 are of type ⊤. *)
      let head_type =
        Term.Pi
          ( Term.explicit "u",
            Term.Def unit,
            Term.Pi
              ( erased,
                Term.Def nat,
                Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat) ) )
      in
      let variable_type slot =
        if slot = 0 then eval st [] head_type else Term.VDef (unit, [])
      in
      let nat_value = Term.VDef (nat, []) in
      let compare left right =
        Unify.equate_argument st ~variable_type 3 nat_value left right
      in
      (* A spine lists the last argument first. *)
      let g u e n =
        Term.VRigid
          ( 0,
            [
              Term.EApp { Term.operand_raw = n };
              Term.EApp { Term.operand_raw = e };
              Term.EApp { Term.operand_raw = u };
            ] )
      in
      let zero = Term.VLit (Term.Nat 0) and one = Term.VLit (Term.Nat 1) in
      compare (g (variable 1) zero zero) (g (variable 2) one zero);
      equal_int ~expected:0 (Term.depth st);
      mismatch (fun () ->
          compare (g (variable 1) zero zero) (g (variable 2) zero one));
      mismatch (fun () ->
          compare
            (Term.VRigid (0, [ Term.EApp { Term.operand_raw = variable 1 } ]))
            (g (variable 2) zero one));
      mismatch (fun () ->
          Unify.equate_argument st
            ~variable_type:(fun _ -> nat_value)
            3 nat_value
            (Term.VRigid (0, [ Term.EApp { Term.operand_raw = zero } ]))
            (Term.VRigid (0, [ Term.EApp { Term.operand_raw = one } ])));
      (* A definition's arguments are compared at its own type. *)
      let p =
        Term.add_global st ~name:"p"
          ~type_:(Term.Pi (Term.explicit "u", Term.Def unit, Term.Def nat))
          ~type_value:
            (eval st []
               (Term.Pi (Term.explicit "u", Term.Def unit, Term.Def nat)))
          Term.Axiom
      in
      let call blocker argument =
        if blocker = Term.rigid then
          Term.VDef (p, [ Term.EApp { Term.operand_raw = argument } ])
        else
          Term.VBlocked
            (p, [ Term.EApp { Term.operand_raw = argument } ], blocker)
      in
      compare (call Term.rigid (variable 1)) (call Term.rigid (variable 2));
      compare
        (Term.VBlocked
           (p, [ Term.EApp { Term.operand_raw = variable 1 } ], Term.rigid))
        (Term.VBlocked
           (p, [ Term.EApp { Term.operand_raw = variable 2 } ], Term.rigid));
      (* A call blocked on a metavariable may still reduce. *)
      let blocker = Term.fresh_meta st in
      mismatch (fun () ->
          compare (call blocker (variable 1)) (call blocker (variable 2))));
  it "should retry an equation of one global head at the head's type" (fun () ->
      (* As upstream, which retries a postponed equation at its type: once
         [H _n y = H _n z] reduces to [p y = p z], the arguments are
         compared at [p]'s domain [⊤]. Slots 1 and 2 are of type [⊤]. *)
      let st = Term.create ~max_steps:4096 () in
      let unit, _ = unit_record st in
      let nat, _, _ = naturals st in
      let axiom name domain =
        let type_ = Term.Pi (Term.explicit "u", domain, Term.Def nat) in
        Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
          Term.Axiom
      in
      let p = axiom "p" (Term.Def unit) and q = axiom "q" (Term.Def nat) in
      let postpone left right =
        st.Term.postponed <-
          [
            {
              Term.level = 3;
              Term.left;
              Term.right;
              Term.origin = 0;
              Term.inversion = 0;
              Term.arguments = 0;
              Term.guarded = false;
            };
          ]
      in
      let call head argument =
        Term.VDef (head, [ Term.EApp { Term.operand_raw = argument } ])
      in
      postpone (call p (variable 1)) (call p (variable 2));
      assert_eq ~expected:Unify.Fits
        (Unify.trial ~commit:false st (fun () -> Unify.wake st));
      assert_eq ~expected:None (Unify.retry st);
      postpone
        (Term.VBlocked
           (p, [ Term.EApp { Term.operand_raw = variable 1 } ], Term.rigid))
        (Term.VBlocked
           (p, [ Term.EApp { Term.operand_raw = variable 2 } ], Term.rigid));
      assert_eq ~expected:None (Unify.retry st);
      (* Arguments of a type with more than one value still differ. *)
      postpone
        (call q (Term.VLit (Term.Nat 0)))
        (call q (Term.VLit (Term.Nat 1)));
      assert_eq ~expected:Unify.Different
        (Unify.trial ~commit:false st (fun () -> Unify.wake st));
      require (Unify.retry st <> None) "a false retried equation was accepted";
      postpone (Term.VDef (p, [])) (Term.VLit (Term.Nat 0));
      require (Unify.retry st <> None) "a false retried equation was accepted")
