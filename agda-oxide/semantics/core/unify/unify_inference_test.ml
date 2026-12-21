let require, equal_int, fail, assert_eq =
  Test.(require, equal_int, fail, assert_eq)

let set_value, eval, variable = Unify_fixture_test.(set_value, eval, variable)
let no_variable_type, mismatch = Unify_fixture_test.(no_variable_type, mismatch)

let selection, naturals, addition, literal_cases, pair =
  Unify_fixture_test.(selection, naturals, addition, literal_cases, pair)

let register it =
  it "should retry the entire record comparison when its level join settles"
    (fun () ->
      let check eval_mode reverse conflict =
        let module F = Unify_fixture_test in
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        st.retain_calls <- true;
        let level = Term.Def Term.level_type in
        let pi t = Term.Pi (Term.explicit "l", level, t) in
        let field name = (name, false, fun _ -> level) in
        let pair, constructor =
          F.record_fixture st ~name:"Pair" ~parameters:0 F.set
            (fun data -> pi (pi (Term.Def data)))
            [ field "fst"; field "snd" ]
        in
        let join =
          Term.App (Term.App (Term.Def Term.level_max, Term.Var 1), Term.Var 0)
        in
        let body =
          Term.App (Term.App (Term.Con constructor, Term.Var 2), join)
        in
        let build =
          F.function_of st "build"
            (pi (pi (pi (Term.Def pair))))
            (Term.Bind (Term.Bind (Term.Bind (Term.Body body))))
        in
        st.scope.completed_globals <- Term.global_count st;
        let i = variable 0 and j = variable 1 in
        let call value =
          let args = [ value; i; j ] in
          Term.VCall
            ( build,
              Term.spine_of args,
              Eval.force st (Eval.apply_global st build args) )
        in
        let hole = Term.fresh_meta st and alias = Term.fresh_meta st in
        let unknown = Term.VFlex (hole, Term.spine_of [ i; j ]) in
        let joined = Eval.level_maximum st i unknown in
        let direct = call i
        and indirect = Term.VFlex (alias, Term.spine_of [ i; j ]) in
        Unify.equate st 2 indirect (call joined);
        let left, right =
          if reverse then (indirect, direct) else (direct, indirect)
        in
        Unify.equate st 2 left right;
        (match st.postponed with
        | [ q ] ->
            require
              (q.left == left && q.right == right)
              "lost the original operands"
        | _ -> fail "expected one delayed call");
        assert_eq ~expected:false (Term.meta_solved st hole);
        Unify.equate st 2 unknown (if conflict then j else i);
        assert_eq ~expected:conflict (Option.is_some (Unify.retry st));
        assert_eq ~expected:[] st.postponed;
        equal_int ~expected:0 st.depth
      in
      List.iter
        (fun mode ->
          check mode false false;
          check mode true false;
          check mode false true;
          check mode true true)
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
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
  it "should inspect completed calls before comparing opaque eliminations"
    (fun () ->
      let check eval_mode =
        let module F = Unify_fixture_test in
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let x = Term.explicit "x" in
        let arrow a b = Term.Pi (x, a, b) in
        let fn = arrow F.set F.set in
        let select, _ = F.selection ~result_type:(fun _ -> fn) st in
        let head =
          match Eval.force st (select (variable 0) (variable 1)) with
          | Term.VBlocked (id, _, _) -> id
          | _ -> fail "expected a stuck selection"
        in
        let choice =
          match (Term.global st head).type_ with
          | Term.Pi (_, ty, _) -> ty
          | _ -> fail "missing selection domain"
        in
        let opaque =
          Term.add_global st ~name:"opaque" ~type_:choice
            ~type_value:(eval st [] choice)
            (Term.Function { tree = None; constant = None; builtin = None })
        in
        (Term.global st opaque).sealed <- true;
        let rec duplicate = function
          | 0 -> Term.App (Term.Var 1, Term.Var 0)
          | n ->
              let arg = duplicate (n - 1) in
              Term.App (Term.App (Term.Var 2, arg), arg)
        in
        let make name body =
          let image =
            Term.App
              (Term.App (Term.Def head, Term.Def opaque), Term.Lam (x, body))
          in
          F.function_of st name
            (arrow (arrow F.set fn) (arrow fn fn))
            (Term.Bind (Term.Bind (Term.Body image)))
        in
        let early = make "early" (duplicate 8) in
        let ignores = make "constant" (Term.Var 0) in
        st.scope.completed_globals <- Term.global_count st;
        let late = make "late" (duplicate 8) in
        let eta i =
          eval st
            [ variable i ]
            (Term.Lam (x, Term.App (Term.Var 1, Term.Var 0)))
        in
        let call id arg =
          let args = [ variable 0; arg ] in
          let image = Eval.force st (Eval.apply_global st id args) in
          (match image with
          | Term.VBlocked (i, _, k) when i = head && k = Term.undefined opaque
            ->
              ()
          | _ -> fail "the image did not wait for the opaque choice");
          Term.VCall (id, Term.spine_of args, image)
        in
        let compare expected a b =
          let start = st.fuel in
          assert_eq ~expected
            (Unify.check_spine st Unify.Solve 3 (Term.spine_of [ a ])
               (Term.spine_of [ b ]));
          start - st.fuel
        in
        let l = call early (variable 1) and r = call early (eta 1) in
        let late_l = call late (variable 1) and late_r = call late (eta 1) in
        let m = Term.fresh_meta st in
        Eval.with_record_lines st (fun () ->
            require (compare true l r < 64) "expanded the completed call";
            require (compare true r l < 64) "expanded the opposite call";
            require (compare true late_l late_r > 64) "used an unfinished call";
            ignore (compare false l (call early (eta 2)));
            ignore
              (compare true
                 (call ignores (Term.VFlex (m, [])))
                 (call ignores (variable 1)));
            assert_eq ~expected:false (Term.meta_solved st m);
            assert_eq ~expected:[] st.postponed;
            assert_eq ~expected:0 st.depth)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should return the original equation when a postponed call mismatches"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let left =
        Term.VFlex (meta, [ Term.EApp { Term.operand_raw = set_value } ])
      in
      Term.set_origin st 17;
      Unify.equate st 0 left set_value;
      Term.set_origin st 29;
      Unify.equate st 0
        (Term.VFlex (meta, []))
        (eval st [] (Term.Lam (Term.explicit "x", Term.Def Term.level_type)));
      assert_eq
        ~expected:
          (Some
             {
               Term.level = 0;
               Term.left;
               Term.right = set_value;
               Term.origin = 17;
               Term.inversion = 0;
               Term.arguments = 0;
               Term.guarded = false;
             })
        (Unify.retry st);
      equal_int ~expected:29 (Term.origin st));
  it "should compare a blocked call when its reduction returns a rigid argument"
    (fun () ->
      let st = Term.create () in
      let select, _ = selection st in
      let choice = variable 0 in
      let result =
        Term.VRigid (1, [ Term.EApp { Term.operand_raw = choice } ])
      in
      let hole =
        Term.VFlex
          (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = choice } ])
      in
      let blocked = select hole result and stuck = select choice result in
      require
        (Unify.try_equate st 2 blocked stuck)
        "the spines were not compared";
      require
        (Unify.convertible st 2 hole choice)
        "the wrong choice was inferred");
  it
    "should wait for both blocked literal matches before comparing their \
     results" (fun () ->
      let st = Term.create ~max_steps:1024 () in
      let nat, _, _ = naturals st in
      let choose =
        literal_cases st nat
          [: (Term.Nat 0, Term.Body (Term.Var 0)) :]
          (Term.Body (Term.Lit (Term.Nat 9)))
      in
      let left = Term.VFlex (Term.fresh_meta st, [])
      and right = Term.VFlex (Term.fresh_meta st, []) in
      Unify.equate st 0
        (choose left (Term.VLit (Term.Nat 1)))
        (choose right (Term.VLit (Term.Nat 2)));
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 0 left (Term.VLit (Term.Nat 1));
      assert_eq ~expected:None (Unify.retry st);
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 0 right (Term.VLit (Term.Nat 1));
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st));
  it "should postpone when reduction can return the same blocked call"
    (fun () ->
      let st = Term.create () in
      let select, chosen = selection st in
      let choice = variable 0 and result = variable 1 in
      let meta = Term.fresh_meta st in
      let hole = Term.VFlex (meta, []) in
      let stuck = select choice result in
      Unify.equate st 2 (select hole stuck) stuck;
      require
        (not (Term.meta_solved st meta))
        "a choice was committed prematurely";
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 2 hole chosen;
      require (Unify.retry st = None) "a valid reducing choice was rejected";
      require (Term.postponed st = []) "the equation did not resume");
  it
    "should infer a blocked argument when both calls pass the same fixed result"
    (fun () ->
      let check reverse =
        let st = Term.create () in
        let datatype, _, _ = naturals st in
        let select, chosen =
          selection ~result_type:(fun _ -> Term.Def datatype) st
        in
        let other, _ = selection ~result_type:(fun _ -> Term.Def datatype) st in
        let choice = variable 0 and input = variable 1 in
        let hole =
          Term.VFlex
            (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = choice } ])
        in
        let flexible = select hole (other input (Term.VLit (Term.Nat 0))) in
        let rigid = select choice (other input (Term.VLit (Term.Nat 0))) in
        if reverse then Unify.equate st 2 rigid flexible
        else Unify.equate st 2 flexible rigid;
        assert_eq ~expected:[] (Term.postponed st);
        assert_eq ~expected:true (Unify.convertible st 2 hole choice);
        assert_eq ~expected:false (Unify.convertible st 2 hole chosen)
      in
      check false;
      check true);
  it
    "should keep a reducing solution available when the forwarded argument is \
     free" (fun () ->
      let st = Term.create () in
      let datatype, _, _ = naturals st in
      let select, chosen =
        selection ~result_type:(fun _ -> Term.Def datatype) st
      in
      let other, _ = selection ~result_type:(fun _ -> Term.Def datatype) st in
      let choice = variable 0 and input = variable 1 in
      let prefix = Term.fresh_meta st and suffix = Term.fresh_meta st in
      let goal = select choice (other input (Term.VLit (Term.Nat 0))) in
      let prefix_hole = Term.VFlex (prefix, []) in
      let suffix_hole =
        Term.VFlex
          ( suffix,
            [
              Term.EApp { Term.operand_raw = input };
              Term.EApp { Term.operand_raw = choice };
            ] )
      in
      Unify.equate st 2 (select prefix_hole suffix_hole) goal;
      assert_eq ~expected:false (Term.meta_solved st prefix);
      assert_eq ~expected:false (Term.meta_solved st suffix);
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 2 prefix_hole chosen;
      Unify.equate st 2 suffix_hole goal;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st));
  it "should infer a blocked argument when reduction returns a constructor"
    (fun () ->
      let check reversed =
        let st = Term.create () in
        let select, chosen =
          selection ~result_type:(fun id -> Term.Def id) st
        in
        let choice = variable 0 in
        let hole =
          Term.VFlex
            (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = choice } ])
        in
        let blocked = select hole chosen and stuck = select choice chosen in
        if reversed then Unify.equate st 1 stuck blocked
        else Unify.equate st 1 blocked stuck;
        require (Unify.convertible st 1 hole choice) "expected the rigid choice";
        require (Term.postponed st = []) "the equation remained postponed"
      in
      check false;
      check true);
  it "should compare a function awaiting an argument with a variable by eta"
    (fun () ->
      let st = Term.create () in
      let select, chosen = selection st in
      let id =
        match select (variable 0) set_value with
        | Term.VBlocked (id, _, _) -> id
        | _ -> fail "expected a stuck call"
      in
      (* [select chosen] is the identity, which no variable [g] equals:
         [select chosen x = x] differs from [g x]. *)
      let partial =
        Term.VDef (id, [ Term.EApp { Term.operand_raw = chosen } ])
      in
      mismatch (fun () -> Unify.equate st 1 partial (variable 0));
      mismatch (fun () -> Unify.equate st 1 (variable 0) partial));
  it "should keep a reducing choice possible for an eta record result"
    (fun () ->
      let st = Term.create () in
      let constructor, _, _ = pair st ~irrelevant:true in
      let data = (Term.constructor_info st constructor).Term.datatype in
      (Term.datatype_info st data).Term.irrelevant <- [| true; true |];
      let select, chosen = selection ~result_type:(fun _ -> Term.Def data) st in
      let choice = variable 0 and meta = Term.fresh_meta st in
      let result =
        Term.VCon
          ( constructor,
            [
              { Term.operand_raw = set_value }; { Term.operand_raw = set_value };
            ] )
      in
      let hole = Term.VFlex (meta, []) in
      Unify.equate st 1 (select hole result) (select choice result);
      require (not (Term.meta_solved st meta)) "the choice was guessed";
      Unify.equate st 1 hole chosen;
      require (Unify.retry st = None) "the eta-equal reduction was rejected";
      require (Term.postponed st = []) "the equality did not resume");
  it
    "should infer blocked arguments when all literal clauses return known heads"
    (fun () ->
      let st = Term.create ~max_steps:2048 () in
      let datatype, _, _ = naturals st in
      let fixed n =
        Term.Bound (Term.Lit (Term.Nat n), Term.Body (Term.Var 0))
      in
      let call =
        literal_cases st datatype
          [:
            (Term.Nat 0, fixed 10);
            (Term.Nat 7, fixed 20);
            (Term.Nat 11, fixed 30);
          :]
          (fixed 40)
      in
      let argument = Term.VLit (Term.Nat 2) in
      List.iter
        (fun (choice, expected) ->
          assert_eq ~expected:(Term.VLit (Term.Nat expected))
            (call (Term.VLit (Term.Nat choice)) argument))
        [ (0, 10); (1, 40); (7, 20); (10, 40); (11, 30); (12, 40) ];
      let x = variable 0 in
      let hole =
        Term.VFlex (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = x } ])
      in
      assert_eq ~expected:true
        (Unify.try_equate st 1 (call hole argument) (call x argument));
      assert_eq ~expected:x (Eval.force st hole);
      assert_eq ~expected:[] (Term.postponed st));
  it "should postpone literal clauses that can return the same blocked call"
    (fun () ->
      let check ~case_returns_argument =
        let st = Term.create ~max_steps:2048 () in
        let datatype, _, _ = naturals st in
        let constant = Term.Body (Term.Lit (Term.Nat 5))
        and argument = Term.Body (Term.Var 0) in
        let zero_case, fallback, choice =
          if case_returns_argument then (argument, constant, 0)
          else (constant, argument, 1)
        in
        let call =
          literal_cases st datatype [: (Term.Nat 0, zero_case) :] fallback
        in
        let meta = Term.fresh_meta st in
        let hole = Term.VFlex (meta, []) in
        let stuck = call (variable 0) (Term.VLit (Term.Nat 3)) in
        Unify.equate st 1 (call hole stuck) stuck;
        assert_eq ~expected:false (Term.meta_solved st meta);
        equal_int ~expected:1 (List.length (Term.postponed st));
        Unify.equate st 1 hole (Term.VLit (Term.Nat choice));
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected:[] (Term.postponed st)
      in
      check ~case_returns_argument:true;
      check ~case_returns_argument:false);
  it "should cancel literal prefixes without dropping the open addends"
    (fun () ->
      let st = Term.create ~max_depth:32 ~max_steps:1024 () in
      let datatype, _, suc = naturals st in
      let add =
        addition st ~name:"_+_" ~builtin:(Some Term.Nat_plus) datatype suc
      in
      let sum n x = add (Term.VLit n) (variable x) in
      let equal = Unify.convertible st 2 in
      let successor x = Eval.apply st (Term.VCon (suc, [])) x in
      List.iter
        (fun n ->
          let previous = Term.natural_pred n in
          assert_eq ~expected:true (equal (sum n 0) (sum n 0));
          assert_eq ~expected:true
            (equal (sum n 0) (successor (sum previous 0)));
          assert_eq ~expected:false (equal (sum n 0) (sum previous 0));
          assert_eq ~expected:false (equal (sum n 0) (sum n 1));
          assert_eq ~expected:false (equal (sum n 0) (Term.VLit n));
          assert_eq ~expected:false (equal (Term.VLit n) (sum n 0));
          let type_ = Term.VDef (datatype, []) in
          mismatch (fun () ->
              Unify.equate_argument st ~variable_type:no_variable_type 2 type_
                (sum n 0) (sum n 1)))
        [
          Term.Nat 1_000_000_000;
          Term.natural_result
            (Term.Wide.of_digits ~radix:16 (String.make 32 'f'));
        ];
      assert_eq ~expected:[] (Term.postponed st));
  it "should infer a natural addend from successors of the same neutral"
    (fun () ->
      let st = Term.create ~max_steps:2048 () in
      let datatype, _, suc = naturals st in
      let add =
        addition st ~name:"_+_" ~builtin:(Some Term.Nat_plus) datatype suc
      in
      let successor n = Eval.apply st (Term.VCon (suc, [])) n in
      let right = variable 0 in
      let goal () = Term.VFlex (Term.fresh_meta st, []) in
      let input = goal () in
      let expected = Term.VLit (Term.Nat 2) in
      let known = successor (successor right) in
      let blocked = add input right in
      assert_eq ~expected:false (Unify.convertible st 1 blocked known);
      Unify.equate st 1 blocked known;
      assert_eq ~expected (Eval.force st input);
      let input = goal () in
      Unify.equate st 1 known (add input right);
      assert_eq ~expected (Eval.force st input);
      assert_eq ~expected:[] (Term.postponed st));
  it "should keep a neutral tail when recovering an addend from a blocked sum"
    (fun () ->
      let st = Term.create ~max_steps:2048 () in
      let datatype, _, suc = naturals st in
      let add =
        addition st ~name:"_+_" ~builtin:(Some Term.Nat_plus) datatype suc
      in
      let select, _ = selection ~result_type:(fun _ -> Term.Def datatype) st in
      let tail = variable 1 in
      let right = select (variable 0) tail in
      let input =
        Term.VFlex
          (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = tail } ])
      in
      let successor n = Eval.apply st (Term.VCon (suc, [])) n in
      let expected = successor (successor tail) in
      Unify.equate st 2 (add input right)
        (successor (successor (add tail right)));
      assert_eq ~expected (Eval.force st input);
      assert_eq ~expected:[] (Term.postponed st));
  it "should compare blocked sums when the second addend has a distinct head"
    (fun () ->
      let st = Term.create ~max_steps:2048 () in
      let datatype, _, suc = naturals st in
      let add =
        addition st ~name:"_+_" ~builtin:(Some Term.Nat_plus) datatype suc
      in
      let select, _ = selection ~result_type:(fun _ -> Term.Def datatype) st in
      let x = variable 1 in
      let right = select (variable 0) x in
      let input =
        Term.VFlex (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = x } ])
      in
      assert_eq ~expected:true
        (Unify.try_equate st 2 (add input right) (add x right));
      assert_eq ~expected:x (Eval.force st input);
      let meta = Term.fresh_meta st in
      let input = Term.VFlex (meta, []) and right = add x x in
      Unify.equate st 2 (add input right) right;
      assert_eq ~expected:false (Term.meta_solved st meta);
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 2 input (Term.VLit (Term.Nat 0));
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st));
  it "should invert addition only through a head its clauses can return"
    (fun () ->
      (* Upstream [useInjectivity]: [_+_] returns its second argument or a
         successor. [?g + r = suc l] needs [?n + r = l] after [?g := suc ?n],
         which no clause can give for distinct [l] and [r]. *)
      let st = Term.create ~max_steps:2048 () in
      let datatype, _, suc = naturals st in
      let add =
        addition st ~name:"_+_" ~builtin:(Some Term.Nat_plus) datatype suc
      in
      let other = addition st ~name:"plus" ~builtin:None datatype suc in
      let successor n = Eval.apply st (Term.VCon (suc, [])) n in
      let left = variable 0 and right = variable 1 in
      let goal () = Term.VFlex (Term.fresh_meta st, []) in
      let probe expected left right =
        assert_eq ~expected (Unify.probe_equate st 2 left right)
      in
      let waits = probe Unify.Waits and differs = probe Unify.Different in
      differs (add (goal ()) right) (successor left);
      differs (add (goal ()) right) (successor (add left left));
      differs (add (goal ()) right) (successor (other left right));
      probe Unify.Fits (other (goal ()) right) (successor right);
      (* An addend blocked on a metavariable has no head yet. *)
      let flexible_right = goal () in
      waits (add (goal ()) flexible_right) (successor flexible_right);
      let select, _ = selection ~result_type:(fun _ -> Term.Def datatype) st in
      let blocked_right = select (goal ()) right in
      waits (add (goal ()) blocked_right) (successor blocked_right);
      differs (add (select (goal ()) left) right) (successor right))
