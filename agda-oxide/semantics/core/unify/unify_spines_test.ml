let equal_int, fail, assert_eq = Test.(equal_int, fail, assert_eq)
let set_value, eval, variable = Unify_fixture_test.(set_value, eval, variable)

let selection, datatype_family, pair =
  Unify_fixture_test.(selection, datatype_family, pair)

let register it =
  it "should fall back to the images beyond the wide call inspection limit"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.retain_calls <- true;
        let set = Unify_fixture_test.set and b = Term.explicit "n" in
        let call size =
          let rec build n ty body =
            if n = 0 then Unify_fixture_test.function_of st "last" ty body
            else build (n - 1) (Term.Pi (b, set, ty)) (Term.Bind body)
          in
          let id = build size set (Term.Body (Term.Var 0)) in
          fun x y ->
            let prefix = List.init (size - 1) (fun _ -> x) in
            Term.VCall (id, Term.spine_of (prefix @ [ y ]), y)
        in
        let short = call 32 and long = call 33 in
        let five = call 5 and six = call 6 in
        let c, _, _ = pair st ~irrelevant:false in
        st.scope.completed_globals <- Term.global_count st;
        let x = variable 0 and y = variable 1 in
        Eval.with_record_lines st (fun () ->
            let inspect fn =
              Unify.congruent Unify.engine st (Unify.inspect st) 2 (fn x y)
                (fn x y) [@nontail]
            in
            assert_eq ~expected:true (inspect short);
            assert_eq ~expected:false (inspect long);
            let compare result =
              Unify.check_spine st (Unify.inspect st) 2
                (Term.spine_of [ long x y ])
                (Term.spine_of [ long y result ]) [@nontail]
            in
            assert_eq ~expected:true (compare y);
            assert_eq ~expected:false (compare x);
            st.call_inference <- Term.Lossy;
            let probe v =
              let read = Unify.inspect_with ~stop_on_replay:true st in
              Unify.congruent Unify.engine st read 2 v v [@nontail]
            in
            let both = Term.VCon (c, Unify_fixture_test.cells [ x; y ]) in
            assert_eq ~expected:true (probe (five x y));
            assert_eq ~expected:false (probe (six x y));
            assert_eq ~expected:false (probe (six x both));
            assert_eq ~expected:true (inspect six))
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should inspect wide calls before solving and short calls after solving"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let set = Unify_fixture_test.set in
        let x = Term.explicit "x" in
        let arrow a b = Term.Pi (x, a, b) in
        let rec duplicate = function
          | 0 -> Term.App (Term.Var 1, Term.Var 0)
          | n ->
              let arg = duplicate (n - 1) in
              Term.App (Term.App (Term.Var 2, arg), arg)
        in
        let make name =
          let fn = arrow set set in
          Unify_fixture_test.function_of st name
            (arrow (arrow set fn) (arrow fn fn))
            (Term.Bind (Term.Bind (Term.Body (Term.Lam (x, duplicate 8)))))
        in
        let early = make "early" in
        let wide =
          let fn = arrow set set in
          Unify_fixture_test.function_of st "wide"
            (arrow set (arrow (arrow set fn) (arrow fn fn)))
            (Term.Bind
               (Term.Bind (Term.Bind (Term.Body (Term.Lam (x, duplicate 8))))))
        in
        st.scope.completed_globals <- Term.global_count st;
        let late = make "late" in
        let eta i =
          eval st
            [ variable i ]
            (Term.Lam (x, Term.App (Term.Var 1, Term.Var 0)))
        in
        let call id arg = Eval.apply_global st id [ variable 0; arg ] in
        let compare expected a b =
          let l = Term.spine_of [ a ] and r = Term.spine_of [ b ] in
          let start = st.fuel in
          assert_eq ~expected (Unify.check_spine st (Unify.inspect st) 3 l r);
          start - st.fuel
        in
        let l = call early (variable 1) and r = call early (eta 1) in
        let solved = Term.fresh_meta st and m = Term.fresh_meta st in
        let hole = call early (Term.VFlex (m, [])) in
        let applied arg =
          Eval.apply_global st wide [ variable 2; variable 0; arg ]
        in
        let left = applied (variable 1) and right = applied (eta 1) in
        Eval.with_record_lines st (fun () ->
            assert_eq ~expected:true (compare true left right < 64);
            ignore (compare false left (applied (eta 2)));
            ignore (compare false left (applied (Term.VFlex (m, []))));
            assert_eq ~expected:false (Term.meta_solved st m);
            assert_eq ~expected:[] st.postponed;
            assert_eq ~expected:true (compare true l r > 64);
            let probe () =
              ignore (Unify.install st solved 0 set);
              assert_eq ~expected:true (compare true l r < 64);
              assert_eq ~expected:true (compare true r l < 64);
              assert_eq ~expected:true
                (compare true (call late (variable 1)) (call late (eta 1)) > 64);
              ignore (compare false l (call early (eta 2)));
              ignore (compare false hole l);
              ignore (compare false l hole);
              assert_eq ~expected:false (Term.meta_solved st m);
              assert_eq ~expected:[] st.postponed;
              assert_eq ~expected:0 st.depth
            in
            assert_eq ~expected:Unify.Fits (Unify.trial ~commit:false st probe);
            assert_eq ~expected:false (Term.meta_solved st solved);
            assert_eq ~expected:true (compare true l r > 64))
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should exclude the receiver of a nested projection in an eta pair"
    (fun () ->
      let check ?(registered = true) ?(irrelevant = false) ?(frozen = false)
          result expected =
        let st = Term.create ~max_steps:4096 () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (Term.constructor_info st constructor).Term.datatype in
        let projection id =
          if id = first then Some (data, 0)
          else if registered && id = second then Some (data, 1)
          else None
        in
        let fst = Term.EProj (0, first) and snd = Term.EProj (1, second) in
        let record =
          Term.VCon
            ( constructor,
              [
                { Term.operand_raw = Term.VRigid (0, [ fst; snd ]) };
                { Term.operand_raw = Term.VRigid (0, [ fst ]) };
              ] )
        in
        let meta = Term.fresh_meta st in
        if frozen then Term.freeze_meta st meta;
        let family =
          Term.VFlex (meta, Term.spine_of [ variable 0; variable 1; record ])
        in
        Unify.equate st 2 family result;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then (
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:true (Unify.convertible st 2 family result))
      in
      check (variable 1) true;
      check (variable 0) false;
      check ~registered:false (variable 1) false;
      check ~irrelevant:true (variable 1) false;
      check ~frozen:true (variable 1) false);
  it "should apply every checked Pi in order and charge each consumed argument"
    (fun () ->
      let set = Unify_fixture_test.set in
      let pi name body = Term.Pi (Term.explicit name, set, body) in
      let check st result spine =
        let type_ = pi "A" (pi "B" (pi "C" result)) in
        let id =
          Term.add_global st ~name:"f" ~type_ ~type_value:(eval st [] type_)
            Term.Axiom
        in
        Unify.applied_type st (Term.global st id) spine
      in
      let args = Term.spine_of [ variable 7; variable 4; variable 2 ] in
      List.iteri
        (fun index expected ->
          let st = Term.create ~max_steps:3 () in
          assert_eq ~expected:(variable expected)
            (check st (Term.Var index) args);
          equal_int ~expected:0 st.fuel)
        [ 2; 4; 7 ];
      (match check (Term.create ~max_steps:2 ()) (Term.Var 0) args with
      | exception Term.Resource_exhausted Term.Steps -> ()
      | _ -> fail "lost the application step limit");
      (match check (Term.create ~max_depth:0 ()) (Term.Var 0) args with
      | exception Term.Resource_exhausted Term.Depth -> ()
      | _ -> fail "lost the application depth limit");
      let mixed =
        Term.EApp { Term.operand_raw = variable 7 }
        :: Term.EProj (0, 1)
        :: Term.spine_of [ variable 4 ]
      in
      match check (Term.create ()) (Term.Var 0) mixed with
      | exception Term.Mismatch -> ()
      | _ -> fail "accepted projection as a checked argument");
  it "should skip intermediate Pi domains but still evaluate a demanded result"
    (fun () ->
      let set = Unify_fixture_test.set in
      let binder = Term.explicit "A" in
      let identity i = Term.App (Term.Lam (binder, Term.Var 0), Term.Var i) in
      let check result =
        let st = Term.create ~max_depth:1 () in
        let type_ =
          Term.Pi (binder, set, Term.Pi (Term.explicit "x", identity 0, result))
        in
        let id =
          Term.add_global st ~name:"id" ~type_ ~type_value:(eval st [] type_)
            Term.Axiom
        in
        Unify.applied_type st (Term.global st id)
          (Term.spine_of [ variable 0; variable 1 ])
      in
      assert_eq ~expected:(variable 0) (check (Term.Var 1));
      match check (identity 1) with
      | exception Term.Resource_exhausted Term.Depth -> ()
      | _ -> fail "skipped the result of a dependent application");
  it "should keep the common positions of two linear variable spines" (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let meta = Term.fresh_meta st in
      let x = variable 0 and y = variable 1 and z = variable 2 in
      let call a b =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = b };
              Term.EApp { Term.operand_raw = a };
            ] )
      in
      Unify.equate st 3 (call x y) (call x z);
      Unify.equate st 3 (call x x) x;
      assert_eq ~expected:false (Term.meta_solved st meta);
      assert_eq ~expected:true (Unify.try_stuck_family st);
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:true (Unify.convertible st 3 (call y z) y);
      assert_eq ~expected:false (Unify.convertible st 3 (call y z) z));
  it "should leave repeated and preserved spines alone" (fun () ->
      let x = variable 0 and y = variable 1 and z = variable 2 in
      let check ~preserved second =
        let st = Term.create ~max_steps:4096 () in
        let meta = Term.fresh_meta st in
        let call arg =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = arg };
                Term.EApp { Term.operand_raw = x };
              ] )
        in
        Unify.equate st 3 (call second) (call z);
        let solve () = Unify.try_stuck_family st in
        let solved =
          if preserved then Term.preserve_meta_scope st meta solve else solve ()
        in
        assert_eq ~expected:false solved;
        assert_eq ~expected:false (Term.meta_solved st meta);
        equal_int ~expected:1 (Term.meta_count st)
      in
      check ~preserved:false x;
      check ~preserved:true y);
  it "should choose the explicit field for a postponed result family" (fun () ->
      let record = variable 0 in
      let field = Term.VRigid (0, [ Term.EProj (0, 100) ]) in
      let run ?(extra = []) domain =
        let st = Term.create () in
        let meta = Term.fresh_meta st in
        let left =
          Term.VFlex
            ( meta,
              (Term.EApp { Term.operand_raw = field } :: extra)
              @ [ Term.EApp { Term.operand_raw = record } ] )
        in
        let right =
          Term.VPi
            ( Term.explicit "_",
              domain,
              {
                Term.env = [ { Term.operand_raw = record } ];
                Term.body = Term.Proj (Term.Var 1, 0, 100);
              } )
        in
        Unify.equate st 1 left right;
        assert_eq ~expected:false (Term.meta_solved st meta);
        (st, meta, left, right)
      in
      let st, meta, left, right = run field in
      assert_eq ~expected:true (Unify.try_stuck_family st);
      assert_eq
        ~expected:
          (Term.Lam
             ( Term.explicit "x",
               Term.Lam
                 ( Term.explicit "x",
                   Term.Pi (Term.explicit "_", Term.Var 0, Term.Var 1) ) ))
        (Eval.quote st 0 (eval st [] (Term.Meta meta)));
      assert_eq ~expected:true (Unify.convertible st 1 left right);
      let st, meta, _, _ = run record in
      assert_eq ~expected:false (Unify.try_stuck_family st);
      assert_eq ~expected:false (Term.meta_solved st meta);
      let st, meta, _, _ =
        run ~extra:[ Term.EApp { Term.operand_raw = set_value } ] field
      in
      assert_eq ~expected:false (Unify.try_stuck_family st);
      assert_eq ~expected:false (Term.meta_solved st meta));
  it "should exclude duplicated record fields from a postponed family solution"
    (fun () ->
      (* In ?F x z (x , y), only z has a unique parameter outside the pair. *)
      let x = variable 0 and y = variable 1 and z = variable 2 in
      let check argument expected =
        let st = Term.create () in
        let constructor, _, _ = pair st ~irrelevant:false in
        let carrier = datatype_family st in
        let meta = Term.fresh_meta st in
        let record =
          Term.VCon
            (constructor, [ { Term.operand_raw = y }; { Term.operand_raw = x } ])
        in
        let family =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = record };
                Term.EApp { Term.operand_raw = z };
                Term.EApp { Term.operand_raw = x };
              ] )
        in
        let result =
          Term.VDef
            ( carrier,
              [
                Term.EApp { Term.operand_raw = z };
                Term.EApp { Term.operand_raw = argument };
              ] )
        in
        Unify.equate st 3 family result;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family st);
        assert_eq ~expected (Term.meta_solved st meta);
        assert_eq ~expected (Unify.convertible st 3 family result);
        assert_eq ~expected:0 (Term.depth st)
      in
      check z true;
      check x false);
  it "should infer an independent family parameter beside a repeated eta pair"
    (fun () ->
      (* In [B A x y (x , y) = A], neither field can supply A.
         A duplicated field or a repeated A has no unique inverse. *)
      let x = variable 0 and y = variable 1 and a = variable 2 in
      let check ?(extra = []) ?(frozen = false) result expected =
        let st = Term.create () in
        let constructor, _, _ = pair st ~irrelevant:false in
        let meta = Term.fresh_meta st in
        if frozen then Term.freeze_meta st meta;
        let record =
          Term.VCon
            (constructor, [ { Term.operand_raw = y }; { Term.operand_raw = x } ])
        in
        let family =
          Term.VFlex
            ( meta,
              Term.EApp { Term.operand_raw = record }
              :: Term.EApp { Term.operand_raw = y }
              :: Term.EApp { Term.operand_raw = x }
              :: Term.EApp { Term.operand_raw = a }
              :: extra )
        in
        Unify.equate st 4 family result;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family st);
        assert_eq ~expected (Term.meta_solved st meta);
        assert_eq ~expected (Unify.convertible st 4 family result);
        assert_eq ~expected:0 (Term.depth st)
      in
      check a true;
      check x false;
      check y false;
      check (variable 3) false;
      check ~extra:[ Term.EApp { Term.operand_raw = a } ] a false;
      check ~frozen:true a false);
  it "should infer an independent parameter before a pair and a final variable"
    (fun () ->
      (* [F A x y (x , y) z = A] uses the original slot for A. *)
      let x = variable 0
      and y = variable 1
      and a = variable 2
      and z = variable 3 in
      let check ?(extra = []) ?(last = z) ?(irrelevant = false)
          ?(frozen = false) result expected =
        let st = Term.create () in
        let constructor, _, _ = pair st ~irrelevant in
        let meta = Term.fresh_meta st in
        if frozen then Term.freeze_meta st meta;
        let record =
          Term.VCon
            (constructor, [ { Term.operand_raw = y }; { Term.operand_raw = x } ])
        in
        let family =
          Term.VFlex
            ( meta,
              Term.EApp { Term.operand_raw = last }
              :: Term.EApp { Term.operand_raw = record }
              :: Term.EApp { Term.operand_raw = y }
              :: Term.EApp { Term.operand_raw = x }
              :: Term.EApp { Term.operand_raw = a }
              :: extra )
        in
        Unify.equate st 5 family result;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family st);
        assert_eq ~expected (Term.meta_solved st meta);
        assert_eq ~expected (Unify.convertible st 5 family result);
        assert_eq ~expected:0 (Term.depth st)
      in
      check a true;
      check ~extra:[ Term.EApp { Term.operand_raw = y } ] a true;
      check x false;
      check y false;
      check (variable 4) false;
      check ~last:a a false;
      check ~extra:[ Term.EApp { Term.operand_raw = a } ] a false;
      check ~irrelevant:true a false;
      check ~frozen:true a false);
  it "should invert nested eta pairs with distinct variables" (fun () ->
      let st = Term.create () in
      let constructor, _, _ = pair st ~irrelevant:false in
      let pack a b =
        Term.VCon
          (constructor, [ { Term.operand_raw = b }; { Term.operand_raw = a } ])
      in
      let x, y, z, w = (variable 0, variable 1, variable 2, variable 3) in
      let argument = pack (pack x y) (pack z w) in
      let solve ?(frozen = false) arg value =
        let meta = Term.fresh_meta st in
        if frozen then Term.freeze_meta st meta;
        let left =
          Term.VFlex (meta, [ Term.EApp { Term.operand_raw = arg } ])
        in
        Unify.equate st 5 left value;
        (Term.meta_solved st meta, Unify.convertible st 5 left value)
      in
      List.iter
        (fun value -> assert_eq ~expected:(true, true) (solve argument value))
        [ x; y; z; w ];
      let blocked = assert_eq ~expected:(false, false) in
      blocked (solve argument (variable 4));
      blocked (solve ~frozen:true argument x);
      blocked (solve (pack (pack x x) y) x);
      blocked (solve (pack x (pack x y)) x);
      blocked (solve (pack (pack x y) (pack z x)) x);
      let right = pack x (pack y (pack z w)) in
      List.iter
        (fun value -> assert_eq ~expected:(true, true) (solve right value))
        [ x; y; z; w ];
      blocked (solve ~frozen:true right w);
      blocked (solve (pack x (pack y (pack z x))) z);
      blocked
        (solve (Term.VCon (constructor, [ { Term.operand_raw = pack x y } ])) x);
      blocked
        (solve
           (Term.VCon
              ( constructor,
                [
                  { Term.operand_raw = x };
                  { Term.operand_raw = y };
                  { Term.operand_raw = z };
                ] ))
           x);
      let other, _, _ = pair st ~irrelevant:false in
      blocked
        (solve
           (pack x
              (Term.VCon
                 (other, [ { Term.operand_raw = z }; { Term.operand_raw = y } ])))
           y);
      let data = (Term.constructor_info st constructor).Term.datatype in
      let info = Term.datatype_info st data in
      info.Term.eta <- false;
      blocked (solve argument x);
      info.eta <- true;
      info.irrelevant <- [| false; true |];
      blocked (solve argument w));
  it "should invert an eta record constructor of variables in a family"
    (fun () ->
      (* Agda 2.8.0's [inverseSubst] maps the fields of [?F (x , y) z] to
         the projections of the parameter, so the equation is solved at
         once. *)
      let check ?(fields = fun _ -> [ variable 2; variable 1 ]) protect ~carrier
          ~expected =
        let st = Term.create () in
        let constructor, _, _ = pair st ~irrelevant:false in
        let data = (Term.constructor_info st constructor).Term.datatype in
        let argument =
          Term.VCon
            ( constructor,
              List.map (fun field -> { Term.operand_raw = field }) (fields st)
            )
        in
        let meta = Term.fresh_meta st in
        protect st meta;
        let family =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = argument };
                Term.EApp { Term.operand_raw = variable 0 };
              ] )
        in
        let result = Term.VDef (carrier data, []) in
        Unify.equate st 3 family result;
        assert_eq ~expected (Term.meta_solved st meta);
        assert_eq ~expected:false (Unify.try_stuck_family st);
        assert_eq ~expected (Unify.convertible st 3 family result)
      in
      let assignable _ _ = () and datatype id = id in
      check assignable ~carrier:datatype ~expected:true;
      check Term.freeze_meta ~carrier:datatype ~expected:false;
      check Term.keep_meta ~carrier:datatype ~expected:true;
      check assignable ~carrier:(fun _ -> Term.level_type) ~expected:true;
      (* Agda 2.8.0 inverts only constructors of variables. *)
      check assignable ~carrier:datatype ~expected:false ~fields:(fun st ->
          let _, chosen = selection st in
          [ chosen; variable 1 ]));
  it "should project the fields of an inverted record argument" (fun () ->
      (* [?F (x , y) = x] solves [?F] to the first projection, also when
         a field is itself a projection or a projection of a projection of
         a variable. A repeated field variable leaves the equation open. *)
      let solve fields value =
        let st = Term.create () in
        let constructor, _, _ = pair st ~irrelevant:false in
        let meta = Term.fresh_meta st in
        let family =
          Term.VFlex
            ( meta,
              [
                Term.EApp
                  {
                    Term.operand_raw =
                      Term.VCon
                        ( constructor,
                          List.map
                            (fun field -> { Term.operand_raw = field })
                            fields );
                  };
              ] )
        in
        Unify.equate st 3 family value;
        (Term.meta_solved st meta, Unify.convertible st 3 family value)
      in
      assert_eq ~expected:(true, true)
        (solve [ variable 2; variable 1 ] (variable 1));
      assert_eq ~expected:(true, true)
        (solve
           [ variable 2; Term.VRigid (0, [ Term.EProj (0, 100) ]) ]
           (Term.VRigid (0, [ Term.EProj (0, 100) ])));
      assert_eq ~expected:(true, true)
        (solve
           [
             Term.VRigid (0, [ Term.EProj (1, 101); Term.EProj (0, 100) ]);
             variable 1;
           ]
           (Term.VRigid (0, [ Term.EProj (1, 101); Term.EProj (0, 100) ])));
      assert_eq ~expected:(false, false)
        (solve [ variable 1; variable 1 ] (variable 1));
      let first = Term.VRigid (0, [ Term.EProj (0, 100) ])
      and nested =
        Term.VRigid (0, [ Term.EProj (1, 101); Term.EProj (0, 100) ])
      in
      assert_eq ~expected:(false, false) (solve [ first; first ] first);
      assert_eq ~expected:(false, false) (solve [ nested; nested ] nested);
      assert_eq ~expected:(false, false) (solve [ nested; first ] nested);
      List.iter
        (fun field ->
          assert_eq ~expected:(false, false) (solve [ field; variable 1 ] field))
        [
          Term.VRigid (0, [ Term.EProj (4096, 100) ]);
          Term.VRigid (0, [ Term.EProj (4096, 101); Term.EProj (0, 100) ]);
          Term.VRigid (0, [ Term.EProj (0, 101); Term.EProj (4096, 100) ]);
        ];
      (* A field index must fit the code of its position. *)
      assert_eq ~expected:(false, false)
        (solve
           (List.init 4096 (fun index -> variable (index + 3)))
           (variable 3));
      (* An irrelevant field is not inverted. *)
      let st = Term.create () in
      let constructor, _, _ = pair st ~irrelevant:true in
      let meta = Term.fresh_meta st in
      let family =
        Term.VFlex
          ( meta,
            [
              Term.EApp
                {
                  Term.operand_raw =
                    Term.VCon
                      ( constructor,
                        [
                          { Term.operand_raw = variable 2 };
                          { Term.operand_raw = variable 1 };
                        ] );
                };
            ] )
      in
      Unify.equate st 3 family (variable 1);
      assert_eq ~expected:false (Term.meta_solved st meta));
  it "should read a field determined by an earlier argument there" (fun () ->
      (* A match on [refl : fst x ≡ fst y] refines [y] to [(fst x , snd y)].
         In [?F x (fst x , snd y)], the field [fst x] is read through [x]
         and [snd y] through the pair. Over a repeated [x] it is not. *)
      let first = Term.VRigid (0, [ Term.EProj (0, 100) ])
      and second = Term.VRigid (1, [ Term.EProj (1, 101) ]) in
      let solve arguments value =
        let st = Term.create () in
        let constructor, _, _ = pair st ~irrelevant:false in
        let pair =
          Term.VCon
            ( constructor,
              [ { Term.operand_raw = second }; { Term.operand_raw = first } ] )
        in
        let meta = Term.fresh_meta st in
        let family =
          Term.VFlex
            ( meta,
              Term.EApp { Term.operand_raw = pair }
              :: List.map
                   (fun value -> Term.EApp { Term.operand_raw = value })
                   arguments )
        in
        Unify.equate st 2 family value;
        (Term.meta_solved st meta, Unify.convertible st 2 family value)
      in
      assert_eq ~expected:(true, true) (solve [ variable 0 ] second);
      assert_eq ~expected:(true, true) (solve [ variable 0 ] first);
      assert_eq ~expected:(false, false)
        (solve [ variable 0; variable 0 ] second));
  it "should keep a family over a data constructor postponed" (fun () ->
      (* [?F (suc x) = Nat] has other solutions that inspect the argument. *)
      let st = Term.create () in
      let _, chosen = selection st in
      let data =
        match chosen with
        | Term.VCon (id, []) -> (Term.constructor_info st id).Term.datatype
        | _ -> fail "expected the choice constructor"
      in
      let meta = Term.fresh_meta st in
      let family =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = chosen };
              Term.EApp { Term.operand_raw = variable 0 };
            ] )
      in
      Unify.equate st 1 family (Term.VDef (data, []));
      assert_eq ~expected:false (Unify.try_stuck_family st);
      assert_eq ~expected:false (Term.meta_solved st meta);
      equal_int ~expected:1 (List.length (Term.postponed st)))
