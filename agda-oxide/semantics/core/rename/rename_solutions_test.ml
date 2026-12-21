let require, raises, assert_eq, fail = Test.(require, raises, assert_eq, fail)

let cells, variable, set_value, spine, escapes, mismatch =
  Rename_fixture_test.(cells, variable, set_value, spine, escapes, mismatch)

let register it =
  let projected st target handler =
    let value =
      Term.VBlocked
        ( Term.erased,
          Term.EProj (0, Term.erased) :: spine [ handler ],
          Term.rigid )
    in
    st.Term.depth <- 0;
    match Rename.rename_full st target 3 value with
    | Term.Proj (Term.App (_, code), 0, _) -> code
    | _ -> fail "lost the projected handler"
  in
  let p = Term.explicit "x" in
  let wrap body = Term.Lam (p, Term.Lam (p, Term.Lam (p, body))) in
  let handler env body =
    Term.VLam (p, { Term.env = cells env; body = wrap body })
  in
  let prepare (st : Term.t) =
    st.Term.faces <- { st.faces with Term.path = Term.erased };
    st.scope.completed_globals <- Term.global_count st;
    st.scope.completed_metas <- Term.meta_count st;
    Term.fresh_meta st
  in
  it "should rename pending checked arguments only inside their original scope"
    (fun () ->
      let st = Term.create () in
      st.retain_calls <- true;
      let type_ = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
      let tree = Some (Term.Bind (Term.Body (Term.Var 0))) in
      let id =
        Term.add_global st ~name:"proof" ~type_ ~type_value:set_value
          (Term.Function { tree; builtin = None; constant = None })
      in
      (Term.global st id).projection_status <- Term.Projection_candidate;
      st.scope.completed_globals <- Term.global_count st;
      let meta = Term.fresh_meta st in
      let read arg =
        st.depth <- 0;
        Rename.rename_full st meta 1 (Eval.deferred_call id [ arg ])
      in
      assert_eq
        ~expected:(Term.App (Term.Def id, Term.Var 0))
        (read (variable 0));
      escapes (fun () -> read (variable 2));
      escapes (fun () -> read (Term.VFlex (meta, [])));
      assert_eq ~expected:(Term.Var 0)
        (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
           (fun () -> read (variable 0)));
      (* A projection candidate with a surplus argument still unfolds. *)
      let fn = Term.VLam (p, { Term.env = []; body = Term.Var 0 }) in
      let other = Eval.deferred_call id [ fn; variable 0 ] in
      assert_eq ~expected:(Term.Var 0) (Rename.rename_full st meta 1 other);
      st.scope.completed_globals <- id;
      assert_eq ~expected:(Term.Var 0) (read (variable 0)));
  it
    "should rebase captured levels and inline closed solutions under a \
     projected call" (fun () ->
      let st = Term.create () in
      let earlier = Term.fresh_meta st in
      st.metas.(earlier).solution <-
        Some (Term.VLam (p, { env = []; body = Term.Var 0 }));
      let meta = prepare st in
      let inherited =
        { p with transport_levels = Term.Open_levels (Term.Var 9, Term.Var 14) }
      in
      let body =
        Term.App (Term.Meta earlier, Term.App (Term.Var 4, Term.Var 1))
      in
      let value =
        Term.VLam (inherited, { env = cells [ variable 0 ]; body = wrap body })
      in
      let code = projected st meta value in
      assert_eq
        ~expected:
          (Term.Lam
             ( p,
               wrap
                 (Term.App
                    (Term.Lam (p, Term.Var 0), Term.App (Term.Var 6, Term.Var 1)))
             ))
        code;
      assert_eq ~expected:[ 0 ] (Rename.free_variables 3 code);
      let reopen x =
        let fn =
          Eval.eval st (cells [ variable 11; variable 12; variable x ]) code
        in
        List.fold_left (Eval.apply st) fn (List.map variable [ 1; 2; 3; 4 ])
      in
      List.iter
        (fun x ->
          assert_eq ~expected:(Term.VRigid (x, spine [ variable 3 ])) (reopen x))
        [ 5; 8 ];
      let old = Term.fresh_meta_born st (Term.meta_birth st earlier) in
      let ordinary =
        Term.Lam (inherited, wrap (Term.App (Term.Var 6, Term.Var 1)))
      in
      assert_eq ~expected:ordinary (projected st old value);
      assert_eq ~expected:ordinary
        (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
           (fun () -> projected st meta value)));
  it "should preserve the ordinary scope and occurrence checks on a failed copy"
    (fun () ->
      let st = Term.create () in
      let meta = prepare st in
      let read env body =
        projected st meta (handler env (Term.App (Term.Var 0, body)))
      in
      escapes (fun () -> read [ variable 9 ] (Term.Var 4));
      escapes (fun () -> read [ Term.VFlex (meta, []) ] (Term.Var 4));
      escapes (fun () -> read [] (Term.Meta meta));
      let other = Term.fresh_meta st in
      assert_eq
        ~expected:(Term.Lam (p, wrap (Term.App (Term.Var 0, Term.Meta other))))
        (read [] (Term.Meta other));
      st.metas.(other).solution <-
        Some (Term.VLam (p, { env = []; body = Term.Meta meta }));
      escapes (fun () -> read [] (Term.Meta other));
      let field = Term.VRigid (1, [ Term.EProj (0, Term.erased) ]) in
      assert_eq
        ~expected:
          (Term.Lam
             ( p,
               wrap
                 (Term.App (Term.Var 0, Term.Proj (Term.Var 5, 0, Term.erased)))
             ))
        (read [ field ] (Term.Var 4));
      st.fuel <- 2;
      raises ~expected:"copy step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (read [] (Term.Var 2)));
      st.fuel <- 100;
      assert_eq
        ~expected:(Term.Lam (p, wrap (Term.App (Term.Var 0, Term.Var 2))))
        (read [] (Term.Var 2));
      assert_eq ~expected:0 st.depth);
  it "should reclose a unary injection and check the actual field on fallback"
    (fun () ->
      let st = Term.create () in
      let meta = prepare st in
      let inject x = Term.VCon (Term.erased, cells [ x ]) in
      let body = Term.App (Term.Lam (p, Term.Var 0), Term.Var 4) in
      let read x = projected st meta (handler [ inject x ] body) in
      let code = read (variable 1) in
      assert_eq
        ~expected:
          (Term.Lam
             ( p,
               wrap
                 (Term.App
                    ( Term.Lam (p, Term.Var 0),
                      Term.App (Term.Con Term.erased, Term.Var 5) )) ))
        code;
      let value =
        Eval.eval st (cells [ variable 8; variable 9; variable 10 ]) code
      in
      assert_eq
        ~expected:(inject (variable 9))
        (List.fold_left (Eval.apply st) value
           (List.map variable [ 1; 2; 3; 4 ]));
      escapes (fun () -> read (Term.VFlex (meta, [])));
      escapes (fun () -> read (variable 10)));
  it "should rebase both fields of an injected pair in constructor order"
    (fun () ->
      let st = Term.create () in
      let meta = prepare st in
      let inject x = Term.VCon (Term.erased, cells [ x ]) in
      let pair x y = Term.VCon (Term.erased, cells [ y; x ]) in
      let id = Term.Lam (p, Term.Var 0) in
      let read x =
        projected st meta (handler [ x ] (Term.App (id, Term.Var 4)))
      in
      let code = read (inject (pair (variable 0) (variable 2))) in
      let con = Term.Con Term.erased in
      let tuple = Term.App (Term.App (con, Term.Var 6), Term.Var 4) in
      let normal x = Term.Lam (p, wrap x) in
      let image = Term.App (con, tuple) in
      assert_eq ~expected:(normal (Term.App (id, image))) code;
      let value =
        Eval.eval st (cells [ variable 8; variable 9; variable 10 ]) code
      in
      assert_eq
        ~expected:(inject (pair (variable 10) (variable 8)))
        (List.fold_left (Eval.apply st) value
           (List.map variable [ 1; 2; 3; 4 ]));
      assert_eq
        ~expected:(normal (Term.App (con, image)))
        (read (inject (inject (pair (variable 0) (variable 2)))));
      escapes (fun () ->
          read (inject (pair (variable 0) (Term.VFlex (meta, [])))));
      escapes (fun () -> read (inject (pair (variable 10) (variable 1)))));
  it "should stop at an open declaration or at either copy bound" (fun () ->
      let st = Term.create () in
      let meta = prepare st in
      let late =
        Term.add_global st ~name:"later"
          ~type_:(Term.Sort (Term.Universe (Term.Def Term.level_zero)))
          ~type_value:set_value Term.Axiom
      in
      let id = Term.Lam (p, Term.Var 0) in
      let read body = projected st meta (handler [] (Term.App (id, body))) in
      let normal t = Term.Lam (p, wrap t) in
      assert_eq ~expected:(normal (Term.Def late)) (read (Term.Def late));
      let rec deep n =
        if n = 0 then Term.Var 2 else Term.App (id, deep (n - 1))
      in
      assert_eq ~expected:(normal (Term.Var 2)) (read (deep 64));
      let rec wide n =
        if n = 0 then Term.Var 1
        else
          let child = wide (n - 1) in
          Term.App (Term.App (Term.Var 0, child), child)
      in
      let tree = wide 8 in
      assert_eq ~expected:(normal tree) (read tree);
      assert_eq ~expected:0 st.depth);
  it "should keep a duplicating handler linear until its body is demanded"
    (fun () ->
      let st = Term.create () in
      let meta = prepare st in
      let share =
        Term.Lam (p, Term.App (Term.App (Term.Var 1, Term.Var 0), Term.Var 0))
      in
      let rec chain n =
        if n = 0 then Term.Var 1 else Term.App (share, chain (n - 1))
      in
      let code = chain 12 in
      let before = st.fuel in
      assert_eq
        ~expected:(Term.Lam (p, wrap code))
        (projected st meta (handler [] code));
      assert_eq ~expected:(5 + (7 * 12)) (before - st.fuel);
      let small = chain 6 in
      let value = handler [] small in
      let folded = projected st meta value in
      st.scope.completed_globals <- 0;
      let unfolded = projected st meta value in
      require (folded <> unfolded)
        "expected the ordinary read to duplicate its argument";
      assert_eq ~expected:unfolded
        (Rename.rename_full st meta 3 (Eval.eval st [] folded)));
  it "should bound repeated syntax before retaining an in-scope unique call"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let rec tree n =
        if n = 0 then variable 1
        else
          let child = tree (n - 1) in
          Term.VRigid (1, spine [ child; child ])
      in
      let full = Rename.rename_full st meta 2 in
      let sparse v = Rename.rename st meta 1 2 [ (1, 0) ] v in
      let call argument result = Term.VCall (17, spine [ argument ], result) in
      let small = tree 4 and large = tree 13 in
      assert_eq ~expected:(full small) (full (call (variable 0) small));
      let nested = call (variable 1) (call (variable 0) large) in
      assert_eq ~expected:(Term.App (Term.Def 17, Term.Var 0)) (full nested);
      assert_eq ~expected:(Term.App (Term.Def 17, Term.Var 0)) (sparse nested);
      let pending =
        let type_ = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
        Term.add_global st ~name:"pending" ~type_ ~type_value:set_value
          (Term.Function { tree = None; builtin = None; constant = None })
      in
      let image =
        Term.VBlocked (pending, spine [ large ], Term.undefined pending)
      in
      let blocked x = sparse (call x image) in
      assert_eq
        ~expected:(Term.App (Term.Def 17, Term.Var 0))
        (blocked (variable 1));
      escapes (fun () -> blocked (variable 0));
      Term.restore_depth st 0;
      escapes (fun () -> blocked (Term.VFlex (meta, [])));
      Term.restore_depth st 0;
      assert_eq ~expected:false (Term.meta_solved st meta);
      let captured =
        Eval.with_operand_capture st ~quotation:Term.erased ~return:None
          (fun () -> full nested)
      in
      assert_eq ~expected:(full large) captured;
      assert_eq ~expected:0 (Term.depth st);
      escapes (fun () -> sparse (call (variable 0) large));
      Term.restore_depth st 0;
      escapes (fun () -> full (call (Term.VFlex (meta, [])) large));
      Term.restore_depth st 0;
      st.fuel <- 0;
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (full nested)));
  it "should keep sparse reads private to their inverse and target" (fun () ->
      let st = Term.create () in
      st.faces <- { st.faces with Term.path = Term.erased };
      let m = Term.fresh_meta st and n = Term.fresh_meta st in
      let rec repeat depth leaf =
        if depth = 0 then leaf
        else
          let child = repeat (depth - 1) leaf in
          Term.VCon
            ( Term.erased,
              [ { Term.operand_raw = child }; { Term.operand_raw = child } ] )
      in
      let prefix = repeat 13 (variable 1) in
      let value =
        Term.VCon
          ( Term.erased,
            [
              { Term.operand_raw = Term.VFlex (m, []) };
              { Term.operand_raw = prefix };
            ] )
      in
      let read meta slot =
        st.depth <- 0;
        Rename.rename st meta 1 2 [ (slot, 0) ] value
      in
      let body = read n 1 in
      escapes (fun () -> read n 0);
      mismatch (fun () -> read m 1);
      st.fuel <- 0;
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (read n 1));
      st.fuel <- 100_000;
      assert_eq ~expected:body (read n 1);
      assert_eq ~expected:0 st.depth);
  (* The root and 4,095 constructor nodes bring one sparse read to
     the threshold before it visits the two closures, in source order. *)
  let warmed_pair left right =
    let rec warm n =
      if n = 0 then variable 1
      else
        let child = warm (n - 1) in
        Term.VCon (Term.erased, cells [ child; child ])
    in
    Term.VCon (Term.erased, cells [ right; left; warm 12 ])
  in
  let read_pair st meta left right =
    st.Term.depth <- 0;
    let body = Rename.rename st meta 1 2 [ (1, 0) ] (warmed_pair left right) in
    match body with
    | Term.App (Term.App (_, x), y) -> (body, x == y)
    | _ -> fail "missing solution fields"
  in
  it "should reopen a shared application under the actual solution argument"
    (fun () ->
      let st = Term.create () in
      st.faces <- { st.faces with Term.path = Term.erased };
      let meta = Term.fresh_meta st in
      let binder = Term.explicit "i" in
      let body = Term.App (Term.Var 1, Term.Var 0) in
      let line () =
        Term.VLam (binder, { Term.env = cells [ variable 1 ]; body })
      in
      let left = line () and right = line () in
      let read () = read_pair st meta left right in
      let expected, reused =
        Eval.with_operand_capture st ~quotation:Term.erased ~return:None read
      in
      assert_eq ~expected:false reused;
      st.fuel <- 0;
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (read ()));
      st.fuel <- 1;
      let actual, reused = read () in
      assert_eq ~expected:true reused;
      assert_eq ~expected actual;
      assert_eq ~expected:0 st.fuel;
      assert_eq ~expected:0 st.depth;
      let check level =
        match Eval.eval st (cells [ variable level ]) actual with
        | Term.VCon (_, y :: x :: _) ->
            let arg = variable 7 in
            List.iter
              (fun cell ->
                let fn = Eval.force_operand st cell in
                assert_eq
                  ~expected:(Term.VRigid (level, spine [ arg ]))
                  (Eval.apply st fn arg))
              [ x; y ]
        | _ -> fail "missing reopened fields"
      in
      check 4;
      check 6);
  it "should limit rebuilt environments to eight matching bare levels"
    (fun () ->
      let st = Term.create () in
      st.faces <- { st.faces with Term.path = Term.erased };
      let meta = Term.fresh_meta st in
      let binder = Term.explicit "i" in
      let code = Term.App (Term.Var 1, Term.Var 0) in
      let line body env = Term.VLam (binder, { Term.env; body }) in
      let tail = cells [ Term.VFlex (meta, []) ] in
      let rebuild n tail =
        List.init n (fun _ -> { Term.operand_raw = variable 1 }) @ tail
      in
      let shared body n other =
        let left = line body (rebuild n tail) in
        let right = line body (rebuild n other) in
        snd (read_pair st meta left right)
      in
      assert_eq ~expected:true (shared code 8 tail);
      assert_eq ~expected:false (shared code 9 tail);
      assert_eq ~expected:false
        (shared code 1 (cells [ Term.VFlex (meta, []) ]));
      assert_eq ~expected:false (shared (Term.Var 1) 1 tail);
      let read value =
        fst
          (read_pair st meta
             (line code (rebuild 1 tail))
             (line code ({ Term.operand_raw = value } :: tail)))
      in
      escapes (fun () -> read (variable 0));
      mismatch (fun () -> read (Term.VFlex (meta, [])));
      let projected = Term.VRigid (1, [ Term.EProj (0, 33) ]) in
      match read projected with
      | Term.App (_, Term.Lam (_, Term.App (Term.Proj (Term.Var 1, 0, 33), _)))
        ->
          ()
      | _ -> fail "lost a captured projection");
  it "should fold a path eliminator or fall back to its image" (fun () ->
      let st = Term.create () in
      st.call_inference <- Term.Lossy;
      let type_ = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
      let apply =
        Term.add_global st ~name:"apply" ~type_ ~type_value:set_value
          (Term.Primitive Term.Path_apply)
      in
      let meta = Term.fresh_meta st in
      let eliminator point =
        Term.VCall
          ( apply,
            spine
              [
                set_value; set_value; variable 0; variable 0; variable 0; point;
              ],
            variable 1 )
      in
      let read value =
        st.depth <- 0;
        Rename.rename st meta 2 3 [ (0, 0); (1, 1) ] value
      in
      (match Term.spine_view [] (read (eliminator (variable 1))) with
      | Term.Def head, arguments ->
          assert_eq ~expected:apply head;
          assert_eq ~expected:(Term.Var 0) (List.nth arguments 5)
      | _ -> fail "lost the path eliminator");
      (* The point lies outside the solution, but the image does not. *)
      assert_eq ~expected:(Term.Var 0) (read (eliminator (variable 2))));
  it "should ensure that what a solution cannot say is refused" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let other = Term.fresh_meta st in
      (* A variable that is not an argument escapes the solution's scope, *)
      escapes (fun () -> Rename.rename st meta 1 4 [ (3, 0) ] (variable 2));
      (* a repeated one has no position to stand for, *)
      escapes (fun () ->
          Rename.rename st meta 2 4
            [ (3, Rename.repeated); (3, 0) ]
            (variable 3));
      (* and the metavariable itself would make the solution cyclic. *)
      mismatch (fun () ->
          Rename.rename st meta 1 4 [ (3, 0) ] (Term.VFlex (meta, [])));
      let self spine =
        Rename.rename st meta 1 4 [ (3, 0) ] (Term.VFlex (meta, spine))
      in
      mismatch (fun () -> self [ Term.EApp { Term.operand_raw = variable 3 } ]);
      escapes (fun () -> self [ Term.EProj (0, 100) ]);
      escapes (fun () ->
          self
            [ Term.EApp { Term.operand_raw = variable 3 }; Term.EProj (0, 100) ]);
      require
        (Rename.rename st meta 1 4
           [ (3, 0) ]
           (Term.VFlex (other, [ Term.EApp { Term.operand_raw = variable 3 } ]))
        = Term.App (Term.Meta other, Term.Var 0))
        "another metavariable is kept, with its arguments renamed";
      (* A projection of a variable that is an argument by that projection only. *)
      let key = Rename.projected_key 2 1 in
      require
        (Rename.rename st meta 1 4
           [ (key, 0) ]
           (Term.VRigid (2, [ Term.EProj (1, 101) ]))
        = Term.Var 0)
        "a projected argument was not found";
      escapes (fun () ->
          Rename.rename st meta 1 4
            [ (key, 0) ]
            (Term.VRigid (2, [ Term.EProj (0, 100) ]))));
  it "should reindex transport levels or discard a pair outside the solution"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let binder d c =
        {
          (Term.explicit "x") with
          Term.transport_levels = Term.Open_levels (d, c);
        }
      in
      let value =
        Term.VPi
          ( binder (Term.Var 0) (Term.Var 1),
            Term.VSort Term.VInterval_universe,
            {
              Term.env =
                [
                  { Term.operand_raw = variable 3 };
                  { Term.operand_raw = variable 1 };
                ];
              Term.body = Term.Var 0;
            } )
      in
      let body = Rename.rename st meta 2 4 [ (3, 0); (1, 1) ] value in
      assert_eq
        ~expected:
          (Term.Pi
             ( binder (Term.Var 1) (Term.Var 0),
               Term.Sort Term.Interval_universe,
               Term.Var 0 ))
        body;
      assert_eq ~expected:[ 0; 1 ]
        (List.sort Int.compare (Rename.free_variables 2 body));
      let restricted = Rename.rename st meta 1 4 [ (3, 0) ] value in
      assert_eq
        ~expected:
          (Term.Pi
             (Term.explicit "x", Term.Sort Term.Interval_universe, Term.Var 0))
        restricted;
      assert_eq ~expected:0 (Term.depth st));
  it "should rename a binder tactic in the context outside its binder"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let binder index =
        { (Term.explicit "x") with Term.tactic = Some (Term.Var index) }
      in
      let value =
        Term.VPi
          ( binder 0,
            Term.VSort Term.VInterval_universe,
            {
              Term.env = [ { Term.operand_raw = variable 3 } ];
              Term.body = Term.Var 0;
            } )
      in
      let body = Rename.rename st meta 2 4 [ (3, 0); (1, 1) ] value in
      assert_eq
        ~expected:
          (Term.Pi (binder 1, Term.Sort Term.Interval_universe, Term.Var 0))
        body;
      assert_eq ~expected:[ 0 ] (Rename.free_variables 2 body);
      escapes (fun () -> Rename.rename st meta 1 4 [ (1, 0) ] value));
  it "should ensure that free variables are named by their slots" (fun () ->
      (* In a context of three slots the innermost index 0 is slot 2. *)
      assert_eq ~expected:[ 0; 2 ]
        (Rename.free_variables 3 (Term.App (Term.Var 0, Term.Var 2)));
      assert_eq ~expected:[]
        (Rename.free_variables 3 (Term.Lam (Term.explicit "x", Term.Var 0)));
      require
        (Rename.free_variables 3
           (Term.Lam (Term.explicit "x", Term.App (Term.Var 0, Term.Var 1)))
        = [ 2 ])
        "a variable under a binder was not shifted back";
      require
        (Rename.free_variables 3
           (Term.Pi
              (Term.explicit "x", Term.Var 1, Term.App (Term.Var 2, Term.Var 2)))
        = [ 1 ])
        "a variable was counted twice or missed in a function type";
      require
        (Rename.free_variables 3 (Term.Sort (Term.Universe (Term.Var 2)))
        = [ 0 ])
        "a level variable was missed");
  it "should distinguish depths of a shared application" (fun () ->
      let rec grow n t = if n = 0 then t else grow (n - 1) (Term.App (t, t)) in
      let t = grow 24 (Term.Var 1) in
      let body = Term.Pi (Term.explicit "x", t, t) in
      assert_eq ~expected:[ 1; 0 ] (Rename.free_variables 2 body));
  it "should ensure that full contexts are recognized exactly" (fun () ->
      List.iter
        (fun size ->
          let arguments = List.init size variable in
          require
            (Rename.full_context size (spine arguments))
            "a full context was missed";
          require
            (not (Rename.full_context (size + 1) (spine arguments)))
            "a context with a missing variable was accepted")
        [ 0; 1; 2; 32; 512 ];
      List.iter
        (fun arguments ->
          require
            (not (Rename.full_context 2 (spine arguments)))
            "a nonidentity substitution was accepted")
        [
          [ variable 0; variable 0 ];
          [ variable 1; variable 0 ];
          [ variable 0 ];
          [ variable 0; Term.VRigid (1, [ Term.EProj (0, 100) ]) ];
          [ variable 0; Term.VFlex (0, []) ];
        ]);
  it
    "should ensure that full context renaming agrees with the general algorithm"
    (fun () ->
      List.iter
        (fun size ->
          let st = Term.create () in
          let meta = Term.fresh_meta st in
          let arguments = List.init size variable in
          let _, map =
            match Rename.invert st (spine arguments) with
            | Some inverse -> inverse
            | None -> fail "a full context must invert"
          in
          let values =
            [
              set_value;
              Term.VSort (Term.VStrict_omega 2);
              Term.VSort Term.VInterval_universe;
              variable 0;
              Term.VRigid
                ( 0,
                  [
                    Term.EApp { Term.operand_raw = variable (size - 1) };
                    Term.EProj (0, 100);
                  ] );
              Term.VLam
                ( Term.explicit "x",
                  {
                    Term.env = cells (List.rev arguments);
                    Term.body = Term.App (Term.Var 0, Term.Var 1);
                  } );
              Term.VPi
                ( Term.explicit "x",
                  set_value,
                  { Term.env = []; Term.body = Term.Var 0 } );
            ]
          in
          let rec check = function
            | [] -> ()
            | value :: rest ->
                require
                  (Term.equal_terms
                     (Rename.rename st meta size size map value)
                     (Rename.rename_full st meta size value))
                  "identity renaming changed the term";
                check rest
          in
          check values;
          escapes (fun () -> Rename.rename_full st meta size (variable (-1)));
          escapes (fun () -> Rename.rename_full st meta size (variable size));
          mismatch (fun () ->
              Rename.rename_full st meta size (Term.VFlex (meta, []))))
        [ 1; 2; 16; 128 ])
