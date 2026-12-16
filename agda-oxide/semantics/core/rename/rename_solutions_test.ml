let require, raises, assert_eq, fail = Test.(require, raises, assert_eq, fail)

let cells, variable, set_value, spine, escapes, mismatch =
  Rename_fixture_test.(cells, variable, set_value, spine, escapes, mismatch)

let register it =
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
      require
        (List.sort Int.compare
           (Rename.free_variables 3 (Term.App (Term.Var 0, Term.Var 2)))
        = [ 0; 2 ])
        "indices were not turned into slots";
      require
        (Rename.free_variables 3 (Term.Lam (Term.explicit "x", Term.Var 0)) = [])
        "a bound variable was counted";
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
