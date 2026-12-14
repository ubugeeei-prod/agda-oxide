let describe, assert_eq = Test.(describe, assert_eq)
let require, raises = Test.(require, raises)
let measure_allocation, fail = Test.(measure_allocation, fail)
let cells values = List.map (fun value -> { Term.operand_raw = value }) values

let () =
  describe "rename" @@ fun it ->
  let variable level = Term.VRigid (level, []) in

  let set_value = Term.VSort (Term.VUniverse Term.zero_level) in

  (* A spine is kept with the last argument first. *)
  let spine arguments =
    List.rev_map
      (fun argument -> Term.EApp { Term.operand_raw = argument })
      arguments
  in

  let escapes rename =
    raises ~expected:"Exit"
      ~matches:(function Exit -> true | _ -> false)
      (fun () -> ignore (rename () : Term.term))
  in

  let mismatch rename =
    raises ~expected:"Term.Mismatch"
      ~matches:(function Term.Mismatch -> true | _ -> false)
      (fun () -> ignore (rename () : Term.term))
  in

  let compare_pattern ~level arguments values =
    let spine = spine arguments in
    let expected = Term.create () and actual = Term.create () in
    let expected_meta = Term.fresh_meta expected
    and actual_meta = Term.fresh_meta actual in
    let outcome state attempt value =
      state.Term.depth <- 0;
      try Ok (attempt value) with
      | Exit -> Error `Escape
      | Term.Mismatch -> Error `Occurs
    in
    let reference value =
      match Rename.invert expected spine with
      | None -> None
      | Some (arity, map) ->
          Some
            (arity, Rename.rename expected expected_meta arity level map value)
    in
    let candidate value =
      match Rename.rename_pattern actual actual_meta level spine value with
      | None -> None
      | Some { arity; body } -> Some (arity, body)
    in
    List.iter
      (fun value ->
        assert_eq
          ~expected:(outcome expected reference value)
          (outcome actual candidate value))
      values
  in
  it "should retry a lossy field call only within the surviving scope"
    (fun () ->
      let st = Term.create () in
      st.Term.call_inference <- Term.Lossy;
      let meta = Term.fresh_meta st in
      let call =
        Term.VCall
          ( 17,
            spine [ variable 0; variable 1 ],
            Term.VRigid (1, [ Term.EProj (0, 18) ]) )
      in
      assert_eq
        ~expected:(Term.App (Term.App (Term.Def 17, Term.Var 1), Term.Var 0))
        (Rename.rename_full st meta 2 call);
      assert_eq
        ~expected:(Term.Proj (Term.Var 0, 0, 18))
        (Rename.rename st meta 1 2 [ (1, 0) ] call);
      assert_eq ~expected:0 (Term.depth st);
      escapes (fun () -> Rename.rename st meta 1 2 [ (0, 0) ] call));
  it "should check every argument of a reduced lossy call" (fun () ->
      let st = Term.create () in
      st.Term.call_inference <- Term.Lossy;
      let meta = Term.fresh_meta st in
      let call argument =
        Term.VCall
          ( 17,
            spine [ variable 0; variable 1 ],
            Term.VRigid (1, spine [ argument ]) )
      in
      let rename argument =
        Rename.rename st meta 2 3 [ (1, 0); (2, 1) ] (call argument)
      in
      assert_eq
        ~expected:(Term.App (Term.Var 1, Term.Var 0))
        (rename (variable 2));
      assert_eq ~expected:0 (Term.depth st);
      escapes (fun () -> rename (variable 0));
      mismatch (fun () -> rename (Term.VFlex (meta, []))));
  it "should agree with sparse renaming at dense context boundaries" (fun () ->
      let reverse width =
        List.init width (fun index -> variable (width - index - 1))
      in
      List.iter
        (fun (level, width) ->
          compare_pattern ~level (reverse width)
            [ variable 0; variable (width - 1); variable width; variable level ])
        [ (31, 31); (32, 32); (128, 32); (129, 32); (4096, 1024); (4097, 1024) ];
      let arguments = reverse 32 in
      compare_pattern ~level:32 arguments [ variable (-1) ];
      compare_pattern ~level:32
        (variable (-1) :: arguments)
        [ set_value; variable 0 ];
      compare_pattern ~level:32
        (List.init 4097 (fun _ -> variable 0))
        [ set_value; variable 0 ];
      let binder = Term.explicit "x" in
      let lambda =
        Term.VLam
          ( binder,
            {
              Term.env = [ { Term.operand_raw = variable 31 } ];
              Term.body = Term.Lam (binder, Term.App (Term.Var 1, Term.Var 2));
            } )
      in
      compare_pattern ~level:36 arguments
        [
          lambda;
          Term.VRigid (31, [ Term.EProj (0, 100) ]);
          Term.VRigid (32, [ Term.EProj (0, 100) ]);
          Term.VFlex (0, []);
        ];
      compare_pattern ~level:36 (variable 31 :: arguments)
        [ set_value; variable 31; variable 0 ];
      let projection = Term.VRigid (35, [ Term.EProj (1, 101) ]) in
      compare_pattern ~level:36 (projection :: arguments)
        [ projection; variable 35; variable 0 ]);
  it
    "should preserve the outer argument and both new binders in a dense context"
    (fun () ->
      let st = Term.create ~max_depth:16 () in
      let meta = Term.fresh_meta st in
      let arguments = spine (List.init 32 (fun n -> variable (n + 4))) in
      let outer = Term.explicit "outer" and inner = Term.explicit "inner" in
      let value =
        Eval.eval st
          (cells [ variable 33 ])
          (Term.Lam
             ( outer,
               Term.Pi (inner, Term.Var 1, Term.App (Term.Var 1, Term.Var 0)) ))
      in
      let expected =
        Term.Lam
          (outer, Term.Pi (inner, Term.Var 3, Term.App (Term.Var 1, Term.Var 0)))
      in
      for _ = 1 to 10 do
        match Rename.rename_pattern st meta 36 arguments value with
        | Some { arity; body } ->
            assert_eq ~expected:(32, expected) (arity, body)
        | None -> fail "expected a dense pattern"
      done;
      assert_eq ~expected:0 (Term.depth st));
  it "should keep the dense position table off the GC heap" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let size = 512 and iterations = 2000 in
      let arguments =
        spine (List.init size (fun n -> variable (size - n - 1)))
      in
      let value = Term.VLit (Term.Nat 42) in
      let before = Gc.allocated_bytes () in
      for _ = 1 to iterations do
        match Rename.rename_pattern st meta size arguments value with
        | Some { arity; body = Term.Lit (Term.Nat 42) } when arity = size -> ()
        | _ -> fail "dense renaming changed the closed body"
      done;
      let bytes = Gc.allocated_bytes () -. before in
      (* A small result term can allocate. A 512-slot heap array cannot fit. *)
      require
        (bytes < 128. *. float iterations)
        "dense position scratch was allocated on the GC heap");
  it "should keep inverse scratch and lookup off the GC heap" (fun () ->
      let st = Term.create () in
      let arguments = spine (List.init 8 variable |> List.rev) in
      measure_allocation "pattern_inverse" ~iterations:100000 ~expected:800000
        (fun () ->
          let mutable checksum = 0 in
          for _ = 1 to 100000 do
            match Rename.invert st arguments with
            | None -> fail "the permuted context was not a pattern"
            | Some (size, positions) ->
                (match Rename.position 3 positions with
                | This 4 -> ()
                | _ -> fail "the permuted inverse had the wrong position");
                checksum <- checksum + size
          done;
          checksum));
  it "should preserve first-match lookup for signed machine keys" (fun () ->
      let keys = [ min_int; min_int + 1; -4097; -1; 0; 1; max_int ] in
      List.iter
        (fun key ->
          let entries = List.mapi (fun i other -> (other, i)) keys in
          let entries = (key, Rename.repeated) :: entries in
          List.iter
            (fun needle ->
              match
                (List.assoc_opt needle entries, Rename.position needle entries)
              with
              | None, Null -> ()
              | Some expected, This actual -> assert_eq ~expected actual
              | _ -> fail "nullable lookup changed the first matching entry")
            (2 :: keys))
        keys);
  it "should preserve constructor fields and universe atoms" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let map = [ (3, 0); (1, 1) ] in
      assert_eq
        ~expected:(Term.App (Term.App (Term.Con 7, Term.Var 1), Term.Var 0))
        (Rename.rename st meta 2 4 map
           (Term.VCon
              ( 7,
                [
                  { Term.operand_raw = variable 1 };
                  { Term.operand_raw = variable 3 };
                ] )));
      let expected = Eval.level_term 2 [ (Term.Var 1, 3); (Term.Var 0, 1) ] in
      assert_eq ~expected
        (Rename.rename st meta 2 4 map
           (Term.VLevel (2, [ (variable 3, 3); (variable 1, 1) ]))));
  it
    "should ensure that distinct variables take the positions they are given in"
    (fun () ->
      let st = Term.create () in
      require
        (Rename.invert st (spine [ variable 3; variable 1 ])
        = Some (2, [ (1, 1); (3, 0) ]))
        "the arguments were not numbered in order";
      require
        (Rename.invert st [] = Some (0, []))
        "an empty spine has no positions";
      require
        (Rename.position 3 [ (1, 1); (3, 0) ] = This 0)
        "the first argument is at position 0";
      require
        (Rename.position 2 [ (1, 1); (3, 0) ] = Null)
        "a variable that is no argument has no position";
      require
        (Rename.mapped 1 [ (1, 1); (3, 0) ] && not (Rename.mapped 2 [ (1, 1) ]))
        "membership in the map is by key");
  it
    "should ensure that only variables and their projections are pattern \
     arguments" (fun () ->
      let st = Term.create () in
      require
        (Rename.invert st (spine [ variable 0; set_value ]) = None)
        "a sort was taken for a pattern argument";
      require
        (Rename.invert st [ Term.EProj (0, 100) ] = None)
        "a projected metavariable was taken for a pattern";
      let projected field =
        Term.VRigid (0, [ Term.EProj (field, 100 + field) ])
      in
      require
        (Rename.invert st (spine [ projected 0; projected 1 ])
        = Some
            (2, [ (Rename.projected_key 0 1, 1); (Rename.projected_key 0 0, 0) ])
        )
        "two projections of one variable are two arguments";
      (* The variable itself next to its projection is not a pattern, in either
     order: the two overlap. *)
      require
        (Rename.invert st (spine [ variable 0; projected 0 ]) = None)
        "a projection after its variable was taken for a pattern argument";
      require
        (Rename.invert st (spine [ projected 0; variable 0 ]) = None)
        "a variable after its projection was taken for a pattern argument";
      (* A variable's key is its number; the key of a projection is negative,
     so the two never meet. *)
      require
        (Rename.projected_key 0 0 < 0
        && Rename.projected_key 0 1 <> Rename.projected_key 1 0
        && Rename.projected_key 0 4095 <> Rename.projected_key 1 0)
        "the keys of projections are negative and distinct");
  it "should take a projection of a projection for a pattern argument"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      (* [snd (fst p)]: the spine keeps the outer projection first. *)
      let nested inner outer =
        Term.VRigid
          ( 0,
            [ Term.EProj (outer, 200 + outer); Term.EProj (inner, 100 + inner) ]
          )
      in
      let projected field =
        Term.VRigid (0, [ Term.EProj (field, 100 + field) ])
      in
      require
        (Rename.invert st (spine [ nested 0 1; nested 1 0 ])
        = Some
            (2, [ (Rename.nested_key 0 1 0, 1); (Rename.nested_key 0 0 1, 0) ])
        )
        "two projections of projections are two arguments";
      require
        (Rename.nested_key 0 0 0 <> Rename.projected_key 0 0
        && Rename.nested_key 0 4095 4095 <> Rename.projected_key 1 0
        && Rename.nested_key 0 0 1 <> Rename.nested_key 0 1 0)
        "the keys of nested projections are distinct";
      (* A nested projection overlaps its variable and the projection it
         projects, in either order. *)
      List.iter
        (fun arguments ->
          require
            (Rename.invert st (spine arguments) = None)
            "an overlapping projection was taken for a pattern argument")
        [
          [ nested 0 1; projected 0 ];
          [ projected 0; nested 0 1 ];
          [ nested 0 1; variable 0 ];
          [ variable 0; nested 0 1 ];
          [ nested 0 1; nested 0 1 ];
        ];
      require
        (Rename.invert st (spine [ nested 0 1; projected 1 ]) <> None)
        "a projection of another field was refused";
      List.iter
        (fun projection ->
          require
            (Rename.invert st (spine [ projection ]) = None)
            "a field beyond the limit was taken for a pattern argument")
        [ nested 0 4096; nested 4096 0 ];
      let solve arguments value =
        match Rename.rename_pattern st meta 1 (spine arguments) value with
        | Some { arity; body } -> Some (arity, body)
        | None -> None
        | exception Exit -> None
      in
      assert_eq
        ~expected:
          (Some (2, Term.App (Term.App (Term.Con 7, Term.Var 1), Term.Var 0)))
        (solve
           [ nested 0 1; nested 1 0 ]
           (Term.VCon
              ( 7,
                [
                  { Term.operand_raw = nested 1 0 };
                  { Term.operand_raw = nested 0 1 };
                ] )));
      (* An argument [fst p] also renames [snd (fst p)] through it. *)
      assert_eq
        ~expected:(Some (1, Term.Proj (Term.Var 0, 1, 201)))
        (solve [ projected 0 ] (nested 0 1));
      assert_eq ~expected:None (solve [ nested 0 1 ] (nested 0 0));
      assert_eq ~expected:None (solve [ nested 0 1 ] (nested 4096 0));
      assert_eq ~expected:None
        (solve
           [ nested 0 1 ]
           (Term.VRigid (0, [ Term.EProj (4096, 0); Term.EProj (0, 0) ]))));
  it "should ensure that a variable given twice has no position" (fun () ->
      let st = Term.create () in
      require
        (Rename.invert st (spine [ variable 0; variable 1; variable 0 ])
        = Some (3, [ (0, Rename.repeated); (1, 1); (0, 0) ]))
        "the repetition was not marked";
      (* The first entry found for the variable is the mark. *)
      require
        (Rename.position 0 [ (0, Rename.repeated); (1, 1); (0, 0) ]
        = This Rename.repeated)
        "the repeated variable still has a position");
  it "should keep projections distinct across adjacent variable slots"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let projection slot field =
        Term.VRigid (slot, [ Term.EProj (field, 100) ])
      in
      let last = projection 2 4095 and next = projection 3 0 in
      let check arguments expected =
        let value =
          Term.VCon
            ( 7,
              [
                { Term.operand_raw = variable 4 };
                { Term.operand_raw = next };
                { Term.operand_raw = last };
              ] )
        in
        let actual =
          match Rename.rename_pattern st meta 5 (spine arguments) value with
          | Some { arity; body } -> Some (arity, body)
          | None -> None
        in
        assert_eq ~expected actual
      in
      check
        [ last; next; variable 4 ]
        (Some
           ( 3,
             Term.App
               ( Term.App (Term.App (Term.Con 7, Term.Var 2), Term.Var 1),
                 Term.Var 0 ) ));
      check
        [ next; last; variable 4 ]
        (Some
           ( 3,
             Term.App
               ( Term.App (Term.App (Term.Con 7, Term.Var 1), Term.Var 2),
                 Term.Var 0 ) ));
      check [ last; variable 4; variable 2 ] None;
      check [ variable 2; variable 4; last ] None;
      check [ last; next; last ] None;
      let outside = spine [ projection 2 4096 ] in
      assert_eq ~expected:true
        (match
           Rename.rename_pattern st meta 5 outside (Term.VLit (Term.Nat 0))
         with
        | None -> true
        | Some _ -> false));
  it "should keep eliminations after a projected pattern argument" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let projected = Term.VRigid (2, [ Term.EProj (4095, 100) ]) in
      let value =
        Term.VRigid
          ( 2,
            [
              Term.EProj (1, 101);
              Term.EApp { Term.operand_raw = variable 4 };
              Term.EProj (4095, 100);
            ] )
      in
      match
        Rename.rename_pattern st meta 5 (spine [ projected; variable 4 ]) value
      with
      | Some { arity; body } ->
          assert_eq
            ~expected:(2, Term.Proj (Term.App (Term.Var 1, Term.Var 0), 1, 101))
            (arity, body)
      | None -> fail "expected a projected pattern");
  it "should ensure that a frozen metavariable is an argument like a variable"
    (fun () ->
      let st = Term.create () in
      let frozen = Term.fresh_meta st in
      let open_ = Term.fresh_meta st in
      Term.freeze_meta st frozen;
      require
        (Rename.invert st (spine [ Term.VFlex (frozen, []); variable 0 ])
        = Some (2, [ (0, 1); (Rename.frozen_key frozen, 0) ]))
        "a frozen metavariable was not taken for an argument";
      require
        (Rename.invert st (spine [ Term.VFlex (open_, []) ]) = None)
        "an open metavariable was taken for an argument";
      require
        (Rename.frozen_key frozen < Rename.projected_key 1000 4095)
        "the key of a frozen metavariable is below every other key");
  it "should distinguish two frozen arguments and reject a repeated one"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let first = Term.fresh_meta st and second = Term.fresh_meta st in
      Term.freeze_meta st first;
      Term.freeze_meta st second;
      let first_arg = Term.VFlex (first, [])
      and second_arg = Term.VFlex (second, []) in
      let convert arguments value =
        match Rename.rename_pattern st meta 1 (spine arguments) value with
        | Some { arity; body } -> Some (arity, body)
        | None -> None
      in
      assert_eq
        ~expected:(Some (3, Term.Var 2))
        (convert [ first_arg; variable 0; second_arg ] first_arg);
      assert_eq
        ~expected:(Some (3, Term.Var 0))
        (convert [ first_arg; variable 0; second_arg ] second_arg);
      assert_eq ~expected:None (convert [ first_arg; first_arg ] first_arg);
      require
        (Rename.frozen_key second < Rename.projected_key 1000 4095)
        "the second frozen argument must also have a reserved key");
  it "should stop renaming at the depth budget" (fun () ->
      let st = Term.create ~max_depth:0 () in
      let meta = Term.fresh_meta st in
      raises ~expected:"depth budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () ->
          ignore (Rename.rename_full st meta 0 (Term.VLit (Term.Nat 0)))));
  it "should ensure that a value is renamed into the parameters of a solution"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let map = [ (1, 1); (3, 0) ] in
      (* With two parameters, position 0 is the outer one. *)
      require
        (Rename.rename st meta 2 4 map (variable 3) = Term.Var 1)
        "the first argument is the outer parameter";
      require
        (Rename.rename st meta 2 4 map (variable 1) = Term.Var 0)
        "the last argument is the inner parameter";
      require
        (Rename.rename st meta 2 4 map
           (Term.VRigid (3, [ Term.EApp { Term.operand_raw = variable 1 } ]))
        = Term.App (Term.Var 1, Term.Var 0))
        "an application is renamed part by part";
      (* Under a binder the bound variable is the innermost. *)
      require
        (Rename.rename st meta 2 4 map
           (Term.VLam
              (Term.explicit "y", { Term.env = []; Term.body = Term.Var 0 }))
        = Term.Lam (Term.explicit "y", Term.Var 0))
        "a bound variable was renamed";
      require
        (Rename.rename st meta 2 4 map set_value
        = Term.Sort (Term.Universe (Term.Def Term.level_zero)))
        "a closed value changed");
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
