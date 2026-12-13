let describe, assert_eq = Test.(describe, assert_eq)
let require, raises = Test.(require, raises)
let measure_allocation, fail = Test.(measure_allocation, fail)

open Term

let () =
  describe "rename" @@ fun it ->
  let variable level = VRigid (level, []) in

  let set_value = VSort (VUniverse zero_level) in

  (* A spine is kept with the last argument first. *)
  let spine arguments =
    List.rev_map (fun argument -> EApp argument) arguments
  in

  let escapes rename =
    raises ~expected:"Exit"
      ~matches:(function Exit -> true | _ -> false)
      (fun () -> ignore (rename () : term))
  in

  let mismatch rename =
    raises ~expected:"Term.Mismatch"
      ~matches:(function Mismatch -> true | _ -> false)
      (fun () -> ignore (rename () : term))
  in

  let compare_pattern ~level arguments values =
    let spine = spine arguments in
    let expected = create () and actual = create () in
    let expected_meta = fresh_meta expected
    and actual_meta = fresh_meta actual in
    let outcome state attempt value =
      state.depth <- 0;
      try Ok (attempt value) with
      | Exit -> Error `Escape
      | Mismatch -> Error `Occurs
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
      let st = create () in
      st.call_inference <- Lossy;
      let meta = fresh_meta st in
      let call =
        VCall
          (17, spine [ variable 0; variable 1 ], VRigid (1, [ EProj (0, 18) ]))
      in
      assert_eq
        ~expected:(App (App (Def 17, Var 1), Var 0))
        (Rename.rename_full st meta 2 call);
      assert_eq
        ~expected:(Proj (Var 0, 0, 18))
        (Rename.rename st meta 1 2 [ (1, 0) ] call);
      assert_eq ~expected:0 (depth st);
      escapes (fun () -> Rename.rename st meta 1 2 [ (0, 0) ] call));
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
      let binder = explicit "x" in
      let lambda =
        VLam
          ( binder,
            { env = [ variable 31 ]; body = Lam (binder, App (Var 1, Var 2)) }
          )
      in
      compare_pattern ~level:36 arguments
        [
          lambda;
          VRigid (31, [ EProj (0, 100) ]);
          VRigid (32, [ EProj (0, 100) ]);
          VFlex (0, []);
        ];
      compare_pattern ~level:36 (variable 31 :: arguments)
        [ set_value; variable 31; variable 0 ];
      let projection = VRigid (35, [ EProj (1, 101) ]) in
      compare_pattern ~level:36 (projection :: arguments)
        [ projection; variable 35; variable 0 ]);
  it
    "should preserve the outer argument and both new binders in a dense context"
    (fun () ->
      let st = create ~max_depth:16 () in
      let meta = fresh_meta st in
      let arguments = spine (List.init 32 (fun n -> variable (n + 4))) in
      let outer = explicit "outer" and inner = explicit "inner" in
      let value =
        Eval.eval st
          [ variable 33 ]
          (Lam (outer, Pi (inner, Var 1, App (Var 1, Var 0))))
      in
      let expected = Lam (outer, Pi (inner, Var 3, App (Var 1, Var 0))) in
      for _ = 1 to 10 do
        match Rename.rename_pattern st meta 36 arguments value with
        | Some { arity; body } ->
            assert_eq ~expected:(32, expected) (arity, body)
        | None -> fail "expected a dense pattern"
      done;
      assert_eq ~expected:0 (depth st));
  it "should keep the dense position table off the GC heap" (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      let size = 512 and iterations = 2000 in
      let arguments =
        spine (List.init size (fun n -> variable (size - n - 1)))
      in
      let value = VLit (Nat 42) in
      let before = Gc.allocated_bytes () in
      for _ = 1 to iterations do
        match Rename.rename_pattern st meta size arguments value with
        | Some { arity; body = Lit (Nat 42) } when arity = size -> ()
        | _ -> fail "dense renaming changed the closed body"
      done;
      let bytes = Gc.allocated_bytes () -. before in
      (* A small result term can allocate. A 512-slot heap array cannot fit. *)
      require
        (bytes < 128. *. float iterations)
        "dense position scratch was allocated on the GC heap");
  it "should keep inverse scratch and lookup off the GC heap" (fun () ->
      let st = create () in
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
      let st = create () in
      let meta = fresh_meta st in
      let map = [ (3, 0); (1, 1) ] in
      assert_eq
        ~expected:(App (App (Con 7, Var 1), Var 0))
        (Rename.rename st meta 2 4 map (VCon (7, [ variable 1; variable 3 ])));
      let expected = Eval.level_term 2 [ (Var 1, 3); (Var 0, 1) ] in
      assert_eq ~expected
        (Rename.rename st meta 2 4 map
           (VLevel (2, [ (variable 3, 3); (variable 1, 1) ]))));
  it
    "should ensure that distinct variables take the positions they are given in"
    (fun () ->
      let st = create () in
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
      let st = create () in
      require
        (Rename.invert st (spine [ variable 0; set_value ]) = None)
        "a sort was taken for a pattern argument";
      require
        (Rename.invert st [ EProj (0, 100) ] = None)
        "a projected metavariable was taken for a pattern";
      let projected field = VRigid (0, [ EProj (field, 100 + field) ]) in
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
      let st = create () in
      let meta = fresh_meta st in
      (* [snd (fst p)]: the spine keeps the outer projection first. *)
      let nested inner outer =
        VRigid (0, [ EProj (outer, 200 + outer); EProj (inner, 100 + inner) ])
      in
      let projected field = VRigid (0, [ EProj (field, 100 + field) ]) in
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
        ~expected:(Some (2, App (App (Con 7, Var 1), Var 0)))
        (solve
           [ nested 0 1; nested 1 0 ]
           (VCon (7, [ nested 1 0; nested 0 1 ])));
      (* An argument [fst p] also renames [snd (fst p)] through it. *)
      assert_eq
        ~expected:(Some (1, Proj (Var 0, 1, 201)))
        (solve [ projected 0 ] (nested 0 1));
      assert_eq ~expected:None (solve [ nested 0 1 ] (nested 0 0));
      assert_eq ~expected:None (solve [ nested 0 1 ] (nested 4096 0));
      assert_eq ~expected:None
        (solve [ nested 0 1 ] (VRigid (0, [ EProj (4096, 0); EProj (0, 0) ]))));
  it "should ensure that a variable given twice has no position" (fun () ->
      let st = create () in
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
      let st = create () in
      let meta = fresh_meta st in
      let projection slot field = VRigid (slot, [ EProj (field, 100) ]) in
      let last = projection 2 4095 and next = projection 3 0 in
      let check arguments expected =
        let value = VCon (7, [ variable 4; next; last ]) in
        let actual =
          match Rename.rename_pattern st meta 5 (spine arguments) value with
          | Some { arity; body } -> Some (arity, body)
          | None -> None
        in
        assert_eq ~expected actual
      in
      check
        [ last; next; variable 4 ]
        (Some (3, App (App (App (Con 7, Var 2), Var 1), Var 0)));
      check
        [ next; last; variable 4 ]
        (Some (3, App (App (App (Con 7, Var 1), Var 2), Var 0)));
      check [ last; variable 4; variable 2 ] None;
      check [ variable 2; variable 4; last ] None;
      check [ last; next; last ] None;
      let outside = spine [ projection 2 4096 ] in
      assert_eq ~expected:true
        (match Rename.rename_pattern st meta 5 outside (VLit (Nat 0)) with
        | None -> true
        | Some _ -> false));
  it "should keep eliminations after a projected pattern argument" (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      let projected = VRigid (2, [ EProj (4095, 100) ]) in
      let value =
        VRigid (2, [ EProj (1, 101); EApp (variable 4); EProj (4095, 100) ])
      in
      match
        Rename.rename_pattern st meta 5 (spine [ projected; variable 4 ]) value
      with
      | Some { arity; body } ->
          assert_eq
            ~expected:(2, Proj (App (Var 1, Var 0), 1, 101))
            (arity, body)
      | None -> fail "expected a projected pattern");
  it "should ensure that a frozen metavariable is an argument like a variable"
    (fun () ->
      let st = create () in
      let frozen = fresh_meta st in
      let open_ = fresh_meta st in
      freeze_meta st frozen;
      require
        (Rename.invert st (spine [ VFlex (frozen, []); variable 0 ])
        = Some (2, [ (0, 1); (Rename.frozen_key frozen, 0) ]))
        "a frozen metavariable was not taken for an argument";
      require
        (Rename.invert st (spine [ VFlex (open_, []) ]) = None)
        "an open metavariable was taken for an argument";
      require
        (Rename.frozen_key frozen < Rename.projected_key 1000 4095)
        "the key of a frozen metavariable is below every other key");
  it "should distinguish two frozen arguments and reject a repeated one"
    (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      let first = fresh_meta st and second = fresh_meta st in
      freeze_meta st first;
      freeze_meta st second;
      let first_arg = VFlex (first, []) and second_arg = VFlex (second, []) in
      let convert arguments value =
        match Rename.rename_pattern st meta 1 (spine arguments) value with
        | Some { arity; body } -> Some (arity, body)
        | None -> None
      in
      assert_eq
        ~expected:(Some (3, Var 2))
        (convert [ first_arg; variable 0; second_arg ] first_arg);
      assert_eq
        ~expected:(Some (3, Var 0))
        (convert [ first_arg; variable 0; second_arg ] second_arg);
      assert_eq ~expected:None (convert [ first_arg; first_arg ] first_arg);
      require
        (Rename.frozen_key second < Rename.projected_key 1000 4095)
        "the second frozen argument must also have a reserved key");
  it "should stop renaming at the depth budget" (fun () ->
      let st = create ~max_depth:0 () in
      let meta = fresh_meta st in
      raises ~expected:"depth budget"
        ~matches:(function Resource_exhausted Depth -> true | _ -> false)
        (fun () -> ignore (Rename.rename_full st meta 0 (VLit (Nat 0)))));
  it "should ensure that a value is renamed into the parameters of a solution"
    (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      let map = [ (1, 1); (3, 0) ] in
      (* With two parameters, position 0 is the outer one. *)
      require
        (Rename.rename st meta 2 4 map (variable 3) = Var 1)
        "the first argument is the outer parameter";
      require
        (Rename.rename st meta 2 4 map (variable 1) = Var 0)
        "the last argument is the inner parameter";
      require
        (Rename.rename st meta 2 4 map (VRigid (3, [ EApp (variable 1) ]))
        = App (Var 1, Var 0))
        "an application is renamed part by part";
      (* Under a binder the bound variable is the innermost. *)
      require
        (Rename.rename st meta 2 4 map
           (VLam (explicit "y", { env = []; body = Var 0 }))
        = Lam (explicit "y", Var 0))
        "a bound variable was renamed";
      require
        (Rename.rename st meta 2 4 map set_value
        = Sort (Universe (Def level_zero)))
        "a closed value changed");
  it "should ensure that what a solution cannot say is refused" (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      let other = fresh_meta st in
      (* A variable that is not an argument escapes the solution's scope, *)
      escapes (fun () -> Rename.rename st meta 1 4 [ (3, 0) ] (variable 2));
      (* a repeated one has no position to stand for, *)
      escapes (fun () ->
          Rename.rename st meta 2 4
            [ (3, Rename.repeated); (3, 0) ]
            (variable 3));
      (* and the metavariable itself would make the solution cyclic. *)
      mismatch (fun () ->
          Rename.rename st meta 1 4 [ (3, 0) ] (VFlex (meta, [])));
      let self spine =
        Rename.rename st meta 1 4 [ (3, 0) ] (VFlex (meta, spine))
      in
      mismatch (fun () -> self [ EApp (variable 3) ]);
      escapes (fun () -> self [ EProj (0, 100) ]);
      escapes (fun () -> self [ EApp (variable 3); EProj (0, 100) ]);
      require
        (Rename.rename st meta 1 4
           [ (3, 0) ]
           (VFlex (other, [ EApp (variable 3) ]))
        = App (Meta other, Var 0))
        "another metavariable is kept, with its arguments renamed";
      (* A projection of a variable that is an argument by that projection only. *)
      let key = Rename.projected_key 2 1 in
      require
        (Rename.rename st meta 1 4 [ (key, 0) ] (VRigid (2, [ EProj (1, 101) ]))
        = Var 0)
        "a projected argument was not found";
      escapes (fun () ->
          Rename.rename st meta 1 4
            [ (key, 0) ]
            (VRigid (2, [ EProj (0, 100) ]))));
  it "should reindex transport levels or discard a pair outside the solution"
    (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      let binder d c =
        { (explicit "x") with transport_levels = Open_levels (d, c) }
      in
      let value =
        VPi
          ( binder (Var 0) (Var 1),
            VSort VInterval_universe,
            { env = [ variable 3; variable 1 ]; body = Var 0 } )
      in
      let body = Rename.rename st meta 2 4 [ (3, 0); (1, 1) ] value in
      assert_eq
        ~expected:(Pi (binder (Var 1) (Var 0), Sort Interval_universe, Var 0))
        body;
      assert_eq ~expected:[ 0; 1 ]
        (List.sort Int.compare (Rename.free_variables 2 body));
      let restricted = Rename.rename st meta 1 4 [ (3, 0) ] value in
      assert_eq
        ~expected:(Pi (explicit "x", Sort Interval_universe, Var 0))
        restricted;
      assert_eq ~expected:0 (depth st));
  it "should rename a binder tactic in the context outside its binder"
    (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      let binder index = { (explicit "x") with tactic = Some (Var index) } in
      let value =
        VPi
          ( binder 0,
            VSort VInterval_universe,
            { env = [ variable 3 ]; body = Var 0 } )
      in
      let body = Rename.rename st meta 2 4 [ (3, 0); (1, 1) ] value in
      assert_eq ~expected:(Pi (binder 1, Sort Interval_universe, Var 0)) body;
      assert_eq ~expected:[ 0 ] (Rename.free_variables 2 body);
      escapes (fun () -> Rename.rename st meta 1 4 [ (1, 0) ] value));
  it "should ensure that free variables are named by their slots" (fun () ->
      (* In a context of three slots the innermost index 0 is slot 2. *)
      require
        (List.sort Int.compare (Rename.free_variables 3 (App (Var 0, Var 2)))
        = [ 0; 2 ])
        "indices were not turned into slots";
      require
        (Rename.free_variables 3 (Lam (explicit "x", Var 0)) = [])
        "a bound variable was counted";
      require
        (Rename.free_variables 3 (Lam (explicit "x", App (Var 0, Var 1)))
        = [ 2 ])
        "a variable under a binder was not shifted back";
      require
        (Rename.free_variables 3 (Pi (explicit "x", Var 1, App (Var 2, Var 2)))
        = [ 1 ])
        "a variable was counted twice or missed in a function type";
      require
        (Rename.free_variables 3 (Sort (Universe (Var 2))) = [ 0 ])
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
          [ variable 0; VRigid (1, [ EProj (0, 100) ]) ];
          [ variable 0; VFlex (0, []) ];
        ]);
  it
    "should ensure that full context renaming agrees with the general algorithm"
    (fun () ->
      List.iter
        (fun size ->
          let st = create () in
          let meta = fresh_meta st in
          let arguments = List.init size variable in
          let _, map =
            match Rename.invert st (spine arguments) with
            | Some inverse -> inverse
            | None -> fail "a full context must invert"
          in
          let values =
            [
              set_value;
              VSort (VStrict_omega 2);
              VSort VInterval_universe;
              variable 0;
              VRigid (0, [ EApp (variable (size - 1)); EProj (0, 100) ]);
              VLam
                ( explicit "x",
                  { env = List.rev arguments; body = App (Var 0, Var 1) } );
              VPi (explicit "x", set_value, { env = []; body = Var 0 });
            ]
          in
          let rec check = function
            | [] -> ()
            | value :: rest ->
                require
                  (equal_terms
                     (Rename.rename st meta size size map value)
                     (Rename.rename_full st meta size value))
                  "identity renaming changed the term";
                check rest
          in
          check values;
          escapes (fun () -> Rename.rename_full st meta size (variable (-1)));
          escapes (fun () -> Rename.rename_full st meta size (variable size));
          mismatch (fun () ->
              Rename.rename_full st meta size (VFlex (meta, []))))
        [ 1; 2; 16; 128 ])
