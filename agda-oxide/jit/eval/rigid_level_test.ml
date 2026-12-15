module Jit = Eval_jit

let describe, assert_eq, require, fail =
  Test.(describe, assert_eq, require, fail)

module Level = Jit.Rigid_level

let allow ~uses:_ = true
let never ~uses:_ = fail "unexpected group"
let rigid x = Term.VRigid (x, [])

let () =
  describe "EvalJIT rigid level operations" @@ fun it ->
  it "should price repeated shifts separately from overlapping maxima"
    (fun () ->
      let hints = Level.observe [ rigid 2; rigid 2; rigid 2 ] in
      let requests =
        Level.
          [:
            Successor 0;
            Maximum (0, 0);
            Successor 1;
            Other;
            Maximum (1, 0);
            Successor 0;
            Maximum (0, 1);
            Successor 2;
            Successor 2;
          :]
      in
      let maxima = ref [] and successors = ref [] in
      let admit_maximum ~uses =
        maxima := uses :: !maxima;
        uses = 1
      in
      let admit_successor ~uses =
        successors := uses :: !successors;
        uses = 2
      in
      let uses =
        Option.get (Level.plan ~hints ~admit_maximum ~admit_successor requests)
      in
      assert_eq ~expected:[ 1; 2 ] (List.rev !maxima);
      assert_eq ~expected:[ 2; 1; 2 ] (List.rev !successors);
      let shift i =
        match Iarray.get uses i with
        | Level.Shift use -> use
        | _ -> fail "missing successor"
      in
      let view i =
        let u = shift i in
        (u.slot, u.bind)
      in
      assert_eq ~expected:(0, true) (view 0);
      assert_eq ~expected:(0, false) (view 5);
      assert_eq ~expected:(2, true) (view 7);
      assert_eq ~expected:(2, false) (view 8);
      (match Iarray.get uses 1 with
      | Level.Fold u ->
          assert_eq ~expected:(0, 0, true) (u.left, u.right, u.first)
      | _ -> fail "diagonal maximum lost");
      List.iter
        (fun i -> assert_eq ~expected:Level.Ordinary (Iarray.get uses i))
        [ 2; 3; 4; 6 ];
      assert_eq
        ~expected:
          "let inc2 = match _a2 with Term.VRigid (_,[]) as x -> This (x,1) | _ \
           -> Null in\n"
        (Level.emit_binding (shift 7));
      assert_eq ~expected:"" (Level.emit_binding (shift 8));
      assert_eq
        ~expected:
          "(match inc2 with This atom -> Term.VLevel (0,[Sys.opaque_identity \
           atom]) | Null -> (fallback st))"
        (Level.emit_successor (shift 8) ~fallback:"fallback st"));
  it "should decline invalid slots and excessive bodies before pricing"
    (fun () ->
      let hints = Level.observe [ Term.zero_level; rigid 0 ] in
      let plan hints ops =
        Level.plan ~hints ~admit_maximum:never ~admit_successor:never ops
      in
      let invalid =
        Iarray.map (fun i -> Level.Successor i) [: min_int; -1; 0; 2; max_int :]
      in
      assert_eq
        ~expected:(Some (Iarray.init 5 (fun _ -> Level.Ordinary)))
        (plan hints invalid);
      assert_eq ~expected:(Some [: Level.Ordinary :])
        (plan (Iarray.init 33 Fun.id) [: Level.Successor 1 :]);
      let n = Jit.Admission.max_sites in
      assert_eq ~expected:None
        (plan hints (Iarray.init (n + 1) (fun _ -> Level.Successor 1)));
      let hints = Iarray.init 32 Fun.id and calls = ref 0 in
      let ops = Iarray.init n (fun i -> Level.Successor (i mod 32)) in
      let admit_successor ~uses =
        incr calls;
        assert_eq ~expected:16 uses;
        true
      in
      let uses =
        Option.get (Level.plan ~hints ~admit_maximum:never ~admit_successor ops)
      in
      assert_eq ~expected:32 !calls;
      Iarray.iteri
        (fun i -> function
          | Level.Shift u ->
              assert_eq ~expected:(i mod 32, i < 32) (u.slot, u.bind)
          | _ -> fail "lost slot")
        uses);
  it "should charge one setup fee and reject a tie" (fun () ->
      let hints = Level.observe [ rigid 0 ] in
      let accepts setup =
        let admit_successor ~uses =
          Option.is_some
            (Jit.Admission.estimate ~windows:4 ~hits:uses ~saving_per_hit:7
               ~misses:0 ~extra_per_miss:0 ~setup)
        in
        let ops = [: Level.Successor 0; Level.Other; Level.Successor 0 :] in
        let uses =
          Option.get
            (Level.plan ~hints ~admit_maximum:never ~admit_successor ops)
        in
        Iarray.map (function Level.Shift _ -> true | _ -> false) uses
      in
      assert_eq ~expected:[: true; false; true :] (accepts 55);
      assert_eq ~expected:[: false; false; false :] (accepts 56));
  it "should keep both outer blocks fresh for the capture matcher" (fun () ->
      let st = Term.create ~eval_mode:Term.Native ~max_steps:0 () in
      let x = rigid (Sys.opaque_identity 9) in
      let atom =
        match Level.successor_atom x with
        | This pair -> pair
        | Null -> fail "expected a shifted rigid"
      in
      require (fst atom == x && snd atom = 1) "lost live input";
      let fresh () = Term.VLevel (0, [ Sys.opaque_identity atom ]) in
      let a = fresh () and b = fresh () in
      let l = Eval.level_successor st x and r = Eval.level_successor st x in
      assert_eq ~expected:(l, r) (a, b);
      assert_eq ~expected:(0, 0) (st.fuel, st.depth);
      let body = Term.Var 0 in
      let capture budget x y =
        st.fuel <- 10;
        let close v = { Term.body; env = [ { Term.operand_raw = v } ] } in
        let ok = Unify.matching_captures st budget (close x) (close y) in
        (ok, 10 - st.fuel)
      in
      List.iter
        (fun budget ->
          assert_eq ~expected:(capture budget l r) (capture budget a b))
        [ 0; 1; 2; 3; 4 ];
      assert_eq ~expected:(false, 2) (capture 2 a b);
      assert_eq ~expected:(true, 3) (capture 3 a b);
      let spine = [ atom ] in
      let wrap () = Term.VLevel (0, Sys.opaque_identity spine) in
      let left = wrap () and right = wrap () in
      require (left != right) "wrapper constructor coalesced";
      let success, charge = capture 2 left right in
      if (not success) || charge <> 2 then
        fail
          (Printf.sprintf "shared list charged %d with result %b" charge success);
      assert_eq ~expected:(true, 1) (capture 1 a a));
  it "should run every fallback against the current solution" (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let id = Term.fresh_meta st in
      let input = Term.VFlex (id, []) in
      let observed = Level.observe [ rigid 7 ] in
      let ops = [: Level.Successor 0; Level.Successor 0 :] in
      let uses =
        Option.get
          (Level.plan ~hints:observed ~admit_maximum:never
             ~admit_successor:allow ops)
      in
      (match uses with
      | [: Level.Shift a; Level.Shift b :] ->
          require (a.bind && not b.bind) "expected one test"
      | _ -> fail "missing instructions");
      let atom = Level.successor_atom input in
      let run () =
        match atom with
        | Null -> Eval.level_successor st input
        | This _ -> fail "captured a mutable solution"
      in
      assert_eq ~expected:(Term.VLevel (0, [ (input, 1) ])) (run ());
      st.metas.(id).solution <- Some (Term.VLevel (3, []));
      assert_eq ~expected:(Term.VLevel (4, [])) (run ());
      List.iter
        (fun value ->
          match Level.successor_atom value with
          | Null -> ()
          | This _ -> fail "unexpected shifted atom")
        [
          Term.VRigid (7, [ Term.EApp { Term.operand_raw = input } ]);
          Term.VBlocked (0, [], id);
          Term.zero_level;
          Term.VCall (0, [], rigid 7);
          Term.VDef (0, []);
        ])
