module Jit = Eval_jit

let describe, assert_eq, require, fail =
  Test.(describe, assert_eq, require, fail)

module Maximum = Jit.Rigid_maximum

let[@inline never] rigid k = Term.VRigid (Sys.opaque_identity k, [])
let allow ~uses:_ = true

let () =
  describe "EvalJIT rigid level maxima" @@ fun it ->
  it "should record only bare rigid identifiers and bound the observation"
    (fun () ->
      assert_eq ~expected:[: 9; -1; -1; -1; -1; 0 :]
        (Maximum.observe
           [
             rigid 9;
             Term.VFlex (9, []);
             Term.VRigid (9, [ Term.EApp { Term.operand_raw = rigid 1 } ]);
             Term.VLevel (0, [ (rigid 9, 1) ]);
             Term.VDef (9, []);
             rigid 0;
           ]);
      assert_eq ~expected:[::] (Maximum.observe []);
      let bindings n = List.init n rigid in
      assert_eq ~expected:(Iarray.init 32 Fun.id)
        (Maximum.observe (bindings 32));
      assert_eq ~expected:[::] (Maximum.observe (bindings 33)));
  it "should price each pair once and retain original operand order on misses"
    (fun () ->
      let hints =
        Maximum.observe [ rigid 1; rigid 1; rigid 1; rigid 2; Term.zero_level ]
      in
      let ops =
        [:
          Some (2, 0);
          None;
          Some (0, 1);
          Some (0, 2);
          Some (0, 3);
          Some (4, 4);
          Some (2, 0);
          Some (2, 1);
          Some (1, 2);
        :]
      in
      let calls = ref [] in
      let admit ~uses =
        calls := uses :: !calls;
        uses > 1
      in
      let uses = Option.get (Maximum.plan ~hints ~admit ops) in
      assert_eq ~expected:[ 3; 1; 2 ] (List.rev !calls);
      let at i = Option.get (Iarray.get uses i) in
      let view i =
        let u = at i in
        (u.left, u.right, u.guard, u.first)
      in
      List.iter
        (fun i -> assert_eq ~expected:None (Iarray.get uses i))
        [ 1; 2; 4; 5 ];
      assert_eq ~expected:(2, 0, 0, true) (view 0);
      assert_eq ~expected:(0, 2, 0, false) (view 3);
      assert_eq ~expected:(2, 0, 0, false) (view 6);
      assert_eq ~expected:(2, 1, 2, true) (view 7);
      assert_eq ~expected:(1, 2, 2, false) (view 8);
      assert_eq
        ~expected:
          "(_a2 == _a0 && match _a2 with Term.VRigid (_,[]) -> true | _ -> \
           false)"
        (Maximum.emit_guard (at 0)));
  it "should let two uses repay one guard and decline a tie" (fun () ->
      let hints = Maximum.observe [ rigid 3; rigid 3; rigid 3 ] in
      let offer setup ~uses =
        Option.is_some
          (Jit.Admission.estimate ~hits:uses ~misses:0 ~windows:1
             ~saving_per_hit:7 ~extra_per_miss:0 ~setup)
      in
      let kept setup =
        let ops = [: Some (0, 1); Some (2, 1); None; Some (1, 0) :] in
        Iarray.map Option.is_some
          (Option.get (Maximum.plan ~hints ~admit:(offer setup) ops))
      in
      assert_eq ~expected:[: true; false; false; true :] (kept 13);
      assert_eq ~expected:[: false; false; false; false :] (kept 14));
  it "should distinguish every slot pair at the width limit" (fun () ->
      let hints = Iarray.init 32 (fun _ -> 1) in
      let pairs =
        List.init 32 (fun i ->
            List.init (31 - i) (fun j -> Some (i, i + j + 1)))
        |> List.concat |> Iarray.of_list
      in
      let admit ~uses =
        assert_eq ~expected:1 uses;
        true
      in
      let uses = Option.get (Maximum.plan ~hints ~admit pairs) in
      assert_eq ~expected:496 (Iarray.length uses);
      Iarray.iteri
        (fun i -> function
          | Some (u : Maximum.use) ->
              assert_eq ~expected:(i, true) (u.guard, u.first)
          | None -> fail "lost a distinct pair")
        uses);
  it "should not silently fold invalid or unobserved slots" (fun () ->
      let admit ~uses:_ = fail "unexpected fee" in
      let plan hints ops = Maximum.plan ~hints ~admit ops in
      let invalid =
        [: Some (-1, 0); Some (1, 0); Some (0, max_int); Some (min_int, 1) :]
      in
      assert_eq
        ~expected:(Some [: None; None; None; None :])
        (plan [: 0 :] invalid);
      assert_eq ~expected:(Some [: None :])
        (plan (Iarray.init 33 (fun _ -> 0)) [: Some (0, 0) :]);
      assert_eq ~expected:(Some [::]) (plan [::] [::]);
      let limit = Jit.Admission.max_sites in
      let many n = Iarray.init n (fun _ -> Some (31, 31)) in
      let hints = Iarray.init 32 (fun _ -> max_int) in
      assert_eq ~expected:None (plan hints (many (limit + 1)));
      let groups = ref 0 in
      let admit ~uses =
        incr groups;
        assert_eq ~expected:limit uses;
        true
      in
      let selected = Option.get (Maximum.plan ~hints ~admit (many limit)) in
      assert_eq ~expected:1 !groups;
      Iarray.iteri
        (fun i -> function
          | Some (u : Maximum.use) ->
              assert_eq ~expected:(0, i = 0) (u.guard, u.first)
          | None -> fail "lost a repeated operation")
        selected);
  it "should only eliminate the maximum of physically identical bare rigids"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native ~max_steps:0 () in
      for k = 0 to 127 do
        let x = rigid k in
        require (Maximum.holds x x) "lost identity";
        require
          (Eval.level_maximum st x x == x)
          "ordinary maximum changed the input";
        require
          (not (Maximum.holds x (rigid (k + 1))))
          "merged different rigids"
      done;
      assert_eq ~expected:(0, 0) (st.fuel, st.depth);
      List.iter
        (fun x ->
          require (not (Maximum.holds x x)) "folded a non-bare argument")
        [
          Term.VFlex (0, []);
          Term.VRigid (0, [ Term.EApp { Term.operand_raw = rigid 1 } ]);
          Term.VDef (0, []);
          Term.zero_level;
          Term.VLevel (0, [ (rigid 1, 1) ]);
          Term.VBlocked (0, [], 0);
        ]);
  it
    "should preserve exhaustion when equal identifiers come from different \
     blocks" (fun () ->
      let a = rigid 17 and b = rigid 17 in
      require
        (a != b && not (Maximum.holds a b))
        "identifier equality skipped the guard";
      let st = Term.create ~eval_mode:Term.Native () in
      let checked () =
        if Maximum.holds a b then a else Eval.level_maximum st a b
      in
      for fuel = 0 to 1 do
        st.fuel <- fuel;
        Test.raises ~expected:"steps"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (checked ()));
        assert_eq ~expected:0 st.fuel
      done;
      st.fuel <- 3;
      require (checked () == a) "lost the left representative";
      assert_eq ~expected:1 st.fuel;
      Test.raises ~expected:"second use needs its own fuel"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (checked ()));
      assert_eq ~expected:(0, 0) (st.fuel, st.depth));
  it "should recheck the live arguments even after a promising observation"
    (fun () ->
      let original = rigid 7 in
      let hints = Maximum.observe [ original; original ] in
      let use =
        Option.get
          (Iarray.get
             (Option.get (Maximum.plan ~hints ~admit:allow [: Some (0, 1) :]))
             0)
      in
      let test inputs =
        Maximum.holds (Iarray.get inputs use.left) (Iarray.get inputs use.right)
      in
      let later = rigid 22 in
      require (test [: later; later :]) "guard retained the observed level";
      require
        (not (test [: later; original :]))
        "guard retained the observed alias";
      let flex = Term.VFlex (0, []) in
      require (not (test [: flex; flex :])) "a solution may change after entry")
