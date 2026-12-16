let describe, assert_eq, fail = Test.(describe, assert_eq, fail)

module Partial = Eval_jit.Partial_spines

let inspect ?(mode = Term.Native) check =
  let st = Term.create ~eval_mode:mode ~max_depth:1024 () in
  Eval.with_record_lines st (fun () -> check st (Partial.create st))

let spine i = Term.spine_of [ Term.VRigid (i, []) ]

let same st budget xs ys =
  Unify.matching_graph st ~project:false budget
    (stack_ Unify.Spines (xs, ys)) [@nontail]

(* A paid read and a hit have distinct costs even for the small fixtures. *)
let hit ?(price = Partial.minimum_ticks) ?(result = true)
    ?(evidence = Partial.Reusable) ?(head = 0) ?(level = 3) t st left right =
  let ran = ref false in
  let actual =
    Partial.check t st ~head ~level left right ~same (fun () ->
        ran := true;
        Term.charge st price;
        #(result, evidence))
  in
  assert_eq ~expected:result actual;
  not !ran

let () =
  describe "EvalJIT partial spines" @@ fun it ->
  it "should reuse a successful ordinary inspection on rebuilt argument lists"
    (fun () ->
      inspect (fun st t ->
          let calls = ref 0 in
          let run left right =
            Partial.check t st ~head:0 ~level:3 left right ~same (fun () ->
                incr calls;
                Term.charge st Partial.minimum_ticks;
                let mode = Unify.inspect st in
                let ok = Unify.check_spine st mode 3 left right in
                let evidence =
                  match mode with
                  | Unify.Inspect { replay = false; _ } -> Partial.Reusable
                  | _ -> Partial.Transient
                in
                #(ok, evidence))
          in
          let left = spine 1 and right = spine 1 in
          assert_eq ~expected:true (run left right);
          Gc.full_major ();
          assert_eq ~expected:true (run (spine 1) (spine 1));
          ignore (Sys.opaque_identity (left, right));
          assert_eq ~expected:1 !calls;
          assert_eq ~expected:true (run (spine 2) (spine 2));
          assert_eq ~expected:2 !calls));
  it "should distinguish heads, levels, order and the last changed operand"
    (fun () ->
      inspect (fun st t ->
          let a = spine 1 and b = spine 2 in
          assert_eq ~expected:false (hit t st a b);
          assert_eq ~expected:false (hit ~head:1 t st a b);
          assert_eq ~expected:false (hit ~level:4 t st a b);
          assert_eq ~expected:false (hit t st b a);
          assert_eq ~expected:false (hit t st a (spine 0))));
  it "should check closure captures and projection identities on both sides"
    (fun () ->
      inspect (fun st t ->
          let binder = Term.explicit "i" and body = Term.Var 1 in
          let line n field =
            let env = [ { Term.operand_raw = Term.VRigid (n, []) } ] in
            Term.EApp { Term.operand_raw = Term.VLam (binder, { body; env }) }
            :: [ Term.EProj (field, 7) ]
          in
          let run a b = hit t st a b in
          let left = line 1 0 and right = line 2 0 in
          assert_eq ~expected:false (run left right);
          assert_eq ~expected:true (run (line 1 0) (line 2 0));
          ignore (Sys.opaque_identity (left, right));
          assert_eq ~expected:false (run (line 1 0) (line 3 0));
          assert_eq ~expected:false (run (line 1 1) (line 3 0))));
  it "should require positive evidence at the exact price boundary" (fun () ->
      inspect (fun st t ->
          let a = spine 1 in
          let twice check =
            assert_eq ~expected:false (check ());
            assert_eq ~expected:false (check ())
          in
          twice (fun () -> hit ~result:false t st a a);
          twice (fun () -> hit ~evidence:Partial.Transient t st a a);
          twice (fun () -> hit ~price:(Partial.minimum_ticks - 1) t st a a);
          assert_eq ~expected:false (hit t st a a);
          assert_eq ~expected:true (hit t st a a)));
  it "should bound retained arguments and fall back on exhausted graph checks"
    (fun () ->
      inspect (fun st t ->
          let args n =
            Term.spine_of (List.init n (fun i -> Term.VRigid (i, [])))
          in
          let a = args Partial.max_arguments
          and b = args (Partial.max_arguments + 1) in
          assert_eq ~expected:false (hit t st a a);
          assert_eq ~expected:true (hit t st a a);
          assert_eq ~expected:false (hit t st b a);
          assert_eq ~expected:false (hit t st b a);
          let calls = ref 0 in
          let same st budget _ _ =
            assert_eq ~expected:Partial.probe_ticks budget;
            Term.charge st budget;
            false
          in
          assert_eq ~expected:false
            (Partial.check t st ~head:0 ~level:3 a a ~same (fun () ->
                 incr calls;
                 #(false, Partial.Transient)));
          assert_eq ~expected:1 !calls));
  it "should evict the oldest collision and release every entry when cleared"
    (fun () ->
      inspect (fun st t ->
          let inputs = Array.init 5 spine in
          let read i = hit t st inputs.(i) inputs.(i) in
          List.iter
            (fun i -> assert_eq ~expected:false (read i))
            [ 0; 1; 2; 3; 4 ];
          List.iter (fun i -> assert_eq ~expected:true (read i)) [ 1; 2; 3; 4 ];
          assert_eq ~expected:false (read 0);
          Partial.clear t;
          assert_eq ~expected:false (read 0)));
  it "should release either argument and skip a dead collision" (fun () ->
      List.iter
        (fun drop_left ->
          inspect (fun st t ->
              let keep = spine 1 in
              assert_eq ~expected:false (hit t st keep keep);
              let weak = Weak.create 1 in
              let read input =
                if drop_left then hit t st input keep else hit t st keep input
              in
              let[@inline never] add () =
                let input = spine (Sys.opaque_identity 2) in
                Weak.set weak 0 (Some input);
                assert_eq ~expected:false (read input)
              in
              add ();
              Gc.full_major ();
              assert_eq ~expected:false (Weak.check weak 0);
              assert_eq ~expected:true (hit t st keep keep);
              assert_eq ~expected:false (read (spine 2))))
        [ true; false ]);
  it "should check the inspection owner, evaluation mode and solution state"
    (fun () ->
      let a = spine 1 in
      inspect (fun st t ->
          assert_eq ~expected:false (hit t st a a);
          inspect (fun other _ -> assert_eq ~expected:false (hit t other a a));
          st.call_inference <- Term.Lossy;
          assert_eq ~expected:false (hit t st a a);
          st.call_inference <- Term.Unique;
          st.retractions <- st.retractions + 1;
          assert_eq ~expected:false (hit t st a a));
      inspect ~mode:Term.Reference (fun st t ->
          for _ = 1 to 2 do
            assert_eq ~expected:false (hit t st a a)
          done));
  it "should veto an observation that changes the solution epoch or signature"
    (fun () ->
      List.iter
        (fun change ->
          inspect (fun st t ->
              let a = spine 1 in
              let observe () =
                Term.charge st Partial.minimum_ticks;
                change st 1;
                #(true, Partial.Reusable)
              in
              assert_eq ~expected:true
                (Partial.check t st ~head:0 ~level:3 a a ~same observe);
              change st (-1);
              assert_eq ~expected:false (hit t st a a)))
        [
          (fun (st : Term.t) n -> st.solved <- st.solved + n);
          (fun st n -> st.signature_mark <- st.signature_mark + n);
        ]);
  it "should require fuel before probing and translate the recorded depth"
    (fun () ->
      inspect (fun st t ->
          let a = spine 1 in
          st.scope.depth_bound <- 511;
          assert_eq ~expected:false (hit t st a a);
          st.fuel <- Partial.minimum_ticks - 1;
          assert_eq ~expected:false (hit ~price:1 t st a a);
          assert_eq ~expected:(Partial.minimum_ticks - 2) st.fuel;
          st.fuel <- Partial.minimum_ticks;
          st.depth <- 258;
          assert_eq ~expected:false (hit ~price:1 t st a a);
          st.depth <- 257;
          st.fuel <- Partial.minimum_ticks;
          assert_eq ~expected:true (hit t st a a);
          assert_eq ~expected:768 st.scope.depth_bound;
          assert_eq ~expected:(Partial.minimum_ticks - 1) st.fuel));
  it "should propagate exhaustion once and discard the interrupted history"
    (fun () ->
      inspect (fun st t ->
          let a = spine 1 and b = spine 2 and calls = ref 0 in
          assert_eq ~expected:false (hit t st a a);
          let stop () : #(bool * Partial.evidence) =
            incr calls;
            #(raise (Term.Resource_exhausted Term.Steps), Partial.Transient)
          in
          (match Partial.check t st ~head:0 ~level:3 b b ~same stop with
          | exception Term.Resource_exhausted Term.Steps -> ()
          | _ -> fail "lost resource failure");
          assert_eq ~expected:1 !calls;
          assert_eq ~expected:false (hit t st a a)))
