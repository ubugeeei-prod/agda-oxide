let equal_int, assert_eq, exhausts_steps =
  (Test.equal_int, Test.assert_eq, Eval_fixture_test.exhausts_steps)

module Retained = Eval.Retained

let register it =
  it "should match rebuilt natural arguments only for a live retained call"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let nat i = Term.VLit (Term.Nat (Sys.opaque_identity i)) in
        let args a b = [ nat a; nat b ] in
        let result = nat 12 in
        let save () =
          Retained.save st ~epoch:st.retractions 1 (args 3 4) result
        in
        let hit xs =
          match Retained.find st 1 xs with
          | This value -> value == result
          | Null -> false
        in
        save ();
        let before = Term.remaining_steps st in
        assert_eq ~expected:true (hit (args 3 4));
        (* Five compared nodes weigh less than the step for the hit. *)
        equal_int ~expected:1 (before - Term.remaining_steps st);
        assert_eq ~expected:false (hit (args 4 3));
        assert_eq ~expected:false (hit (args 3 5));
        assert_eq ~expected:false (hit [ nat 3 ]);
        assert_eq ~expected:false (hit [ nat 3; Term.VLit (Term.Float 4.) ]);
        st.depth <- st.max_depth - 256;
        assert_eq ~expected:false (hit (args 3 4));
        st.depth <- 0;
        let count = Term.meta_count st in
        ignore (Term.fresh_meta st);
        Term.retract st [] ~count;
        assert_eq ~expected:false (hit (args 3 4));
        save ();
        st.fuel <- 0;
        exhausts_steps (fun () -> ignore (hit (args 3 4)));
        (* A step pays for eight nodes, also when the candidate differs. *)
        st.fuel <- 100;
        let long last =
          List.init 40 (fun i -> nat (if i = 39 then last else i))
        in
        Retained.save st ~epoch:st.retractions 1 (long 0) result;
        assert_eq ~expected:false (hit (long 1));
        equal_int ~expected:90 st.fuel;
        assert_eq ~expected:true (hit (long 0));
        equal_int ~expected:79 st.fuel
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should make room for distinct callees in one bucket" (fun () ->
      let st = Term.create () in
      let key i = [ Term.VLit (Term.Nat i) ] in
      let save id i =
        Retained.save st ~epoch:st.retractions id (key i) (Term.VRigid (i, []))
      in
      let present id i =
        match Retained.find st id (key i) with
        | This (Term.VRigid (found, [])) -> found = i
        | _ -> false
      in
      let buckets () = Array.length st.scope.retained / Retained.ways in
      (* Callees 1 and 128 share a bucket of the smallest table. *)
      List.iter (save 1) [ 0; 1; 2; 3 ];
      assert_eq ~expected:Retained.least_buckets (buckets ());
      save 128 4;
      assert_eq ~expected:(4 * Retained.least_buckets) (buckets ());
      List.iter (fun i -> assert_eq ~expected:true (present 1 i)) [ 0; 1; 2; 3 ];
      assert_eq ~expected:true (present 128 4);
      (* Another input of the same callee replaces the oldest entry. *)
      save 1 5;
      assert_eq ~expected:(4 * Retained.least_buckets) (buckets ());
      assert_eq ~expected:false (present 1 0);
      assert_eq ~expected:true (present 1 1);
      (* A retraction empties the table and returns it to its first size. *)
      let count = Term.meta_count st in
      ignore (Term.fresh_meta st);
      Term.retract st [] ~count;
      assert_eq ~expected:false (present 128 4);
      save 1 6;
      assert_eq ~expected:Retained.least_buckets (buckets ()))
