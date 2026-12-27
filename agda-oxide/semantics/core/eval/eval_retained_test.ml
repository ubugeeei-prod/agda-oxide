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
  it "should keep many arguments of one callee in a cubical module" (fun () ->
      let st = Term.create () in
      let key i = [ Term.VLit (Term.Nat i) ] in
      let kept count =
        List.init 512 Fun.id
        |> List.iter (fun i ->
               Retained.save st ~epoch:st.retractions 1 (key i)
                 (Term.VRigid (i, [])));
        let found =
          List.filter
            (fun i ->
              match Retained.find st 1 (key i) with
              | This (Term.VRigid (found, [])) ->
                  equal_int ~expected:i found;
                  true
              | _ -> false)
            (List.init 512 Fun.id)
        in
        assert_eq ~expected:true (count (List.length found))
      in
      st.call_inference <- Term.Lossy;
      kept (fun found -> found = Retained.ways);
      Term.release_instances st;
      st.faces <- { st.faces with path = 0 };
      kept (fun found -> found = 512));
  it "should keep reusing calls after many declarations" (fun () ->
      let st = Term.create ~max_depth:1024 () in
      st.call_inference <- Term.Lossy;
      let input = Term.VRigid (0, []) and output = Term.VRigid (1, []) in
      (* A reuse at depth 100 adds 100 to the recorded depth. Without a
         release the sixth one no longer fits below the limit. *)
      for _ = 1 to 64 do
        Retained.save st ~epoch:st.retractions 1 [ input ] output;
        st.depth <- 100;
        let reused =
          match Retained.find st 1 [ input ] with
          | This value -> value == output
          | Null -> false
        in
        st.depth <- 0;
        assert_eq ~expected:true reused;
        Term.release_instances st
      done);
  it "should share the calls of a line only with later line reads" (fun () ->
      let module Lines = Retained.Lines in
      let st = Term.create () in
      st.call_inference <- Term.Lossy;
      st.faces <- { st.faces with path = 0 };
      let x = Term.VRigid (0, []) and y = Term.VRigid (1, []) in
      let named image =
        Term.VCall (3, [ Term.EApp { operand_raw = x } ], image)
      in
      let result = Term.VRigid (2, []) in
      let hit id args =
        match Lines.find st id args with
        | This value -> value == result
        | Null -> false
      in
      Lines.save st ~epoch:st.retractions 1 [ named y ] result;
      assert_eq ~expected:true (hit 1 [ named y ]);
      assert_eq ~expected:false (hit 1 [ named x; y ]);
      assert_eq ~expected:false (hit 2 [ named y ]);
      (match Retained.find st 1 [ named y ] with
      | Null -> ()
      | This _ -> Test.fail "a line result left its table");
      Term.withhold_definitions st;
      assert_eq ~expected:false (hit 1 [ named y ]));
  it "should read a call as its image only inside a line" (fun () ->
      let st = Term.create () in
      st.call_inference <- Term.Lossy;
      st.faces <- { st.faces with path = 0 };
      let x = Term.VRigid (0, []) and y = Term.VRigid (1, []) in
      let named = Term.VCall (3, [ Term.EApp { operand_raw = x } ], y) in
      let same a b = Eval.Calls.matches st [ a ] [ b ] in
      let level atom = Term.VLevel (1, [ (atom, 2) ]) in
      assert_eq ~expected:false (same named y);
      assert_eq ~expected:true (same (level x) (level (Term.VRigid (0, []))));
      assert_eq ~expected:false (same (level x) (level y));
      st.scope.reading_line <- true;
      assert_eq ~expected:true (same named y);
      assert_eq ~expected:true (same y named);
      assert_eq ~expected:false (same named x));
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
      assert_eq ~expected:Retained.least_buckets (buckets ()));
  it "should name a large constant until a definition is sealed" (fun () ->
      let st = Term.create () in
      let set = Term.Sort Term.Level_universe and set_value = Term.set_zero in
      let add name definition =
        Term.add_global st ~name ~type_:set ~type_value:set_value definition
      in
      let pair = add "Pair" Term.Axiom in
      let constant body =
        add "T"
          (Term.Function
             { tree = Some (Term.Body body); constant = None; builtin = None })
      in
      let twice id =
        Term.App (Term.App (Term.Def pair, Term.Def id), Term.Def id)
      in
      let rec tower n id =
        if n = 0 then id else tower (n - 1) (constant (twice id))
      in
      let small = tower 2 pair in
      let large = tower 10 small in
      st.scope.completed_globals <- Term.global_count st;
      let read id = Eval.eval st [] (Term.Def id) in
      let named value =
        match Retained.Constants.name st value with This id -> id | Null -> -1
      in
      (* What a trial solved may be taken back, so its reads are not kept. *)
      st.solution_trail <- Some [];
      equal_int ~expected:(-1) (named (read large));
      st.solution_trail <- None;
      Term.withhold_definitions st;
      let value = read large in
      equal_int ~expected:large (named value);
      equal_int ~expected:(-1) (named (read small));
      Term.release_instances st;
      Term.withhold_definitions st;
      assert_eq ~expected:true (read large == value);
      equal_int ~expected:large (named value);
      (* The value cannot mention a definition that came after it. *)
      Term.drop_kept_constants st (Term.global_count st);
      equal_int ~expected:large (named value);
      assert_eq ~expected:true (read large == value);
      Term.drop_kept_constants st small;
      equal_int ~expected:(-1) (named value))
