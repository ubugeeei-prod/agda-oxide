let describe, assert_eq = Test.(describe, assert_eq)
let require, equal_int = Test.(require, equal_int)
let raises, invalid_argument = Test.(raises, invalid_argument)
let d, of_rows, graph = Size_change_fixture_test.(d, of_rows, graph)

let () =
  describe "size_change" @@ fun it ->
  let terminates calls = Size_change.check (graph calls) = None in
  it "should default to a cutoff of zero when closing mutual calls" (fun () ->
      (* An increase by one needs the full two-step decrease back. At
         cutoff zero the closure retains only one step of that decrease. *)
      let cycle graph =
        Size_change.add graph ~caller:0 ~callee:1 (of_rows [ [ d (-1) ] ]);
        Size_change.add graph ~caller:1 ~callee:0 (of_rows [ [ d 2 ] ]);
        Size_change.check graph
      in
      assert_eq ~expected:(Some 0) (cycle (Size_change.create ()));
      assert_eq ~expected:None (cycle (Size_change.create ~cutoff:1 ())));
  it "should ensure that structural recursion terminates" (fun () ->
      require (terminates [ (0, 0, [ [ Size_change.lt ] ]) ]) "f (suc n) = f n";
      require
        (terminates [ (0, 0, [ [ Size_change.lt; Size_change.unknown ] ]) ])
        "an ignored argument";
      require
        (terminates
           [ (0, 1, [ [ Size_change.lt ] ]); (1, 0, [ [ Size_change.lt ] ]) ])
        "even and odd";
      require
        (terminates
           [ (0, 1, [ [ Size_change.le ] ]); (1, 0, [ [ Size_change.lt ] ]) ])
        "one decreasing step in a cycle";
      require
        (not (terminates [ (0, 0, [ [ d ~usable:false 1 ] ]) ]))
        "an unusable decrease");
  it "should ensure that lexicographic and permuted descent terminate"
    (fun () ->
      require
        (terminates
           [
             ( 0,
               0,
               [
                 [ Size_change.lt; Size_change.unknown ];
                 [ Size_change.unknown; Size_change.unknown ];
               ] );
             ( 0,
               0,
               [
                 [ Size_change.le; Size_change.unknown ];
                 [ Size_change.unknown; Size_change.lt ];
               ] );
           ])
        "lexicographic descent";
      require
        (terminates
           [
             ( 0,
               0,
               [
                 [ Size_change.unknown; Size_change.le ];
                 [ Size_change.lt; Size_change.unknown ];
               ] );
           ])
        "descent through a permutation";
      (* f (suc (suc x)) y = f (suc y) x: an increase by one, then a
         decrease by two. Pinned Agda 2.8.0 accepts it. *)
      require
        (terminates
           [
             ( 0,
               0,
               [
                 [ d 0; Size_change.unknown; Size_change.unknown ];
                 [
                   Size_change.unknown;
                   Size_change.unknown;
                   d ~usable:false (-1);
                 ];
                 [ Size_change.unknown; d 2; Size_change.unknown ];
               ] );
           ])
        "an increase cancelled by a larger decrease");
  it "should keep only the least informative calls, as Agda does" (fun () ->
      (* f (suc zero) y = f y zero: Agda keeps the call, which repeats
         without a decrease, and drops its square, which decreases. *)
      require
        (not
           (terminates
              [
                ( 0,
                  0,
                  [
                    [ d 0; Size_change.unknown; Size_change.unknown ];
                    [ Size_change.unknown; Size_change.unknown; Size_change.le ];
                    [ Size_change.unknown; Size_change.lt; Size_change.le ];
                  ] );
              ]))
        "the square is more informative";
      (* A call less informative than one recorded replaces it; one at
         least as informative is dropped. *)
      let graph = Size_change.create () in
      Size_change.add graph ~caller:0 ~callee:0 (of_rows [ [ Size_change.lt ] ]);
      Size_change.add graph ~caller:0 ~callee:0 (of_rows [ [ Size_change.lt ] ]);
      Size_change.add graph ~caller:0 ~callee:0 (of_rows [ [ d 2 ] ]);
      equal_int ~expected:1 (Size_change.edges graph);
      Size_change.add graph ~caller:0 ~callee:0 (of_rows [ [ Size_change.le ] ]);
      equal_int ~expected:2 (Size_change.edges graph);
      assert_eq ~expected:(Some 0) (Size_change.check graph));
  it "should ensure that loops without descent are reported" (fun () ->
      require (not (terminates [ (0, 0, [ [ Size_change.le ] ]) ])) "f n = f n";
      require
        (not (terminates [ (0, 0, [ [ Size_change.unknown ] ]) ]))
        "f n = f (g n)";
      require (not (terminates [ (0, 0, []) ])) "a constant loop";
      require
        (not
           (terminates
              [ (0, 1, [ [ Size_change.le ] ]); (1, 0, [ [ Size_change.le ] ]) ]))
        "mutual recursion without descent";
      require
        (not
           (terminates
              [
                ( 0,
                  0,
                  [
                    [ Size_change.unknown; Size_change.le ];
                    [ Size_change.le; Size_change.unknown ];
                  ] );
              ]))
        "f x y = f y x";
      require
        (not
           (terminates
              [
                (0, 1, [ [ Size_change.le ] ]);
                (1, 2, [ [ Size_change.lt ] ]);
                (2, 0, [ [ Size_change.unknown ] ]);
              ]))
        "a cycle through an unknown argument";
      (* The least failing function is reported. *)
      assert_eq ~expected:(Some 1)
        (Size_change.check
           (graph
              [
                (3, 3, [ [ Size_change.le ] ]);
                (1, 1, [ [ Size_change.le ] ]);
                (2, 2, [ [ Size_change.lt ] ]);
              ]));
      require (terminates []) "an empty graph does not terminate");
  it "should ensure that calls and their closure are bounded" (fun () ->
      let call = of_rows [ [ Size_change.lt ] ] in
      let small = Size_change.create ~max_edges:1 () in
      Size_change.add small ~caller:0 ~callee:1 call;
      raises ~expected:"Size_change.Resource_exhausted"
        ~matches:(function
          | Size_change.Resource_exhausted -> true | _ -> false)
        (fun () -> Size_change.add small ~caller:1 ~callee:0 call);
      (* The closure itself is bounded too. *)
      let closing = Size_change.create ~max_edges:2 () in
      Size_change.add closing ~caller:0 ~callee:1 call;
      Size_change.add closing ~caller:1 ~callee:0 call;
      raises ~expected:"Size_change.Resource_exhausted"
        ~matches:(function
          | Size_change.Resource_exhausted -> true | _ -> false)
        (fun () -> ignore (Size_change.check closing));
      (* A limit of zero is a graph that accepts no call. *)
      let empty = Size_change.create ~max_edges:0 () in
      equal_int ~expected:0 (Size_change.edges empty);
      raises ~expected:"Size_change.Resource_exhausted"
        ~matches:(function
          | Size_change.Resource_exhausted -> true | _ -> false)
        (fun () -> Size_change.add empty ~caller:0 ~callee:0 call);
      invalid_argument (fun () ->
          ignore (Size_change.create ~max_edges:(-1) ()));
      invalid_argument (fun () -> ignore (Size_change.create ~cutoff:(-1) ()));
      invalid_argument (fun () ->
          ignore
            (Size_change.matrix ~rows:(-1) ~columns:0 (fun _ _ ->
                 Size_change.le)));
      invalid_argument (fun () ->
          ignore
            (Size_change.matrix ~rows:0 ~columns:(-1) (fun _ _ ->
                 Size_change.le))));
  it "should charge replacements against the default edge budget" (fun () ->
      let graph = Size_change.create () in
      let record depth =
        Size_change.add graph ~caller:0 ~callee:0 (of_rows [ [ d depth ] ])
      in
      for depth = 10_000 downto -9_999 do
        record depth
      done;
      equal_int ~expected:20_000 (Size_change.edges graph);
      raises ~expected:"Size_change.Resource_exhausted"
        ~matches:(function
          | Size_change.Resource_exhausted -> true | _ -> false)
        (fun () -> record (-10_000)));
  it "should close a long ring of mutual calls" (fun () ->
      let size = 64 in
      let ring relation =
        let graph = Size_change.create () in
        for caller = 0 to size - 1 do
          Size_change.add graph ~caller
            ~callee:((caller + 1) mod size)
            (of_rows [ [ relation caller ] ])
        done;
        Size_change.check graph
      in
      assert_eq ~expected:None
        (ring (fun caller ->
             if caller = size - 1 then Size_change.lt else Size_change.le));
      assert_eq ~expected:(Some 0) (ring (fun _ -> Size_change.le)));
  it "should bound the compositions of the closure" (fun () ->
      (* One self-call: the first round composes it with itself, finds
         nothing new, and stops after one composition. *)
      let looping budget =
        let graph = Size_change.create ~max_compositions:budget () in
        Size_change.add graph ~caller:0 ~callee:0
          (of_rows [ [ Size_change.lt ] ]);
        Size_change.check graph
      in
      assert_eq ~expected:None (looping 1);
      raises ~expected:"Size_change.Resource_exhausted"
        ~matches:(function
          | Size_change.Resource_exhausted -> true | _ -> false)
        (fun () -> ignore (looping 0)))
