let describe, assert_eq = Test.(describe, assert_eq)
let require, equal_int = Test.(require, equal_int)
let raises, invalid_argument = Test.(raises, invalid_argument)
let measure_allocation = Test.measure_allocation

let d, of_rows, compose_order =
  Size_change_fixture_test.(d, of_rows, compose_order)

let () =
  describe "size_change" @@ fun it ->
  let graph calls =
    let graph = Size_change.create () in
    List.iter
      (fun (caller, callee, rows) ->
        Size_change.add graph ~caller ~callee (of_rows rows))
      calls;
    graph
  in
  let terminates calls = Size_change.check (graph calls) = None in
  it "should read back the depth and usability of an order" (fun () ->
      assert_eq ~expected:None (Size_change.depth Size_change.unknown);
      assert_eq ~expected:(Some 0) (Size_change.depth Size_change.le);
      require (not (Size_change.usable Size_change.le)) "le is not usable";
      assert_eq ~expected:(Some 1) (Size_change.depth Size_change.lt);
      require (Size_change.usable Size_change.lt) "lt is usable";
      List.iter
        (fun k ->
          assert_eq ~expected:(Some k) (Size_change.depth (d k));
          assert_eq ~expected:(Some k) (Size_change.depth (d ~usable:false k)))
        [ -16383; -2; -1; 0; 1; 2; 16383 ];
      (* Depths saturate. *)
      assert_eq ~expected:(Some 16383) (Size_change.depth (d 20_000));
      assert_eq ~expected:(Some (-16383)) (Size_change.depth (d (-20_000)));
      (* Raw increases and decreases keep any depth, as Agda's do. *)
      assert_eq ~expected:(Some (-1))
        (Size_change.depth (Size_change.increase 1 Size_change.le));
      assert_eq ~expected:(Some 3)
        (Size_change.depth (Size_change.increase (-2) Size_change.lt));
      assert_eq ~expected:None
        (Size_change.depth (Size_change.increase 1 Size_change.unknown));
      require
        (Size_change.usable (Size_change.set_usable true Size_change.le))
        "set_usable";
      assert_eq ~expected:Size_change.unknown
        (Size_change.set_usable true Size_change.unknown));
  it "should cut off depths as Agda's decr does" (fun () ->
      (* With cutoff 0, depths are -0 to 1; with cutoff 2, -2 to 3. *)
      assert_eq ~expected:Size_change.unknown
        (Size_change.decr ~cutoff:0 ~usable:true (-1));
      assert_eq ~expected:Size_change.le
        (Size_change.decr ~cutoff:0 ~usable:false 0);
      assert_eq ~expected:Size_change.lt
        (Size_change.decr ~cutoff:0 ~usable:true 5);
      assert_eq ~expected:(d (-2))
        (Size_change.decr ~cutoff:2 ~usable:true (-2));
      assert_eq ~expected:Size_change.unknown
        (Size_change.decr ~cutoff:2 ~usable:true (-3));
      assert_eq ~expected:(d 3) (Size_change.decr ~cutoff:2 ~usable:true 9));
  it "should compose comparisons as Agda's semiring does" (fun () ->
      let all =
        [
          Size_change.unknown;
          Size_change.le;
          Size_change.lt;
          d 0;
          d ~usable:false 1;
          d (-1);
          d ~usable:false (-1);
          d 2;
        ]
      in
      List.iter
        (fun a ->
          (* Unknown absorbs and is the neutral element of best. *)
          assert_eq ~expected:Size_change.unknown
            (compose_order Size_change.unknown a);
          assert_eq ~expected:Size_change.unknown
            (compose_order a Size_change.unknown);
          assert_eq ~expected:a (Size_change.best Size_change.unknown a);
          assert_eq ~expected:a (Size_change.best a Size_change.unknown);
          assert_eq ~expected:Size_change.unknown
            (Size_change.worst Size_change.unknown a);
          assert_eq ~expected:Size_change.unknown
            (Size_change.worst a Size_change.unknown);
          require (Size_change.not_worse a a) "not worse than itself";
          require
            (Size_change.not_worse a Size_change.unknown)
            "not worse than unknown";
          List.iter
            (fun b ->
              assert_eq ~expected:(compose_order b a) (compose_order a b))
            all)
        all;
      (* An increase followed by a larger decrease is a usable decrease:
         [suc y] for [y], then [x] for [suc (suc x)]. *)
      assert_eq ~expected:Size_change.lt
        (compose_order (d ~usable:false (-1)) (d 2));
      assert_eq ~expected:Size_change.lt
        (compose_order Size_change.lt Size_change.lt);
      assert_eq ~expected:Size_change.unknown
        (compose_order (d ~usable:false (-1)) Size_change.le);
      assert_eq ~expected:(d 0) (compose_order Size_change.le (d 0));
      (* A usable decrease wins over an unusable larger one; otherwise the
         deeper wins and a tie keeps the first. *)
      assert_eq ~expected:Size_change.lt
        (Size_change.best (d ~usable:false 2) Size_change.lt);
      assert_eq ~expected:Size_change.lt
        (Size_change.best Size_change.lt (d ~usable:false 2));
      assert_eq ~expected:(d 2) (Size_change.best Size_change.lt (d 2));
      assert_eq ~expected:Size_change.le (Size_change.best Size_change.le (d 0));
      assert_eq ~expected:(d 0) (Size_change.best (d 0) Size_change.le);
      (* The worse of two picks the unusable one unless it decreases more. *)
      assert_eq ~expected:Size_change.le
        (Size_change.worst Size_change.le Size_change.lt);
      assert_eq ~expected:Size_change.lt
        (Size_change.worst (d ~usable:false 2) Size_change.lt);
      assert_eq ~expected:Size_change.le
        (Size_change.worst Size_change.lt Size_change.le);
      assert_eq ~expected:Size_change.lt
        (Size_change.worst (d ~usable:false 3) Size_change.lt
        |> Size_change.worst Size_change.lt);
      assert_eq ~expected:(d 1) (Size_change.worst (d 2) (d 1));
      (* Agda's notWorse. *)
      require
        (Size_change.not_worse Size_change.unknown (d (-1)))
        "unknown is not worse than an increase";
      require
        (not (Size_change.not_worse Size_change.unknown Size_change.le))
        "unknown is worse than le";
      require
        (not (Size_change.not_worse Size_change.le Size_change.lt))
        "le is worse than lt";
      require
        (not (Size_change.not_worse Size_change.le (d 0)))
        "unusable is worse than usable";
      require (Size_change.not_worse (d 0) Size_change.le) "usable is not worse";
      require
        (Size_change.decreasing Size_change.lt
        && not (Size_change.decreasing Size_change.le))
        "decreasing";
      require
        (not (Size_change.decreasing (d ~usable:false 1)))
        "an unusable decrease");
  it "should agree with Agda's Order on every pair of sample orders" (fun () ->
      (* Agda.Termination.Order restated on [None] for unknown and
         [Some (u, k)] for [Decr u k], as the reference. *)
      let view o =
        match Size_change.depth o with
        | None -> None
        | Some k -> Some (Size_change.usable o, k)
      in
      let make = function
        | None -> Size_change.unknown
        | Some (usable, k) -> Size_change.decrease ~usable k
      in
      let cut c u k =
        if k < -c then None else if k > c then Some (u, c + 1) else Some (u, k)
      in
      let times c a b =
        match (a, b) with
        | Some (u, k), Some (v, l) -> cut c (u || v) (k + l)
        | _ -> None
      in
      let max_o a b =
        match (a, b) with
        | Some (false, _), Some (true, l) when l > 0 -> b
        | Some (true, k), Some (false, _) when k > 0 -> a
        | Some (_, k), Some (_, l) -> if l > k then b else a
        | None, _ -> b
        | _, None -> a
      in
      let min_o a b =
        match (a, b) with
        | None, _ | _, None -> None
        | Some (false, k), Some (true, l) -> if k <= 0 || k <= l then a else b
        | Some (true, k), Some (false, l) -> if l <= 0 || l <= k then b else a
        | Some (u, k), Some (_, l) -> Some (u, min k l)
      in
      let not_worse_o a b =
        match (a, b) with
        | _, None -> true
        | None, Some (_, k) -> k < 0
        | Some (u, l), Some (v, k) -> k < 0 || (l >= k && (u || not v))
      in
      let samples =
        None
        :: List.concat_map
             (fun k -> [ Some (false, k); Some (true, k) ])
             [ -3; -2; -1; 0; 1; 2; 3 ]
      in
      List.iter
        (fun a ->
          List.iter
            (fun b ->
              for c = 0 to 2 do
                assert_eq
                  ~expected:(make (times c a b))
                  (Size_change.compose_order ~cutoff:c (make a) (make b))
              done;
              assert_eq
                ~expected:(make (max_o a b))
                (Size_change.best (make a) (make b));
              assert_eq
                ~expected:(make (min_o a b))
                (Size_change.worst (make a) (make b));
              assert_eq ~expected:(not_worse_o a b)
                (Size_change.not_worse (make a) (make b));
              assert_eq ~expected:a (view (make a)))
            samples)
        samples;
      (* Decreasing means usable and positive. *)
      List.iter
        (fun a ->
          assert_eq
            ~expected:(match a with Some (true, k) -> k > 0 | _ -> false)
            (Size_change.decreasing (make a)))
        samples;
      (* Saturation at the edges of the sixteen-bit cell. *)
      assert_eq ~expected:(Some 16383) (Size_change.depth (d 16383));
      assert_eq ~expected:(Some 16383) (Size_change.depth (d 16384));
      assert_eq ~expected:(Some (-16383)) (Size_change.depth (d (-16383)));
      assert_eq ~expected:(Some (-16383)) (Size_change.depth (d (-16384)));
      (* Agda's partial order on two cells, folded with [seqPO]. *)
      let order a b =
        match (a, b) with
        | None, None -> `Eq
        | None, _ -> `Lt
        | _, None -> `Gt
        | Some (u, k), Some (v, l) -> (
            let flag =
              match (u, v) with
              | false, true -> `Lt
              | true, false -> `Gt
              | _ -> `Eq
            and level = if k < l then `Lt else if k > l then `Gt else `Eq in
            match (flag, level) with
            | `Lt, `Lt -> `Lt
            | `Gt, `Gt -> `Gt
            | `Eq, `Eq -> `Eq
            | (`Lt | `Eq), (`Lt | `Eq) -> `Le
            | (`Gt | `Eq), (`Gt | `Eq) -> `Ge
            | _ -> `Any)
      in
      let sequence a b =
        match (a, b) with
        | `Any, _ | _, `Any -> `Any
        | `Eq, x | x, `Eq -> x
        | `Lt, (`Lt | `Le) | `Le, `Lt -> `Lt
        | `Le, `Le -> `Le
        | `Ge, `Ge -> `Ge
        | `Gt, (`Gt | `Ge) | `Ge, `Gt -> `Gt
        | _ -> `Any
      in
      let tag = function
        | Size_change.Less -> `Lt
        | Size_change.Less_equal -> `Le
        | Size_change.Equal -> `Eq
        | Size_change.Greater_equal -> `Ge
        | Size_change.Greater -> `Gt
        | Size_change.Any -> `Any
      in
      let pairs =
        [
          None; Some (false, 0); Some (true, 0); Some (true, 1); Some (false, 2);
        ]
      in
      List.iter
        (fun a1 ->
          List.iter
            (fun b1 ->
              List.iter
                (fun a2 ->
                  List.iter
                    (fun b2 ->
                      let left = of_rows [ [ make a1; make a2 ] ]
                      and right = of_rows [ [ make b1; make b2 ] ] in
                      let skip a b = a = None && b = None in
                      let expected =
                        List.fold_left
                          (fun acc (a, b) ->
                            if skip a b then acc else sequence acc (order a b))
                          `Eq
                          [ (a1, b1); (a2, b2) ]
                      in
                      if
                        tag (Size_change.compare_information left right)
                        <> expected
                      then Test.failf "compare_information differs from Agda's";
                      require
                        (Size_change.not_worse_matrix left right
                        = (not_worse_o a1 b1 && not_worse_o a2 b2))
                        "not_worse_matrix differs from Agda's")
                    pairs)
                pairs)
            pairs)
        pairs);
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
  it "should decompose weak cycles before selecting a second slot" (fun () ->
      let u, w, s = Size_change.(unknown, le, lt) in
      let link x y = [ [ s; u; u ]; [ u; x; u ]; [ u; u; y ] ] in
      let calls z =
        [
          (0, 1, link w u); (1, 0, link s u); (1, 2, link w w); (2, 1, link w z);
        ]
      in
      let check expected z =
        let g = graph (calls z) in
        let spent = ref 0 in
        let spend n = spent := !spent + n in
        assert_eq ~expected (Size_change.strict_cycles ~first:1 ~spend g);
        require (!spent > 0 && !spent <= 131_072) "bounded witness search";
        equal_int ~expected:4 (Size_change.edges g)
      in
      check true s;
      List.iter (check false) [ w; d 0; d (-1); d ~usable:false 1; u ];
      let call a b = [ [ a; u ]; [ u; b ] ] in
      let cycle b =
        graph
          [
            (0, 1, call w u);
            (1, 0, call s u);
            (1, 2, call w w);
            (2, 1, call w b);
          ]
      in
      assert_eq ~expected:None (Size_change.check (cycle s));
      assert_eq ~expected:(Some 1) (Size_change.check (cycle w)));
  it "should decline a missing field, a wide row, or an unreachable cycle"
    (fun () ->
      let u, w, s = Size_change.(unknown, le, lt) in
      let rejects calls =
        assert_eq ~expected:false
          (Size_change.strict_cycles ~first:0 ~spend:ignore (graph calls))
      in
      rejects [];
      rejects [ (1, 1, []) ];
      rejects [ (0, 1, [ [ w ] ]); (1, 0, [ [ u; s ] ]) ];
      rejects [ (1, 1, [ [ s ] ]); (3, 3, [ [ w ] ]) ];
      rejects [ (1, 1, [ [ s ] ]); (1, 1, [ [ u ] ]) ];
      rejects [ (1, 1, [ List.init 65 (fun _ -> s) ]) ];
      let many = List.init 513 (fun i -> (i, (i + 1) mod 513, [ [ s ] ])) in
      rejects many;
      let g = graph [ (0, 0, [ [ s ] ]) ] in
      raises ~expected:"Exit"
        ~matches:(function Exit -> true | _ -> false)
        (fun () ->
          ignore
            (Size_change.strict_cycles ~first:0 ~spend:(fun _ -> raise Exit) g));
      assert_eq ~expected:None (Size_change.check g));
  it "should agree with closure on generated pairs of small matrices" (fun () ->
      let cells =
        [|
          Size_change.unknown;
          Size_change.le;
          Size_change.lt;
          d 0;
          d ~usable:false 1;
          d (-1);
        |]
      in
      let witnesses, failures = (ref 0, ref 0) in
      let check cutoff forward back =
        let g = Size_change.create ~cutoff () in
        Size_change.add g ~caller:0 ~callee:1 (of_rows forward);
        Size_change.add g ~caller:1 ~callee:0 (of_rows back);
        let proved = Size_change.strict_cycles ~first:0 ~spend:ignore g in
        let result = Size_change.check g in
        if proved then (
          incr witnesses;
          assert_eq ~expected:None result);
        if Option.is_some result then incr failures
      in
      for cutoff = 0 to 1 do
        Array.iter
          (fun a ->
            Array.iter
              (fun b ->
                Array.iter
                  (fun c ->
                    Array.iter
                      (fun d ->
                        check cutoff
                          [ [ a; b ]; [ c; d ] ]
                          [ [ d; a ]; [ b; c ] ])
                      cells)
                  cells)
              cells)
          cells
      done;
      require (!witnesses > 0 && !failures > 0) "exercise both outcomes");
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
        (fun () -> ignore (looping 0)));
  it "should ensure that comparisons do not allocate" (fun () ->
      let call =
        of_rows
          [
            [ Size_change.lt; Size_change.le ];
            [ Size_change.unknown; Size_change.lt ];
          ]
      in
      measure_allocation "size_change_get" ~iterations:100_000 ~expected:200_000
        (fun () ->
          let total = ref 0 in
          for _ = 1 to 100_000 do
            let order =
              compose_order (Size_change.get call 0 0)
                (Size_change.get call 1 1)
            in
            if Size_change.decreasing order then total := !total + 2
            else if order <> Size_change.unknown then total := !total + 1
          done;
          !total))
