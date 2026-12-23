let describe, assert_eq = Test.(describe, assert_eq)
let require, equal_int, raises = Test.(require, equal_int, raises)
let d, of_rows, graph = Size_change_fixture_test.(d, of_rows, graph)

let () =
  describe "size_change strict cycles" @@ fun it ->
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
      let ring n = List.init n (fun i -> (i, (i + 1) mod n, [ [ s ] ])) in
      rejects (ring 16_385);
      let g = graph [ (0, 0, [ [ s ] ]) ] in
      raises ~expected:"Exit"
        ~matches:(function Exit -> true | _ -> false)
        (fun () ->
          ignore
            (Size_change.strict_cycles ~first:0 ~spend:(fun _ -> raise Exit) g));
      assert_eq ~expected:None (Size_change.check g));
  it "should prove a long ring in work proportional to its calls" (fun () ->
      let u, w, s = Size_change.(unknown, le, lt) in
      let proof n relation =
        let calls = List.init n (fun i -> (i, (i + 1) mod n, relation i)) in
        let spent = ref 0 in
        let spend cost = spent := !spent + cost in
        let proved = Size_change.strict_cycles ~first:0 ~spend (graph calls) in
        (proved, !spent)
      in
      List.iter
        (fun n ->
          let once i = [ [ (if i = 0 then s else w) ] ] in
          let proved, spent = proof n once in
          assert_eq ~expected:true proved;
          require (spent <= 16 * n) "linear work";
          let pairs i = [ [ (if i = 0 then s else w); u ]; [ u; w ] ] in
          let proved, spent = proof n pairs in
          assert_eq ~expected:true proved;
          require (spent <= 32 * n) "linear work after a failed selection";
          assert_eq ~expected:false (fst (proof n (fun _ -> [ [ w ] ]))))
        [ 16; 100; 1000; 16_384 ]);
  it "should agree with closure on random graphs of a few functions" (fun () ->
      let random = Random.State.make [| 5 |] in
      let pick n = Random.State.int random n in
      let cells = Size_change.[| unknown; le; le; lt; lt; d (-1) |] in
      let witnesses, failures = (ref 0, ref 0) in
      for _ = 1 to 4000 do
        let n = 2 + pick 4 and width = 1 + pick 3 in
        let g = Size_change.create () in
        for i = 0 to n + pick 4 do
          let caller = if i < n then i else pick n in
          let callee = if i < n then (i + 1) mod n else pick n in
          Size_change.add g ~caller ~callee
            (Size_change.matrix ~rows:width ~columns:width (fun _ _ ->
                 cells.(pick (Array.length cells))))
        done;
        let proved = Size_change.strict_cycles ~first:0 ~spend:ignore g in
        let result = Size_change.check g in
        if proved then (
          incr witnesses;
          assert_eq ~expected:None result);
        if Option.is_some result then incr failures
      done;
      require (!witnesses > 50 && !failures > 50) "exercise both outcomes");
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
      require (!witnesses > 0 && !failures > 0) "exercise both outcomes")
