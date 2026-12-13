let describe, assert_eq = Test.(describe, assert_eq)
let require, equal_int = Test.(require, equal_int)
let raises, invalid_argument = Test.(raises, invalid_argument)
let measure_allocation = Test.measure_allocation

let () =
  describe "size_change" @@ fun it ->
  let d ?(usable = true) depth = Size_change.decrease ~usable depth in
  let of_rows rows =
    let rows = Array.of_list (List.map Array.of_list rows) in
    Size_change.matrix ~rows:(Array.length rows)
      ~columns:(if Array.length rows = 0 then 0 else Array.length rows.(0))
      (fun row column -> rows.(row).(column))
  in
  let graph calls =
    let graph = Size_change.create () in
    List.iter
      (fun (caller, callee, rows) ->
        Size_change.add graph ~caller ~callee (of_rows rows))
      calls;
    graph
  in
  let terminates calls = Size_change.check (graph calls) = None in
  let compose = Size_change.compose ~cutoff:0
  and idempotent = Size_change.idempotent ~cutoff:0 in
  let compose_order = Size_change.compose_order ~cutoff:0 in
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
  it "should pack cells and sparse entries in sixteen bits" (fun () ->
      let columns = 20_000 in
      require
        (not (Size_change.uses_dense_rows ~rows:1 ~columns))
        "expected sparse rows";
      let order column =
        match column mod 4 with
        | 0 -> Size_change.unknown
        | 1 -> Size_change.le
        | 2 -> d (-16383)
        | _ -> d 16383
      in
      let sparse =
        Size_change.matrix ~rows:1 ~columns (fun _ column -> order column)
      in
      let dense =
        Size_change.matrix ~rows:2 ~columns:4 (fun _ column -> order column)
      in
      List.iter
        (fun column ->
          assert_eq ~expected:(order column) (Size_change.get sparse 0 column))
        [ 0; 1; 2; 3; 4; 5; 4095; 4096; 16_383; 19_998; columns - 1 ];
      for column = 0 to 3 do
        assert_eq ~expected:(order column) (Size_change.get dense 1 column)
      done);
  it "should ensure that cells outside the matrix are unknown" (fun () ->
      let known =
        Size_change.matrix ~rows:2 ~columns:3 (fun _ _ -> Size_change.lt)
      in
      for row = -2 to 4 do
        for column = -2 to 5 do
          let outside = row < 0 || row >= 2 || column < 0 || column >= 3 in
          if outside then
            assert_eq ~expected:Size_change.unknown
              (Size_change.get known row column)
        done
      done);
  it "should reject rows whose columns repeat, go back, or leave the matrix"
    (fun () ->
      List.iter
        (fun columns ->
          (* A narrow matrix stores dense rows, a wide one sparse rows. *)
          List.iter
            (fun cells ->
              invalid_argument (fun () ->
                  ignore
                    (Size_change.matrix_rows ~rows:1 ~columns (fun _ emit ->
                         let rec each = function
                           | [] -> ()
                           | column :: rest ->
                               emit column Size_change.lt;
                               each rest
                         in
                         each cells [@nontail]))))
            [ [ 1; 1 ]; [ 2; 0 ]; [ columns ]; [ -1 ] ])
        [ 3; 20_000 ];
      (* A zero cell count cannot expose negative dimensions through allocation. *)
      List.iter
        (fun (rows, columns) ->
          invalid_argument (fun () ->
              ignore (Size_change.matrix_rows ~rows ~columns (fun _ _ -> ()))))
        [ (-1, 2); (-1, 0); (0, -1) ]);
  it "should bound sparse columns independently of the number of entries"
    (fun () ->
      let columns = max_int lsr 17 in
      let sparse =
        Size_change.matrix_rows ~rows:1 ~columns (fun _ emit ->
            emit 0 Size_change.le;
            emit (columns - 1) Size_change.lt)
      in
      assert_eq ~expected:Size_change.le (Size_change.get sparse 0 0);
      assert_eq ~expected:Size_change.unknown
        (Size_change.get sparse 0 (columns - 2));
      assert_eq ~expected:Size_change.lt
        (Size_change.get sparse 0 (columns - 1));
      raises ~expected:"Size_change.Resource_exhausted"
        ~matches:(function
          | Size_change.Resource_exhausted -> true | _ -> false)
        (fun () ->
          ignore
            (Size_change.matrix_rows ~rows:1 ~columns:(columns + 1) (fun _ _ ->
                 ()))));
  (* The definition of composition, cell by cell: [best] over the middle
     parameters in increasing order, from unknown. *)
  let reference_compose ~first ~second =
    Size_change.matrix ~rows:(Size_change.rows second)
      ~columns:(Size_change.columns first) (fun row column ->
        let result = ref Size_change.unknown in
        for
          middle = 0
          to min (Size_change.columns second) (Size_change.rows first) - 1
        do
          result :=
            Size_change.best !result
              (compose_order
                 (Size_change.get second row middle)
                 (Size_change.get first middle column))
        done;
        !result)
  in
  it "should compose sparse rows with dense and sparse rows" (fun () ->
      let wide = 144 in
      let first =
        Size_change.matrix_rows ~rows:wide ~columns:wide (fun row emit ->
            emit row Size_change.le;
            if row + 2 < wide then emit (row + 2) Size_change.lt)
      in
      let compare right_rows =
        let second =
          Size_change.matrix ~rows:right_rows ~columns:wide (fun row column ->
              if row + 1 = column then d 0
              else if (2 * row) + 1 = column then d ~usable:false (-1)
              else Size_change.unknown)
        in
        require
          (Size_change.equal (compose ~first ~second)
             (reference_compose ~first ~second))
          "sparse composition"
      in
      compare 3;
      compare wide);
  it "should visit the last dense column in a sparse product" (fun () ->
      let first = of_rows [ [ Size_change.le; Size_change.lt ] ] in
      let second =
        Size_change.matrix_rows ~rows:1 ~columns:16_385 (fun _ emit ->
            emit 0 Size_change.le)
      in
      require
        (Size_change.equal first (compose ~first ~second))
        "lost a dense column");
  it "should compare matrices by their dimensions and cells" (fun () ->
      let square =
        of_rows
          [
            [ Size_change.lt; Size_change.le ];
            [ Size_change.unknown; Size_change.le ];
          ]
      in
      require
        (Size_change.equal square
           (of_rows
              [
                [ Size_change.lt; Size_change.le ];
                [ Size_change.unknown; Size_change.le ];
              ]))
        "same";
      require
        (not
           (Size_change.equal square
              (of_rows [ [ Size_change.lt; Size_change.le ] ])))
        "fewer rows";
      require
        (not
           (Size_change.equal square
              (of_rows [ [ Size_change.lt ]; [ Size_change.unknown ] ])))
        "fewer columns";
      require
        (not
           (Size_change.equal square
              (of_rows
                 [
                   [ Size_change.le; Size_change.le ];
                   [ Size_change.unknown; Size_change.le ];
                 ])))
        "another cell";
      (* Wide matrices keep their known cells sparsely. *)
      let wide cell =
        Size_change.matrix_rows ~rows:200 ~columns:200 (fun row emit ->
            emit row cell)
      in
      require
        (Size_change.equal (wide Size_change.lt) (wide Size_change.lt))
        "same sparse cells";
      require
        (not (Size_change.equal (wide Size_change.lt) (wide Size_change.le)))
        "other sparse cells");
  it "should order matrices by their information as Agda does" (fun () ->
      let show = function
        | Size_change.Less -> "less"
        | Size_change.Less_equal -> "less or equal"
        | Size_change.Equal -> "equal"
        | Size_change.Greater_equal -> "greater or equal"
        | Size_change.Greater -> "greater"
        | Size_change.Any -> "any"
      in
      let compare left right =
        show (Size_change.compare_information (of_rows left) (of_rows right))
      in
      Test.equal_string ~expected:"equal"
        (compare [ [ Size_change.lt ] ] [ [ Size_change.lt ] ]);
      Test.equal_string ~expected:"less"
        (compare [ [ Size_change.unknown ] ] [ [ Size_change.lt ] ]);
      Test.equal_string ~expected:"less"
        (compare
           [ [ Size_change.le; Size_change.lt ] ]
           [ [ Size_change.lt; Size_change.lt ] ]);
      Test.equal_string ~expected:"greater"
        (compare
           [ [ Size_change.lt; Size_change.le ] ]
           [ [ Size_change.le; Size_change.le ] ]);
      Test.equal_string ~expected:"any"
        (compare
           [ [ Size_change.lt; Size_change.le ] ]
           [ [ Size_change.le; Size_change.lt ] ]);
      (* Usability and depth that disagree are incomparable; a usable cell
         of the same depth is only greater or equal. *)
      Test.equal_string ~expected:"any"
        (compare [ [ d ~usable:false 2 ] ] [ [ Size_change.lt ] ]);
      Test.equal_string ~expected:"greater or equal"
        (compare [ [ d 0 ] ] [ [ Size_change.le ] ]);
      Test.equal_string ~expected:"less or equal"
        (compare
           [ [ Size_change.le; Size_change.lt ] ]
           [ [ d 0; Size_change.lt ] ]);
      Test.equal_string ~expected:"any"
        (compare [ [ Size_change.lt ] ] [ [ Size_change.lt; Size_change.lt ] ]);
      Test.equal_string ~expected:"equal" (compare [] []);
      (* Cell by cell, notWorse; an unknown cell is not worse than an
         increase. *)
      require
        (Size_change.not_worse_matrix
           (of_rows [ [ Size_change.lt; Size_change.unknown ] ])
           (of_rows [ [ Size_change.le; d (-1) ] ]))
        "not worse";
      require
        (not
           (Size_change.not_worse_matrix
              (of_rows [ [ Size_change.lt; Size_change.unknown ] ])
              (of_rows [ [ Size_change.le; Size_change.le ] ])))
        "worse");
  it "should choose dense rows for small, empty, or short matrices" (fun () ->
      require (Size_change.uses_dense_rows ~rows:128 ~columns:128) "small";
      require
        (Size_change.uses_dense_rows ~rows:100_000 ~columns:0)
        "no columns";
      require
        (Size_change.uses_dense_rows ~rows:81 ~columns:200)
        "within the cell budget";
      require
        (not (Size_change.uses_dense_rows ~rows:82 ~columns:200))
        "over the budget";
      require
        (not (Size_change.uses_dense_rows ~rows:128 ~columns:129))
        "one more column";
      require
        (not (Size_change.uses_dense_rows ~rows:129 ~columns:128))
        "one more row";
      (* Sparse rows refuse a row count that no array can index. *)
      raises ~expected:"Size_change.Resource_exhausted"
        ~matches:(function
          | Size_change.Resource_exhausted -> true | _ -> false)
        (fun () ->
          ignore
            (Size_change.matrix_rows ~rows:Sys.max_array_length ~columns:200
               (fun _ _ -> ()))));
  it "should ensure that composition agrees with its cell definition" (fun () ->
      let orders =
        [|
          Size_change.unknown;
          Size_change.le;
          Size_change.lt;
          d (-1);
          d ~usable:false (-1);
          d 2;
          d 0;
        |]
      in
      let generated ~seed ~rows ~columns =
        Size_change.matrix ~rows ~columns (fun row column ->
            orders.(((seed * 31) + (row * 7) + (column * 13)
                    + (seed * row * column))
                    mod Array.length orders))
      in
      let sizes = [ 0; 1; 2; 3; 5; 9 ] in
      List.iter
        (fun outer ->
          List.iter
            (fun middle ->
              List.iter
                (fun inner ->
                  for seed = 0 to 11 do
                    let first = generated ~seed ~rows:middle ~columns:inner in
                    let second =
                      generated ~seed:(seed + 5) ~rows:outer
                        ~columns:(middle + (seed mod 2))
                    in
                    require
                      (Size_change.equal (compose ~first ~second)
                         (reference_compose ~first ~second))
                      (Printf.sprintf
                         "%dx%d · %dx%d differs from its definition" outer
                         (Size_change.columns second)
                         middle inner)
                  done)
                sizes)
            sizes)
        sizes;
      (* With a cutoff, composition is not associative, so the order of the
         products matters. *)
      let r =
        of_rows
          [
            [ Size_change.unknown; d ~usable:false (-1) ];
            [ d 2; Size_change.unknown ];
          ]
      in
      let r2 = compose ~first:r ~second:r in
      let r3 = compose ~first:r2 ~second:r in
      require
        (not
           (Size_change.equal
              (compose ~first:r ~second:r3)
              (compose ~first:r3 ~second:r)))
        "composition with a cutoff is associative");
  it "should ensure that matrices compose through every middle argument"
    (fun () ->
      (* f x y calls g y x; g a b calls h a. *)
      let first =
        of_rows
          [
            [ Size_change.unknown; Size_change.le ];
            [ Size_change.lt; Size_change.unknown ];
          ]
      in
      let second = of_rows [ [ Size_change.lt; Size_change.unknown ] ] in
      let composed = compose ~first ~second in
      equal_int ~expected:1 (Size_change.rows composed);
      equal_int ~expected:2 (Size_change.columns composed);
      assert_eq ~expected:Size_change.unknown (Size_change.get composed 0 0);
      assert_eq ~expected:Size_change.lt (Size_change.get composed 0 1);
      let identity =
        of_rows
          [
            [ Size_change.le; Size_change.unknown ];
            [ Size_change.unknown; Size_change.le ];
          ]
      in
      require
        (Size_change.equal (compose ~first ~second:identity) first)
        "right identity";
      require
        (Size_change.equal (compose ~first:identity ~second:first) first)
        "left identity";
      require (idempotent identity) "the identity is not idempotent";
      require (not (Size_change.decreases identity)) "the identity decreases");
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
  it "should keep every cell and order every sparse row" (fun () ->
      (* Column 0 of dense and sparse rows, built cell by cell or by rows. *)
      let dense =
        of_rows
          [
            [ Size_change.lt; Size_change.le ]; [ d (-1); Size_change.unknown ];
          ]
      in
      assert_eq ~expected:Size_change.lt (Size_change.get dense 0 0);
      assert_eq ~expected:(d (-1)) (Size_change.get dense 1 0);
      let sparse =
        Size_change.matrix_rows ~rows:200 ~columns:200 (fun row emit ->
            emit 0 (d row);
            if row > 0 then emit row Size_change.lt)
      in
      assert_eq ~expected:(d 0) (Size_change.get sparse 0 0);
      assert_eq ~expected:(d 7) (Size_change.get sparse 7 0);
      assert_eq ~expected:Size_change.lt (Size_change.get sparse 7 7);
      assert_eq ~expected:Size_change.unknown (Size_change.get sparse 7 8);
      (* Products that arrive out of column order: row 0 of [first] reaches
         column 5 and row 1 column 2, both from the same row of [second]. *)
      let first =
        Size_change.matrix_rows ~rows:200 ~columns:200 (fun row emit ->
            if row = 0 then emit 5 Size_change.lt
            else if row = 1 then emit 2 Size_change.le)
      in
      let second =
        Size_change.matrix_rows ~rows:1 ~columns:200 (fun _ emit ->
            emit 0 Size_change.le;
            emit 1 (d 0))
      in
      let composed = compose ~first ~second in
      require
        (Size_change.equal composed (reference_compose ~first ~second))
        "unordered products";
      assert_eq ~expected:Size_change.lt (Size_change.get composed 0 5);
      assert_eq ~expected:(d 0) (Size_change.get composed 0 2);
      (* A dense [second] with a cell in column 0, through a sparse [first]. *)
      let composed =
        compose ~first
          ~second:
            (of_rows
               [ [ Size_change.lt; Size_change.unknown; Size_change.le ] ])
      in
      assert_eq ~expected:Size_change.lt (Size_change.get composed 0 5);
      (* [second] names middle arguments that [first] does not have; those
         relate nothing. *)
      let first =
        Size_change.matrix_rows ~rows:150 ~columns:150 (fun row emit ->
            emit row Size_change.lt)
      in
      let second =
        Size_change.matrix_rows ~rows:150 ~columns:200 (fun row emit ->
            emit row Size_change.le;
            emit (row + 50) Size_change.lt)
      in
      require
        (Size_change.equal (compose ~first ~second)
           (reference_compose ~first ~second))
        "middle dimensions differ";
      (* Sparse matrices compare and order on the cells either one knows. *)
      let wide cells =
        Size_change.matrix_rows ~rows:1 ~columns:20_000 (fun _ emit ->
            let rec each = function
              | [] -> ()
              | (column, order) :: rest ->
                  emit column order;
                  each rest
            in
            each cells [@nontail])
      in
      require
        (Size_change.compare_information
           (wide [ (3, Size_change.lt) ])
           (wide [ (3, Size_change.lt); (9, Size_change.le) ])
        = Size_change.Less)
        "a cell only on the right";
      require
        (Size_change.compare_information
           (wide [ (3, Size_change.lt); (9, Size_change.le) ])
           (wide [ (3, Size_change.lt) ])
        = Size_change.Greater)
        "a cell only on the left";
      require
        (not
           (Size_change.not_worse_matrix
              (wide [ (3, Size_change.lt) ])
              (wide [ (3, Size_change.lt); (9, Size_change.le) ])))
        "worse on the right";
      require
        (not (Size_change.uses_dense_rows ~rows:129 ~columns:129))
        "129 square";
      require
        (not (Size_change.uses_dense_rows ~rows:1 ~columns:16_385))
        "one long row";
      (* Up to the cutoff, a saturated depth still meets unknown as unknown. *)
      assert_eq ~expected:Size_change.unknown
        (Size_change.compose_order ~cutoff:1 (d 16383) Size_change.unknown));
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
