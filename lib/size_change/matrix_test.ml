let describe, assert_eq = Test.(describe, assert_eq)
let require, equal_int = Test.(require, equal_int)
let raises, invalid_argument = Test.(raises, invalid_argument)

let d, of_rows, compose, compose_order =
  Size_change_fixture_test.(d, of_rows, compose, compose_order)

let () =
  describe "size_change matrices" @@ fun it ->
  let idempotent = Size_change.idempotent ~cutoff:0 in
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
        (Size_change.compose_order ~cutoff:1 (d 16383) Size_change.unknown))
