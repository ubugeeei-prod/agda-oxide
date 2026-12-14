let describe, equal_int, equal_string, fail, measure_allocation =
  Test.(describe, equal_int, equal_string, fail, measure_allocation)

let value = function This value -> value | Null -> fail "expected an element"
let absent = function Null -> () | This _ -> fail "expected an absent element"

type request = { keys : string Inline_vec.t }

let () =
  describe "inline vec" @@ fun it ->
  it "should store zero, one, or two inline elements" (fun () ->
      let empty = Inline_vec.empty () in
      equal_int ~expected:0 (Inline_vec.length empty);
      absent (Inline_vec.get empty 0);

      let singleton = Inline_vec.singleton 17 in
      equal_int ~expected:1 (Inline_vec.length singleton);
      equal_int ~expected:17 (value (Inline_vec.get singleton 0));
      absent (Inline_vec.get singleton 1);

      let pair = Inline_vec.pair 17 26 in
      equal_int ~expected:2 (Inline_vec.length pair);
      equal_int ~expected:17 (value (Inline_vec.get pair 0));
      equal_int ~expected:26 (value (Inline_vec.get pair 1));
      absent (Inline_vec.get pair 2));
  it "should build with each constructor the vector of_array builds" (fun () ->
      (* inline_vec.agda proves empty-elements, singleton-elements, and
         pair-elements: each constructor builds the canonical vector of its
         elements, so both agree on length and on every position. *)
      let same expected actual =
        equal_int
          ~expected:(Inline_vec.length expected)
          (Inline_vec.length actual);
        for index = -1 to 3 do
          match Inline_vec.get expected index with
          | Null -> absent (Inline_vec.get actual index)
          | This element ->
              equal_int ~expected:element (value (Inline_vec.get actual index))
        done
      in
      same (Inline_vec.of_array [||]) (Inline_vec.empty ());
      same (Inline_vec.of_array [| 17 |]) (Inline_vec.singleton 17);
      same (Inline_vec.of_array [| 17; 26 |]) (Inline_vec.pair 17 26));
  it "should own elements across inline and array-backed lengths" (fun () ->
      List.iter
        (fun count ->
          let source = Array.init count (fun index -> index + 1) in
          let vector = Inline_vec.of_array source in
          Array.fill source 0 count (-1);
          equal_int ~expected:count (Inline_vec.length vector);
          for index = 0 to count - 1 do
            equal_int ~expected:(index + 1)
              (value (Inline_vec.get vector index))
          done;
          List.iter
            (fun index -> absent (Inline_vec.get vector index))
            [ min_int; -1; count; max_int ])
        [ 0; 1; 2; 3; 17; 256 ]);
  it "should read a vector of immutable values from a portable function"
    (fun () ->
      let source = [| "left"; "middle"; "right" |] in
      let request = { keys = Inline_vec.of_array source } in
      let (read @ portable) () = Inline_vec.get request.keys 1 in
      source.(1) <- "changed";
      equal_string ~expected:"middle" (value (read ())));
  it "should allocate no heap per inline copy or access" (fun () ->
      let iterations = 100_000 in
      let source = [| 17; 26 |] in
      measure_allocation "inline_vec_copy" ~iterations
        ~expected:(iterations * 28) (fun () ->
          let mutable total = 0 in
          for _ = 1 to iterations do
            let inline = Sys.opaque_identity (Inline_vec.of_array source) in
            total <-
              (total + Inline_vec.length inline
              +
              match Inline_vec.get inline 1 with
              | This value -> value
              | Null -> 0)
          done;
          total))
