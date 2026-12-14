let describe, equal_int, require = Test.(describe, equal_int, require)

let invalid_argument, measure_allocation =
  Test.(invalid_argument, measure_allocation)

let () =
  describe "int_option" @@ fun it ->
  it "should reserve only the maximum integer" (fun () ->
      require
        (Int_option.is_none (Int_option.of_int max_int))
        "maximum was admitted";
      require (Int_option.is_none Int_option.none) "the sentinel was not empty";
      invalid_argument (fun () -> ignore (Int_option.get Int_option.none));
      List.iter
        (fun expected ->
          let optional = Int_option.of_int expected in
          let value = Int_option.get optional in
          equal_int ~expected (Int_option.to_int value);
          require
            (Int_option.matches (Int_option.some value) value)
            "presence changed";
          require
            (not (Int_option.matches Int_option.none value))
            "sentinel matched a value")
        [ min_int; -1; 0; 1; max_int - 1 ]);
  it "should match only the value an entry stores" (fun () ->
      (* int_option.agda proves matches-exact and matches-absent: a match
         identifies the stored entry, and the sentinel matches no value. *)
      let integers = [ min_int; -1; 0; 1; max_int - 1; max_int ] in
      List.iter
        (fun stored ->
          let entry = Int_option.of_int stored in
          List.iter
            (fun candidate ->
              let optional = Int_option.of_int candidate in
              if not (Int_option.is_none optional) then
                let value = Int_option.get optional in
                require
                  (Int_option.matches entry value = (stored = candidate))
                  "a match did not identify the entry")
            integers)
        integers);
  it "should test presence without per-operation allocation" (fun () ->
      let iterations = 100000 in
      let value = Int_option.get (Int_option.of_int (Sys.opaque_identity 32)) in
      let entries = [| Int_option.none; Int_option.some value |] in
      measure_allocation "int_option_match" ~iterations
        ~expected:(iterations / 2) (fun () ->
          let mutable count = 0 in
          for index = 0 to iterations - 1 do
            if Int_option.matches entries.(index land 1) value then
              count <- count + 1
          done;
          count))
