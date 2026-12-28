let describe, require, assert_eq = Test.(describe, require, assert_eq)

let () =
  describe "natural" @@ fun it ->
  it "should agree with every reference in both backends" (fun () ->
      let result = Exec.run [ Sys.argv.(1); "--check" ] in
      require (result.status = Exec.Exited 0) result.stderr;
      let names =
        List.map
          (fun line -> List.hd (String.split_on_char ',' line))
          (String.split_on_char '\n' (String.trim result.stdout))
      in
      assert_eq
        ~expected:
          [
            "factorial";
            "fibonacci_tail";
            "fibonacci_direct";
            "power";
            "sum";
            "series";
            "nested";
            "digit_sum";
            "runtime_division";
          ]
        names);
  it "should isolate preparation and repeated checked batches" (fun () ->
      List.iter
        (fun n ->
          let result = Exec.run [ Sys.argv.(1); "--work"; "factorial"; n ] in
          require (result.status = Exec.Exited 0) result.stderr;
          assert_eq
            ~expected:("factorial," ^ n ^ ",2432902008176640000\n")
            result.stdout)
        [ "0"; "2" ])
