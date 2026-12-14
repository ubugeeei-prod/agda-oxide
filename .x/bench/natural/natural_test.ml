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
        names)
