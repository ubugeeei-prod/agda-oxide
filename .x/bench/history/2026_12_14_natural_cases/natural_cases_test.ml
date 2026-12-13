let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "natural_cases" @@ fun it ->
  let read file =
    let lines = In_channel.with_open_bin file In_channel.input_lines in
    List.map
      (fun line ->
        match String.split_on_char ',' line with
        | [ pair; backend; scope; rounds; inputs; bytes; _; _; sum ] ->
            ( pair,
              backend,
              scope,
              int_of_string rounds,
              int_of_string inputs,
              int_of_string bytes,
              int_of_string sum )
        | _ -> Test.fail "unexpected measurement row")
      (List.tl lines)
  in
  it "should preserve the control checksum and native code size" (fun () ->
      assert_eq ~expected:(read "baseline.csv") (read "control.csv"));
  it "should reproduce the selected branches in every timed loop" (fun () ->
      let rows = read "cases.csv" in
      assert_eq ~expected:30 (List.length rows);
      List.iter
        (fun (_, native, _, rounds, inputs, bytes, sum) ->
          let k = min 2048 inputs in
          let squares = k * (k + 1) * ((2 * k) + 1) / 6 in
          let n = inputs - k in
          let progression = (2049 * n) + (2 * n * (n - 1)) in
          assert_eq ~expected:(bool_of_string native) (bytes > 0);
          assert_eq ~expected:(rounds * (squares + progression)) sum)
        rows)
