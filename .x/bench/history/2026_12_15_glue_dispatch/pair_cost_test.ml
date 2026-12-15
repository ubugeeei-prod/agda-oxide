let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "Glue opening pairs" @@ fun it ->
  it "should keep both faces, fuel and depth across groups" (fun () ->
      let read file = In_channel.with_open_bin file In_channel.input_lines in
      let expected = read "ordinary.txt" in
      assert_eq ~expected:1 (List.length expected);
      assert_eq ~expected (read "left.txt");
      assert_eq ~expected (read "both.txt"))
