let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "Glue opening cost" @@ fun it ->
  it "should preserve the checksum, fuel and depth across groups" (fun () ->
      let read name = In_channel.with_open_bin name In_channel.input_lines in
      let expected = read "ordinary.txt" in
      assert_eq ~expected:1 (List.length expected);
      assert_eq ~expected (read "active.txt"))
