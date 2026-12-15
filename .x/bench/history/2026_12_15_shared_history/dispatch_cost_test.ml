let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "residual dispatch accounting" @@ fun it ->
  let rows name = In_channel.with_open_bin name In_channel.input_lines in
  it "should reproduce each independently scheduled slot" (fun () ->
      let expected = rows "individual.csv" in
      assert_eq ~expected:32 (List.length expected);
      assert_eq ~expected:"31,64,262144,1024,256,65536,65536,129024"
        (List.nth expected 31);
      assert_eq ~expected (rows "shared.csv"))
