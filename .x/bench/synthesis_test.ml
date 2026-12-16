let describe, require, fail, contains = Test.(describe, require, fail, contains)

let () =
  describe "synthesis bench" @@ fun it ->
  let executable =
    match Array.to_list Sys.argv with
    | [ _; path ] -> Exec.absolute path
    | _ -> fail "synthesis_test expects the benchmark executable"
  in
  let file = Filename.temp_file "synthesis" ".agda" in
  Out_channel.with_open_bin file (fun channel ->
      Out_channel.output_string channel
        "id : (A : Set) → A → A\nid = ?\nbad : (A : Set) → A\nbad = ?\n");
  let result = Exec.run [ executable; file ] in
  Sys.remove file;
  it "should print one row per goal and a summary" (fun () ->
      require (result.status = Exec.Exited 0) (result.stdout ^ result.stderr);
      require
        (contains result.stdout "| 2 | ")
        ("expected the identity's row: " ^ result.stdout);
      require
        (contains result.stdout "λ A x → x")
        "expected the identity's fill";
      require
        (contains result.stdout "| none |")
        "expected no fill for the uninhabited goal";
      require
        (contains result.stdout "ag2o filled 1 of 2 goals")
        "expected the summary")
