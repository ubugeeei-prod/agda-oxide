let describe, require, equal_int, equal_string, fail =
  Test.(describe, require, equal_int, equal_string, fail)

let () =
  describe "LSP I/O benchmark" @@ fun it ->
  let absolute path =
    if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path
    else path
  in
  let executable, agx =
    match Array.to_list Sys.argv with
    | [ _; path; agx ] -> (absolute path, absolute agx)
    | _ -> fail "lsp_io_test expects the benchmark and ag2o executables"
  in
  (* Each exchange inside the benchmark has its own 10-second deadline, which
     reports a stalled server on stderr. This bound is for the whole run: seven
     servers start and exchange frames up to 256 KiB, which takes a few
     seconds alone but exceeded Exec's 30-second default under a load
     average above 40. *)
  let run arguments = Exec.run ~timeout:180. (executable :: arguments) in
  let status = function
    | Exec.Exited code -> "exit " ^ string_of_int code
    | Exec.Signaled signal -> "signal " ^ string_of_int signal
    | Exec.Timed_out -> "a timeout"
  in
  let invoke arguments =
    let result = run arguments in
    require
      (result.status = Exec.Exited 0)
      (Printf.sprintf "expected exit 0, got %s with stdout %S and stderr %S"
         (status result.status) result.stdout result.stderr);
    equal_string ~expected:"" result.stderr;
    result.stdout
  in
  let rows text =
    String.split_on_char '\n' text
    |> List.filter (fun line -> line <> "")
    |> List.map (fun line -> Array.of_list (String.split_on_char ',' line))
  in
  let integer row column = int_of_string row.(column) in
  let number row column = float_of_string row.(column) in
  it "should measure framed LSP traffic and equivalent import workloads"
    (fun () ->
      let arguments = [ "bench-lsp"; agx; "--runs"; "2"; "--warmup"; "1" ] in
      match rows (invoke arguments) with
      | header :: samples ->
          equal_string
            ~expected:
              "workload,sample,wall_ns,request_bytes,response_bytes,expected_disk_imports,expected_disk_bytes"
            (String.concat "," (Array.to_list header));
          equal_int ~expected:14 (List.length samples);
          List.iter
            (fun row ->
              require (number row 2 > 0.) "missing exchange timing";
              require
                (integer row 3 > 0 && integer row 4 > 0)
                "missing frame bytes";
              if row.(0) = "imports_disk" then (
                equal_int ~expected:8 (integer row 5);
                equal_int ~expected:(64 * 1024) (integer row 6))
              else equal_int ~expected:0 (integer row 5))
            samples;
          let first name = List.find (fun row -> row.(0) = name) samples in
          require
            (integer (first "stdio_256k") 3 > 64 * 1024)
            "large input did not cross a regular pipe buffer";
          require
            (integer (first "edit_range_256k") 3
            < integer (first "edit_full_256k") 3)
            "the range exchange sent the full snapshot";
          equal_int
            ~expected:(integer (first "edit_full_256k") 4)
            (integer (first "edit_range_256k") 4);
          require
            (integer (first "outline_512") 4 > 64 * 1024)
            "large output did not cross a regular pipe buffer";
          List.iter
            (fun column ->
              equal_int
                ~expected:(integer (first "imports_overlay") column)
                (integer (first "imports_disk") column))
            [ 3; 4 ]
      | [] -> fail "missing LSP samples");
  it "should reject unknown workloads and incomplete sessions" (fun () ->
      let invalid = run [ "bench-lsp"; agx; "unknown" ] in
      Test.assert_eq ~expected:(Exec.Exited 2) invalid.status;
      let incomplete =
        run [ "bench-lsp"; executable; "stdio_4k"; "--runs"; "1" ]
      in
      Test.assert_eq ~expected:(Exec.Exited 1) incomplete.status;
      equal_string ~expected:"" incomplete.stdout)
